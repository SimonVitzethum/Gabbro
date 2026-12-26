module

public import Core.Trusted.Axiomatic.Execution
public import Core.Trusted.Axiomatic.Memory

/-
  RC11-shaped consistency over executions of machine B (PERFECT-MODEL §2.3, §8.6 item 3): the axiomatic
  model of Lahav et al., "Repairing sequential consistency in C/C++11" (PLDI 2017), fence-free
  fragment, ported from the grammatical model's `Speichermodell/RC11` onto `Execution`, with three
  substitutions against the published model, each of which changes the predicate and is named here
  rather than hidden. First, happens-before is B's `Hb`, which is RC11's `hb` neither weakened nor
  strengthened in one direction: B's `sw` contains the release-write/acquire-read edge of RC11 and,
  beyond it every `handoff` edge (lock release to acquire and lock wait to lock wait, mark to
  requirement, grant and share to an event of the receiver, any event to a crash and a crash to
  any event, a free to the allocation reusing it, a question to its answer), spawn to every later
  event of the spawned context, context end to its join, and the preemption edges, so some `hb`
  paths are stronger than RC11's; and B has no
  release sequences over relaxed updates, so an RC11 `sw` edge through a relaxed read-modify-write
  chain has no `hb` edge here. Second, the modification order `co` is a parameter (B records no
  write order), and the predicate is stated only for executions in B's own shape — well-formed,
  with real reads-from — in which every read that names a source names a writing access
  (`sourcesWrite`), and a read that names none (`InitRead`: `rf = none`) reads the initial write
  of its location, which stands before every write in `co` (the initial clause of `Rb`); reads
  from zeroing or fault events are outside this fragment (they enter when zeroing and faults are
  modelled as writes, with the program/environment parameters of the goal statement); an update's
  read value is not represented in B's access event (only the value it writes), so
  `ReadsFromReal` binds values for reads. Third, fences are absent: a `.fence` event is no access, so it stands in no
  `rf`/`co`/`rb` relation and in no `psc` fence clause of its own, but it does occur inside `po`,
  inside `hb` and as an intermediate of the `scb` sandwich. Two effects pull in opposite
  directions and are not netted here: omitting Lahav's fence clauses makes `psc` smaller than
  Lahav's, while `¬SameLoc` holds vacuously of every non-access intermediate (Lahav's location
  function is total, `LocOf` here is partial), which enlarges the second `scb` clause. The name carries the
  `B` for these substitutions: `Rc11ConsistentB` — coherence, atomicity of updates, `psc` acyclic
  and `po ∪ rf` acyclic over a B execution at a named write order.
-/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The transitive closure of a relation on event indices: one step, or steps chained. -/
inductive Reach (r : Nat → Nat → Prop) : Nat → Nat → Prop
  | step {a b} : r a b → Reach r a b
  | trans {a b c} : Reach r a b → Reach r b c → Reach r a c

/-- A relation is acyclic: no event reaches itself through it. -/
def Acyclic (r : Nat → Nat → Prop) : Prop := ∀ a, ¬ Reach r a a

/-- Event `i` is a write or an update. -/
def IsWrite (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ (e.kind = .write ∨ e.kind = .rmw)

/-- Event `i` is a read or an update. -/
def IsRead (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ (e.kind = .read ∨ e.kind = .rmw)

/-- Event `i` is a read-modify-write. -/
def IsRmw (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.kind = .rmw

/-- Event `i` is a `seq_cst` access. -/
def IsSc (x : Execution) (i : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.order = .sc

/-- The location of access event `i` is `l`. -/
def LocOf (x : Execution) (i l : Nat) : Prop :=
  ∃ h e a d, x.event i = some (.access h e a d) ∧ e.loc = l

/-- Events `i` and `j` access a common location. -/
def SameLoc (x : Execution) (i j : Nat) : Prop := ∃ l, LocOf x i l ∧ LocOf x j l

/-- Reads-from: access `r` names access `w` as the write it reads. No kind or location
    condition is imposed here; on consistent executions `sourcesWrite` and `readsFromReal`
    supply them. -/
def Rf (x : Execution) (w r : Nat) : Prop :=
  ∃ h e a d, x.event r = some (.access h e a d) ∧ e.rf = some w

/-- An initial read: a read or update that names no source (`rf = none`) and so reads the
    initial write of its location. -/
def InitRead (x : Execution) (r : Nat) : Prop :=
  ∃ h e a d, x.event r = some (.access h e a d) ∧ (e.kind = .read ∨ e.kind = .rmw) ∧
    e.rf = none

/-- Reads-before: `r` reads a write that `w` follows in the write order `co`, or `r` is an
    initial read and `w` writes its location (the initial write stands before every write). -/
def Rb (x : Execution) (co : Nat → Nat → Prop) (r w : Nat) : Prop :=
  (∃ w', Rf x w' r ∧ co w' w ∧ r ≠ w) ∨
    (InitRead x r ∧ IsWrite x w ∧ SameLoc x r w ∧ r ≠ w)

/-- One step of the extended coherence order `eco = (rf ∪ co ∪ rb)⁺`. -/
def EcoEdge (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  Rf x a b ∨ co a b ∨ Rb x co a b

/-- The extended coherence order. -/
def Eco (x : Execution) (co : Nat → Nat → Prop) : Nat → Nat → Prop :=
  Reach (EcoEdge x co)

/-- One step of `po ∪ rf`, whose acyclicity excludes load buffering. -/
def PoRf (x : Execution) (a b : Nat) : Prop := x.po a b ∨ Rf x a b

/-- The SC base (fence-free RC11): `scb = po ∪ po|≠loc ; hb ; po|≠loc ∪ hb|loc ∪ co ∪ rb`. -/
def Scb (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  x.po a b
    ∨ (∃ c d, x.po a c ∧ ¬ SameLoc x a c ∧ Hb x c d ∧ x.po d b ∧ ¬ SameLoc x d b)
    ∨ (Hb x a b ∧ SameLoc x a b)
    ∨ co a b
    ∨ Rb x co a b

/-- The partial SC relation `psc = [E_sc] ; scb ; [E_sc]`. -/
def Psc (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  IsSc x a ∧ IsSc x b ∧ Scb x co a b

/-- The shape of a write order: between writes of one location, a strict total order. -/
structure CoWellFormed (x : Execution) (co : Nat → Nat → Prop) : Prop where
  writes : ∀ a b, co a b → IsWrite x a ∧ IsWrite x b
  sameLoc : ∀ a b, co a b → SameLoc x a b
  trans : ∀ a b c, co a b → co b c → co a c
  irrefl : ∀ a, ¬ co a a
  total : ∀ a b l, LocOf x a l → LocOf x b l → IsWrite x a → IsWrite x b → a ≠ b →
    co a b ∨ co b a

/-- RC11-shaped consistency of a B execution at a write order, in the fragment of the header:
    B's shape bundled (`wellFormed`, `readsFromReal`), every read that names a source naming a
    writing access (`sourcesWrite`), initial reads covered by `Rb`'s initial clause, and
    coherence, atomicity of updates, `psc` acyclic and
    `po ∪ rf` acyclic. Happens-before irreflexivity follows from `wellFormed`
    (`hb_irrefl_of_wellFormed` below), not a separate field. -/
structure Rc11ConsistentB (x : Execution) (co : Nat → Nat → Prop) : Prop where
  wellFormed : x.WellFormed
  readsFromReal : ReadsFromReal x
  sourcesWrite : ∀ w r, Rf x w r → IsWrite x w
  coWellFormed : CoWellFormed x co
  coherent : ∀ a b, Hb x a b → ¬ Eco x co b a
  atomicity : ∀ w u w', Rf x w u → IsRmw x u → co w w' → ¬ co w' u
  psc : Acyclic (Psc x co)
  noLoadBuffering : Acyclic (PoRf x)
  /-- RC11 knows neither parts of words nor device memory. -/
  wholeNormal : ∀ i h e a d, x.event i = some (.access h e a d) → e.part = {} ∧ ¬ DeviceAt x.event i h

namespace Rc11ConsistentB

/-- Store buffering is forbidden for `seq_cst`: with both pairs `seq_cst`, the two reads cannot
    both miss the other thread's write. -/
theorem sb_sc_forbidden {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {a1 b1 a2 b2 : Nat}
    (s1 : IsSc x a1) (s2 : IsSc x b1) (s3 : IsSc x a2) (s4 : IsSc x b2)
    (p1 : x.po a1 b1) (p2 : x.po a2 b2) (r1 : Rb x co b1 a2) (r2 : Rb x co b2 a1) : False :=
  hk.psc a1
    (Reach.trans
      (Reach.trans
        (Reach.trans (Reach.step ⟨s1, s2, Or.inl p1⟩)
          (Reach.step ⟨s2, s3, Or.inr (Or.inr (Or.inr (Or.inr r1)))⟩))
        (Reach.step ⟨s3, s4, Or.inl p2⟩))
      (Reach.step ⟨s4, s1, Or.inr (Or.inr (Or.inr (Or.inr r2)))⟩))

/-- Message passing is forbidden through a synchronising flag: after the flag read that
    synchronises, the data read does not read a write older than the data write. -/
theorem mp_forbidden {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {wd wf rf1 rd : Nat}
    (p1 : x.po wd wf) (s : Sw x wf rf1) (p2 : x.po rf1 rd) (r : Rb x co rd wd) : False :=
  hk.coherent wd rd (Hb.trans (Hb.trans (Hb.po p1) (Hb.sw s)) (Hb.po p2))
    (Reach.step (Or.inr (Or.inr r)))

/-- Message passing is forbidden through an initial read: after the flag read that
    synchronises, a data read that names no source does not stand before the data write in
    reads-before — the initial write it reads precedes every write, the data write included. -/
theorem mp_init_forbidden {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {wd wf rf1 rd : Nat}
    (p1 : x.po wd wf) (s : Sw x wf rf1) (p2 : x.po rf1 rd)
    (hi : InitRead x rd) (hw : IsWrite x wd) (hloc : SameLoc x rd wd) (hne : rd ≠ wd) :
    False :=
  mp_forbidden hk p1 s p2 (Or.inr ⟨hi, hw, hloc, hne⟩)

/-- Load buffering is forbidden in every mode: no two reads each read the other thread's later
    write. -/
theorem lb_forbidden {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {r1 w1 r2 w2 : Nat}
    (p1 : x.po r1 w1) (f1 : Rf x w1 r2) (p2 : x.po r2 w2) (f2 : Rf x w2 r1) : False :=
  hk.noLoadBuffering r1
    (Reach.trans
      (Reach.trans
        (Reach.trans (Reach.step (Or.inl p1)) (Reach.step (Or.inr f1)))
        (Reach.step (Or.inl p2)))
      (Reach.step (Or.inr f2)))

/-- Coherence, read-read: a read after another in program order never reads a write that the
    write order puts before the write the earlier read read. -/
theorem corr_forbidden {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11ConsistentB x co)
    {r1 r2 w1 w2 : Nat}
    (p : x.po r1 r2) (f1 : Rf x w2 r1) (f2 : Rf x w1 r2) (m : co w1 w2) : False := by
  have hne : r2 ≠ w2 := by
    rintro rfl
    exact hk.noLoadBuffering r2 (Reach.trans (Reach.step (Or.inr f1)) (Reach.step (Or.inl p)))
  exact hk.coherent r1 r2 (Hb.po p)
    (Reach.trans (Reach.step (Or.inr (Or.inr (Or.inl ⟨w1, f2, m, hne⟩)))) (Reach.step (Or.inl f1)))

end Rc11ConsistentB

/-- Happens-before is irreflexive on a well-formed execution: indices follow happens-before. -/
theorem hb_irrefl_of_wellFormed {x : Execution} (hw : x.WellFormed) (a : Nat) :
    ¬ Hb x a a :=
  fun h => absurd (hw.hbForward a a h) (Nat.lt_irrefl a)

end Gabbro.Core.Ref
