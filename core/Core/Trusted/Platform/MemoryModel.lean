module

public import Core.Trusted.Axiomatic.Execution

/-
  The axiomatic memory model of the catalogue (PERFECT-MODEL §8 step M3): RC11 consistency of an
  execution of machine B, stated over the event graph. The definitions are those of Lahav et al.,
  "Repairing sequential consistency in C/C++11" (PLDI 2017), fence-free fragment, ported from the
  grammatical model's `Speichermodell/RC11` onto `Execution`: events are indices below `size`,
  `po` is `Execution.po`, `rf` is the reads-from an access event names, `hb` is B's happens-before
  (`po` and `sw`, lock hand-overs included), and the modification order `co` is a parameter — B
  records no write order, so an `Rc11Consistent` judgement names the write order it reads. The
  axioms are coherence (`hb` then `eco` never returns), atomicity of read-modify-writes, `psc`
  acyclic (true sequential consistency of `seq_cst` in Shasha–Snir form) and `po ∪ rf` acyclic (no
  load buffering, no thin air). Fences are not in this fragment: a `.fence` event is no access, so
  it enters no relation here, and the fence clauses of `psc` enter with the timed and low-level
  forms that use them. Whether an execution of B is RC11-consistent for the write order its code
  trace carries is the lowering question of the hardware models; this file fixes the model the
  hardware rows weaken.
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

/-- Event `i` is an access with the given access record. -/
def IsAccess (x : Execution) (i : Nat) (e : Event) : Prop :=
  ∃ h a d, x.event i = some (.access h e a d)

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

/-- Reads-from: access `r` names access `w` as the write it reads. -/
def Rf (x : Execution) (w r : Nat) : Prop :=
  ∃ h e a d, x.event r = some (.access h e a d) ∧ e.rf = some w

/-- Reads-before: `r` reads a write that `w` follows in the write order `co`. -/
def Rb (x : Execution) (co : Nat → Nat → Prop) (r w : Nat) : Prop :=
  ∃ w', Rf x w' r ∧ co w' w ∧ r ≠ w

/-- One step of the extended coherence order `eco = (rf ∪ co ∪ rb)⁺`. -/
def EcoStep (x : Execution) (co : Nat → Nat → Prop) (a b : Nat) : Prop :=
  Rf x a b ∨ co a b ∨ Rb x co a b

/-- The extended coherence order. -/
def Eco (x : Execution) (co : Nat → Nat → Prop) : Nat → Nat → Prop :=
  Reach (EcoStep x co)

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

/-- RC11 consistency of an execution at a write order: coherence, atomicity of updates, `psc`
    acyclic and `po ∪ rf` acyclic. Happens-before irreflexivity is B's well-formedness
    (`hb_irrefl_of_wellFormed` below), not a separate field. -/
structure Rc11Consistent (x : Execution) (co : Nat → Nat → Prop) : Prop where
  coWellFormed : CoWellFormed x co
  kohaerent : ∀ a b, Hb x a b → ¬ Eco x co b a
  atomar : ∀ w u w', Rf x w u → IsRmw x u → co w w' → ¬ co w' u
  psc : Acyclic (Psc x co)
  ohneLB : Acyclic (PoRf x)

namespace Rc11Consistent

/-- Store buffering is forbidden for `seq_cst`: with both pairs `seq_cst`, the two reads cannot
    both miss the other thread's write. -/
theorem sb_sc_verboten {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11Consistent x co)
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
theorem mp_verboten {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11Consistent x co)
    {wd wf rf1 rd : Nat}
    (p1 : x.po wd wf) (s : Sw x wf rf1) (p2 : x.po rf1 rd) (r : Rb x co rd wd) : False :=
  hk.kohaerent wd rd (Hb.trans (Hb.trans (Hb.po p1) (Hb.sw s)) (Hb.po p2))
    (Reach.step (Or.inr (Or.inr r)))

/-- Load buffering is forbidden in every mode: no two reads each read the other thread's later
    write. -/
theorem lb_verboten {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11Consistent x co)
    {r1 w1 r2 w2 : Nat}
    (p1 : x.po r1 w1) (f1 : Rf x w1 r2) (p2 : x.po r2 w2) (f2 : Rf x w2 r1) : False :=
  hk.ohneLB r1
    (Reach.trans
      (Reach.trans
        (Reach.trans (Reach.step (Or.inl p1)) (Reach.step (Or.inr f1)))
        (Reach.step (Or.inl p2)))
      (Reach.step (Or.inr f2)))

/-- Coherence, read-read: a read after another in program order never reads a write that the
    write order puts before the write the earlier read read. -/
theorem corr_verboten {x : Execution} {co : Nat → Nat → Prop} (hk : Rc11Consistent x co)
    {r1 r2 w1 w2 : Nat}
    (p : x.po r1 r2) (f1 : Rf x w2 r1) (f2 : Rf x w1 r2) (m : co w1 w2) : False := by
  have hne : r2 ≠ w2 := by
    rintro rfl
    exact hk.ohneLB r2 (Reach.trans (Reach.step (Or.inr f1)) (Reach.step (Or.inl p)))
  exact hk.kohaerent r1 r2 (Hb.po p)
    (Reach.trans (Reach.step (Or.inr (Or.inr ⟨w1, f2, m, hne⟩))) (Reach.step (Or.inl f1)))

end Rc11Consistent

/-- Happens-before is irreflexive on a well-formed execution: indices follow happens-before. -/
theorem hb_irrefl_of_wellFormed {x : Execution} (hw : x.WellFormed) (a : Nat) :
    ¬ Hb x a a :=
  fun h => absurd (hw.hbForward a a h) (Nat.lt_irrefl a)

end Gabbro.Core.Ref
