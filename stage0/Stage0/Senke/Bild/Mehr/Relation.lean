/-
  File:      stage0/Stage0/Senke/Bild/Mehr/Relation.lean
  Subject:   THE SIMULATION RELATION of the multi-thread image theorem (package MT1). `MTRel P O passes L c K S X mk`
             relates a configuration `c` of the IR process (shared memory, threads) to a thread machine `K` of
             machine G, through
             * `S i` -- per live runner thread its `Solo` (state, solo memory, footprint, write set),
             * `X i` -- per runner thread its G position (`MLage`: body frame, G thread, boundary, view machine),
             * `mk` -- the COMMITTED memory: the world of `K` in the layout `L`.
             Fields: the threads of `c` are exactly the threads with a `Solo`, at its state (`zustand`, `lebend`);
             the memory part (`mem`, `Verschmolzen`); every position satisfies the chain's premises (`lage`) on the
             same program, oracle, passes and layout (`prog`); every thread's state is where its solo run from its
             boundary stands (`solo`); its G thread is live in `K`, joins nothing, belongs to no other runner thread
             and stands in `K` at the thread's boundary (`lebtG`, `inj`, `amRand`); the committed memory holds `K`'s
             world (`welt`) and the shared memory equals it at every byte no thread may write in its current
             segment (`aussen`). Machine G moves only at segment ends (package MT2), so inside segments `K` stutters.
             `MTRel.nach`: the relation after a change of thread `i` alone that keeps its footprint and write set
             and changes the memory inside its write set only.
-/
module
public import Stage0.Senke.Bild.Mehr.Lage
public import Stage0.Senke.Bild.Mehr.Fuss
public import Stage0.Senke.Bild.Mehr.Prozess
public import Grammatik.Nebenlaeufigkeit.Allgemein.Threads.FadenMaschine
@[expose] public section

namespace Gabbro.Stage0.Senke.BildMehr

open Gabbro.Grammatik Gabbro.Stage0.Senke Gabbro.Stage0.Senke.BildLauf Runner.IR

set_option linter.unusedSectionVars false

variable {D : Deklaration} [Kern]

/-- **The simulation relation** between the IR process and the thread machine of machine G. -/
structure MTRel (P : Programm D) (O : Orakel D) (passes : Nat) (L : Lay D) (c : PCfg) (K : FadenMaschine D)
    (S : Nat → Option Solo) (X : Nat → MLage D) (mk : Runner.Mem) : Prop where
  zustand : ∀ i s, S i = some s → c.ths[i]? = some (some s.r)
  lebend : ∀ i r, c.ths[i]? = some (some r) → ∃ s, S i = some s
  mem : Verschmolzen c.m S
  lage : ∀ i s, S i = some s → (X i).Ok
  prog : ∀ i s, S i = some s → (X i).B.P = P ∧ (X i).B.O = O ∧ (X i).B.passes = passes ∧ (X i).B.L = L
  solo : ∀ i s, S i = some s → SoloLauf (X i).start (X i).mb s.r s.m
  lebtG : ∀ i s, S i = some s → K.lebt (X i).thr = true ∧ K.wartet (X i).thr = []
  inj : ∀ i j s u, S i = some s → S j = some u → (X i).thr = (X j).thr → i = j
  amRand : ∀ i s, S i = some s → K.m.faeden (X i).thr = (X i).M.faeden (X i).thr
  welt : WeltAt mk L (K.m.speicher.welt [])
  aussen : ∀ y, (∀ i s, S i = some s → ¬ s.Wr y) → GleichAt c.m mk y

/-- Startup can have allocated root slots before any lowered body is
    registered. The committed view is already the exact source world. -/
theorem MTRel.no_registered_threads {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {state : FadenMaschine D} (positions : Nat → MLage D)
    (empty : ∀ (i : Nat) (r : Runner.Res T), c.ths[i]? ≠ some (some r))
    (world : WeltAt c.m L (state.m.speicher.welt [])) :
    MTRel P O passes L c state (fun _ => none) positions c.m where
  zustand := fun _ _ h => by cases h
  lebend := fun i r h => (empty i r h).elim
  mem := {
    gleich := fun _ _ h => by cases h
    wrF := fun _ _ h => by cases h
    getrennt := fun _ _ _ _ _ h => by cases h }
  lage := fun _ _ h => by cases h
  prog := fun _ _ h => by cases h
  solo := fun _ _ h => by cases h
  lebtG := fun _ _ h => by cases h
  inj := fun _ _ _ _ h => by cases h
  amRand := fun _ _ h => by cases h
  welt := world
  aussen := fun address _ => GleichAt.refl _ address

/-- Retiring a body discards just its local execution snapshot. Any
    bytes it could write are published in the committed memory before
    the other threads continue. -/
theorem MTRel.retire {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {state : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D}
    {committed published : Runner.Mem} {i : Nat}
    (related : MTRel P O passes L c state S X committed)
    (inside : i < c.ths.length)
    (world : WeltAt published L (state.m.speicher.welt []))
    (written : ∀ {s byte}, S i = some s → s.Wr byte → GleichAt c.m published byte)
    (kept : ∀ byte, (∀ s, S i = some s → ¬ s.Wr byte) → GleichAt committed published byte) :
    MTRel P O passes L ⟨c.m, c.ths.set i none⟩ state
      (fun j => if j = i then none else S j) X published := by
  have old {j : Nat} {s : Solo} (present : (if j = i then none else S j) = some s) :
      j ≠ i ∧ S j = some s := by
    by_cases same : j = i
    · simp only [if_pos same, reduceCtorEq] at present
    · exact ⟨same, by simpa only [if_neg same] using present⟩
  refine {
    zustand := ?_
    lebend := ?_
    mem := ⟨fun _ _ h => related.mem.gleich _ _ (old h).2,
      fun _ _ h => related.mem.wrF _ _ (old h).2,
      fun _ _ _ _ different h k => related.mem.getrennt _ _ _ _ different (old h).2 (old k).2⟩
    lage := fun _ _ h => related.lage _ _ (old h).2
    prog := fun _ _ h => related.prog _ _ (old h).2
    solo := fun _ _ h => related.solo _ _ (old h).2
    lebtG := fun _ _ h => related.lebtG _ _ (old h).2
    inj := fun _ _ _ _ h k => related.inj _ _ _ _ (old h).2 (old k).2
    amRand := fun _ _ h => related.amRand _ _ (old h).2
    welt := world
    aussen := ?_ }
  · intro j s present
    obtain ⟨different, previous⟩ := old present
    rw [List.getElem?_set_ne (Ne.symm different)]
    exact related.zustand j s previous
  · intro j r active
    by_cases same : j = i
    · subst j
      rw [List.getElem?_set_self inside] at active
      cases active
    · rw [List.getElem?_set_ne (Ne.symm same)] at active
      obtain ⟨s, present⟩ := related.lebend j r active
      exact ⟨s, by simpa only [if_neg same] using present⟩
  · intro byte outside
    by_cases retired : ∃ s, S i = some s ∧ s.Wr byte
    · obtain ⟨s, present, writes⟩ := retired
      exact written present writes
    · have atSlot (s : Solo) (present : S i = some s) : ¬ s.Wr byte :=
        fun writes => retired ⟨s, present, writes⟩
      refine (related.aussen byte ?_).trans (kept byte atSlot)
      intro j s present
      by_cases same : j = i
      · subst j
        exact atSlot s present
      · exact outside j s (by simpa only [if_neg same] using present)

/-- A retiring thread whose outstanding writes are below the world
    can publish its private bytes without moving the source machine. -/
theorem MTRel.retire_stack {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {state : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D}
    {committed : Runner.Mem} {i : Nat}
    (related : MTRel P O passes L c state S X committed) (inside : i < c.ths.length)
    (layout : LayIn L)
    (privateWrites : ∀ s, S i = some s → ∀ byte, s.Wr byte → byte.toNat < L.lo) :
    ∃ published, MTRel P O passes L ⟨c.m, c.ths.set i none⟩ state
      (fun j => if j = i then none else S j) X published := by
  classical
  let written (byte : Runner.W) := ∃ s, S i = some s ∧ s.Wr byte
  let published : Runner.Mem :=
    ⟨fun byte => if written byte then c.m.b byte else committed.b byte,
      fun byte => if written byte then c.m.rd byte else committed.rd byte,
      fun byte => if written byte then c.m.wr byte else committed.wr byte⟩
  have kept {byte : Runner.W} (above : L.lo ≤ byte.toNat) : ¬ written byte := by
    rintro ⟨s, present, writes⟩
    exact (Nat.not_lt_of_ge above) (privateWrites s present byte writes)
  refine ⟨published, related.retire inside ?_ ?_ ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t f k present
      obtain ⟨first, last⟩ := layout.1 t f k present
      exact ValueAt.congr_read_bytes (last.trans_lt (layout.2.2.trans (by decide)))
        (fun byte atStart _ => by simp only [published, if_neg (kept (first.trans atStart)), and_self])
        (related.welt.1 t f k present)
    · intro g
      obtain ⟨first, last⟩ := layout.2.1 g
      exact ValueAt.congr_read_bytes (last.trans_lt (layout.2.2.trans (by decide)))
        (fun byte atStart _ => by simp only [published, if_neg (kept (first.trans atStart)), and_self])
        (related.welt.2.1 g)
    · intro address first last
      have exactAddress : (BitVec.ofNat 64 address).toNat = address := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (last.trans (layout.2.2.trans (by decide)))]
      have above : L.lo ≤ (BitVec.ofNat 64 address).toNat := exactAddress.symm ▸ first
      simpa only [published, if_neg (kept above)] using related.welt.2.2 address first last
  · intro s byte present writes
    have changed : written byte := ⟨s, present, writes⟩
    simp only [GleichAt, published, if_pos changed, and_self]
  · intro byte outside
    have unchanged : ¬ written byte := fun ⟨s, present, writes⟩ => outside s present writes
    simp only [GleichAt, published, if_neg unchanged, and_self]

/-- Whatever a field asks of every thread with a `Solo`, it asks after a replacement too. -/
theorem setzeS_alt {S : Nat → Option Solo} {i j : Nat} {s s' u : Solo} (hi : S i = some s)
    (h : setzeS S i s' j = some u) : ∃ u0, S j = some u0 := by
  rcases setzeS_fall h with ⟨rfl, -⟩ | ⟨-, h⟩
  · exact ⟨s, hi⟩
  · exact ⟨u, h⟩

/-- **The relation after a change of thread `i` alone**: thread `i` has a new `Solo` with the same footprint and
    write set, whose state the new configuration holds and whose solo run continues the position; every other thread
    is unchanged; the memory part holds; the shared memory changed inside `i`'s write set only. `K`, the positions
    and the committed memory are kept: machine G stutters. -/
theorem MTRel.nach {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D} {c c' : PCfg}
    {K : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D} {mk : Runner.Mem}
    (hR : MTRel P O passes L c K S X mk) {i : Nat} {s s' : Solo} (hi : S i = some s)
    (hW : s'.Wr = s.Wr) (hthi : c'.ths[i]? = some (some s'.r))
    (hthj : ∀ j, j ≠ i → c'.ths[j]? = c.ths[j]?) (hmem : Verschmolzen c'.m (setzeS S i s'))
    (hsolo : SoloLauf (X i).start (X i).mb s'.r s'.m) (hau : ∀ y, ¬ s.Wr y → GleichAt c'.m c.m y) :
    MTRel P O passes L c' K (setzeS S i s') X mk where
  zustand := by
    intro j u hu
    rcases setzeS_fall hu with ⟨rfl, rfl⟩ | ⟨hj, hu⟩
    · exact hthi
    · rw [hthj j hj]
      exact hR.zustand j u hu
  lebend := by
    intro j r hr
    by_cases hj : j = i
    · exact ⟨s', by rw [hj]; exact setzeS_self S i s'⟩
    · rw [hthj j hj] at hr
      obtain ⟨u, hu⟩ := hR.lebend j r hr
      exact ⟨u, by rw [setzeS_ne S s' hj]; exact hu⟩
  mem := hmem
  lage := fun j _ hu => by
    obtain ⟨u0, hu0⟩ := setzeS_alt hi hu
    exact hR.lage j u0 hu0
  prog := fun j _ hu => by
    obtain ⟨u0, hu0⟩ := setzeS_alt hi hu
    exact hR.prog j u0 hu0
  solo := by
    intro j u hu
    rcases setzeS_fall hu with ⟨rfl, rfl⟩ | ⟨_, hu⟩
    · exact hsolo
    · exact hR.solo j u hu
  lebtG := fun j _ hu => by
    obtain ⟨u0, hu0⟩ := setzeS_alt hi hu
    exact hR.lebtG j u0 hu0
  inj := fun j1 j2 _ _ hu1 hu2 e => by
    obtain ⟨v1, hv1⟩ := setzeS_alt hi hu1
    obtain ⟨v2, hv2⟩ := setzeS_alt hi hu2
    exact hR.inj j1 j2 v1 v2 hv1 hv2 e
  amRand := fun j _ hu => by
    obtain ⟨u0, hu0⟩ := setzeS_alt hi hu
    exact hR.amRand j u0 hu0
  welt := hR.welt
  aussen := by
    intro y hy
    have hs : ¬ s.Wr y := by
      rw [← hW]
      exact hy i s' (setzeS_self S i s')
    refine (hau y hs).trans (hR.aussen y fun j u hu => ?_)
    by_cases hj : j = i
    · rw [hj, hi] at hu
      cases hu
      exact hs
    · exact hy j u (by rw [setzeS_ne S s' hj]; exact hu)

/-- A freshly activated root has no lowered body thread yet. Adding its
    empty body slot preserves the existing simulation and all snapshots. -/
theorem MTRel.append_pending_root {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {before after : FadenMaschine D} {S : Nat → Option Solo}
    {X : Nat → MLage D} {committed : Runner.Mem}
    (related : MTRel P O passes L c before S X committed)
    (machine : after.m = before.m) (waiting : after.wartet = before.wartet)
    (live : ∀ i, before.lebt i = true → after.lebt i = true) :
    MTRel P O passes L ⟨c.m, c.ths ++ [none]⟩ after S X committed := by
  refine {
    zustand := ?_
    lebend := ?_
    mem := related.mem
    lage := related.lage
    prog := related.prog
    solo := related.solo
    lebtG := ?_
    inj := related.inj
    amRand := ?_
    welt := ?_
    aussen := related.aussen }
  · intro i s known
    have found := related.zustand i s known
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1).trans found
  · intro i r found
    change (c.ths ++ [none])[i]? = some (some r) at found
    by_cases inside : i < c.ths.length
    · rw [List.getElem?_append_left inside] at found
      exact related.lebend i r found
    · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at found
      cases offset : i - c.ths.length <;> rw [offset] at found <;> cases found
  · intro i s known
    obtain ⟨resident, ready⟩ := related.lebtG i s known
    exact ⟨live _ resident, waiting.symm ▸ ready⟩
  · rw [machine]
    exact related.amRand
  · rw [machine]
    exact related.welt

/-- Updating bytes outside every admitted read set preserves the solo
    snapshots. Publish those bytes in the committed memory as well. -/
theorem MTRel.commit_disjoint_update {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {state : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D}
    {committed projected published : Runner.Mem} {region : Runner.W → Prop}
    (related : MTRel P O passes L c state S X committed)
    (outside : ∀ i s, S i = some s → ∀ byte, region byte → ¬ s.F byte)
    (unmodified : GleichAuf (fun byte => ¬ region byte) projected c.m)
    (unpublished : GleichAuf (fun byte => ¬ region byte) published committed)
    (updated : GleichAuf region projected published)
    (world : WeltAt published L (state.m.speicher.welt [])) :
    MTRel P O passes L ⟨projected, c.ths⟩ state S X published := by
  refine { related with
    mem := { related.mem with gleich := ?_ }
    welt := world
    aussen := ?_ }
  · intro i s present byte readable
    exact (unmodified byte (fun touched => outside i s present byte touched readable)).trans
      (related.mem.gleich i s present byte readable)
  · intro byte untouched
    by_cases inside : region byte
    · exact updated byte inside
    · exact (unmodified byte inside).trans ((related.aussen byte untouched).trans (unpublished byte inside).symm)

/-- A store outside every admitted body's read set leaves its snapshot
    valid. Publishing the same bytes in the committed memory preserves
    the relation when the typed world stays unchanged. -/
theorem MTRel.commit_disjoint_store {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {state : FadenMaschine D} {S : Nat → Option Solo} {X : Nat → MLage D}
    {committed : Runner.Mem} {address : Runner.W} {value : Nat}
    (related : MTRel P O passes L c state S X committed)
    (outside : ∀ i s, S i = some s → ∀ byte, fenster address byte → ¬ s.F byte)
    (world : WeltAt (Runner.Mem.write committed address 8 value) L (state.m.speicher.welt [])) :
    MTRel P O passes L ⟨Runner.Mem.write c.m address 8 value, c.ths⟩ state S X
      (Runner.Mem.write committed address 8 value) := by
  refine related.commit_disjoint_update outside
    (fun byte hit => (write_nurIn c.m address value).gleichAt hit)
    (fun byte hit => (write_nurIn committed address value).gleichAt hit) ?_ world
  exact gleich_write (fun byte touched => related.aussen byte (fun i s present writable =>
    outside i s present byte touched (related.mem.wrF i s present byte writable))) value

/-- Once startup enters a lowered body, replace its empty slot by the
    exact source position. Existing threads and the committed GX world
    retain their relation through the startup's private writes. -/
theorem MTRel.enter_pending_root {P : Programm D} {O : Orakel D} {passes : Nat} {L : Lay D}
    {c : PCfg} {state : FadenMaschine D} {S : Nat → Option Solo}
    {X : Nat → MLage D} {committed memory : Runner.Mem} {i : Nat} {entry : MLage D}
    (related : MTRel P O passes L c state S X committed)
    (empty : c.ths[i]? = some none)
    (entryOK : entry.Ok) (exactProgram : entry.B.P = P ∧ entry.B.O = O ∧ entry.B.passes = passes ∧ entry.B.L = L)
    (live : state.lebt entry.thr = true) (waiting : state.wartet entry.thr = [])
    (head : state.m.faeden entry.thr = entry.M.faeden entry.thr)
    (fresh : ∀ j s, S j = some s → (X j).thr ≠ entry.thr)
    (footprint writes : Runner.W → Prop)
    (inside : ∀ byte, writes byte → footprint byte)
    (agrees : GleichAuf footprint memory entry.mb)
    (outside : ∀ byte, ¬ writes byte → GleichAt memory c.m byte)
    (entryPrivate : ∀ j s, S j = some s → ∀ byte, writes byte → ¬ s.F byte)
    (existingPrivate : ∀ j s, S j = some s → ∀ byte, s.Wr byte → ¬ footprint byte) :
    MTRel P O passes L ⟨memory, c.ths.set i (some (.next entry.start))⟩ state
      (setzeS S i ⟨.next entry.start, entry.mb, footprint, writes⟩)
      (fun j => if j = i then entry else X j) committed := by
  let added : Solo := ⟨.next entry.start, entry.mb, footprint, writes⟩
  have slot := (List.getElem?_eq_some_iff.mp empty).1
  have ready (j : Nat) (s : Solo) (found : setzeS S i added j = some s) :
      j = i ∧ s = added ∨ j ≠ i ∧ S j = some s := setzeS_fall found
  refine {
    zustand := ?_
    lebend := ?_
    mem := ⟨?_, ?_, ?_⟩
    lage := ?_
    prog := ?_
    solo := ?_
    lebtG := ?_
    inj := ?_
    amRand := ?_
    welt := related.welt
    aussen := ?_ }
  · intro j s known
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨other, previous⟩
    · exact List.getElem?_set_self slot
    · exact (List.getElem?_set_ne other.symm).trans (related.zustand j s previous)
  · intro j r found
    by_cases same : j = i
    · subst j
      exact ⟨added, setzeS_self _ _ _⟩
    · change (c.ths.set i (some (.next entry.start)))[j]? = some (some r) at found
      rw [List.getElem?_set_ne (Ne.symm same)] at found
      obtain ⟨s, previous⟩ := related.lebend j r found
      exact ⟨s, (setzeS_ne S added same).trans previous⟩
  · intro j s known byte read
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨_, previous⟩
    · exact agrees byte read
    · exact (outside byte (fun written => entryPrivate j s previous byte written read)).trans
        (related.mem.gleich j s previous byte read)
  · intro j s known byte written
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨_, previous⟩
    · exact inside byte written
    · exact related.mem.wrF j s previous byte written
  · intro j k s u distinct left right byte written
    rcases ready j s left with ⟨rfl, rfl⟩ | ⟨_, leftOld⟩ <;>
      rcases ready k u right with ⟨rfl, rfl⟩ | ⟨_, rightOld⟩
    · exact (distinct rfl).elim
    · exact entryPrivate k u rightOld byte written
    · exact existingPrivate j s leftOld byte written
    · exact related.mem.getrennt j k s u distinct leftOld rightOld byte written
  · intro j s known
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨other, previous⟩
    · simpa only [ite_true] using entryOK
    · simpa only [ite_eq_right other] using related.lage j s previous
  · intro j s known
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨other, previous⟩
    · simpa only [ite_true] using exactProgram
    · simpa only [ite_eq_right other] using related.prog j s previous
  · intro j s known
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨other, previous⟩
    · simpa only [ite_true] using soloLauf_start entry.start entry.mb
    · simpa only [ite_eq_right other] using related.solo j s previous
  · intro j s known
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨other, previous⟩
    · simpa only [ite_true] using And.intro live waiting
    · simpa only [ite_eq_right other] using related.lebtG j s previous
  · intro j k s u left right same
    rcases ready j s left with ⟨rfl, rfl⟩ | ⟨otherJ, leftOld⟩ <;>
      rcases ready k u right with ⟨rfl, rfl⟩ | ⟨otherK, rightOld⟩
    · rfl
    · simp only [ite_true, ite_eq_right otherK] at same
      exact (fresh k u rightOld same.symm).elim
    · simp only [ite_eq_right otherJ, ite_true] at same
      exact (fresh j s leftOld same).elim
    · simp only [ite_eq_right otherJ, ite_eq_right otherK] at same
      exact related.inj j k s u leftOld rightOld same
  · intro j s known
    rcases ready j s known with ⟨rfl, rfl⟩ | ⟨other, previous⟩
    · simpa only [ite_true] using head
    · simpa only [ite_eq_right other] using related.amRand j s previous
  · intro byte unwritten
    refine (outside byte (unwritten i added (setzeS_self _ _ _))).trans (related.aussen byte ?_)
    intro j s previous
    have other : j ≠ i := by
      intro same
      subst j
      have present := related.zustand i s previous
      rw [empty] at present
      cases present
    exact unwritten j s ((setzeS_ne S added other).trans previous)

end Gabbro.Stage0.Senke.BildMehr
