module

public import Core.Trusted.Axiomatic.Reach
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Proofs.Platform.Hardware

/-
  The legs of reach and of masked faults are not degenerate: a context whose reach has no channel and that
  sends breaks reach in A and in B, and a set whose only execution has a fault does not mask it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations in which context `0` has an empty reach. -/
def noReachDecl : Decl := { probDecl [] with reach := fun _ => some ([], []) }

/-- A send of a context with an empty reach breaks reach in A. -/
theorem reachKept_refutable :
    ¬ ReachKept noReachDecl (State.empty fun _ => 0) [.send 0 ⟨0, 0, 0⟩ 0 false none] := by
  intro h
  have h0 := (h 0 _ List.getElem?_cons_zero).2 ([], []) rfl
  cases h0

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A send of a context with an empty reach breaks reach in B. -/
theorem execution_reachKept_refutable :
    ¬ (Execution.ofList [.send 0 ⟨0, 0, 0⟩ 0 false none] fun _ => 0).ReachKept (fun _ => some ([], []))
      (fun _ => false) (fun _ => some (1, 0)) (fun _ => []) := by
  intro h
  have h0 := (h 0 _ List.getElem?_cons_zero).2 ([], []) rfl
  cases h0

/-- The execution whose only event is a fault of the memory. -/
def faultOnly : Execution := Execution.ofList [.fault 0 1] fun _ => 0

/-- Masking can fail: in the set whose only execution has a fault, no fault-free execution exists. -/
theorem faultsMasked_refutable : ¬ FaultsMasked (fun x => x = faultOnly) (fun _ => false) 1 none := by
  intro h
  have hk : faultOnly.FaultsAtMost 1 := by
    refine ⟨[0], Nat.le_refl _, fun i l v hi => ?_⟩
    cases i with
    | zero =>
      change [Ev.fault 0 1][0]? = some _ at hi
      rw [List.getElem?_cons_zero] at hi
      cases hi
      exact List.mem_singleton_self _
    | succ i =>
      change [Ev.fault 0 1][i + 1]? = some _ at hi
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hi
      cases hi
  obtain ⟨y, hy, hnf, _⟩ := h.2 faultOnly rfl hk
  subst hy
  exact hnf 0 0 1 List.getElem?_cons_zero

/-- The empty execution. -/
def noEventExec : Execution :=
  ⟨0, fun _ => none, fun _ _ => False, fun _ _ => False, fun _ => 0, none, fun _ => 0, fun _ => 0,
    fun _ => none⟩

/-- Predicate nonemptiness only (not the goal leg's premise bundle; see the bundle lemma below): the widened
    `FaultsMasked` over the two-element set of the faulty and the empty execution, with a bound of one fault. -/
theorem faultsMasked_twoElement :
    FaultsMasked (fun x => x = faultOnly ∨ x = noEventExec) (fun _ => false) 1 none := by
  have hclean : ∀ i l v, noEventExec.event i ≠ some (.fault l v) := fun i l v hi => by cases hi
  have hnil : ∀ c es es', noEventExec.BeforeDetection Ev.untimed c none es →
      noEventExec.ThreadIs Ev.untimed c es' → es = [] ∧ es' = [] := by
    intro c es es' hbd hti
    constructor
    · obtain ⟨is, _, his, hmap⟩ := hbd
      cases is with
      | nil =>
        cases es with
        | nil => rfl
        | cons e es => cases hmap
      | cons a tl =>
        have ha := (his a).mp List.mem_cons_self
        obtain ⟨e, he, -⟩ := ha
        cases he
    · obtain ⟨is, _, his, hmap⟩ := hti
      cases is with
      | nil =>
        cases es' with
        | nil => rfl
        | cons e es' => cases hmap
      | cons a tl =>
        have ha := (his a).mp List.mem_cons_self
        obtain ⟨e, he, -⟩ := ha
        cases he
  refine ⟨?_, ?_⟩
  · intro pt hp
    cases hp
  · intro x hx _
    rcases hx with rfl | rfl
    · refine ⟨noEventExec, Or.inr rfl, hclean, ?_, ?_⟩
      · have hd : faultOnly.firstDetection none = none := rfl
        rw [hd]
        show noEventExec.envUpTo (fun _ => false) none = faultOnly.envUpTo (fun _ => false) none
        rfl
      · intro c es es' hbd hti
        have hes : es = [] := by
          obtain ⟨is, _, his, hmap⟩ := hbd
          cases is with
          | nil =>
            cases es with
            | nil => rfl
            | cons e es => cases hmap
          | cons a tl =>
            have ha := (his a).mp List.mem_cons_self
            obtain ⟨e, he, hctx, hof, -⟩ := ha
            cases a with
            | zero =>
              change [Ev.fault 0 1][0]? = some e at he
              rw [List.getElem?_cons_zero] at he
              cases he
              cases hof
            | succ a =>
              change [Ev.fault 0 1][a + 1]? = some _ at he
              rw [List.getElem?_cons_succ, List.getElem?_nil] at he
              cases he
        have hes' : es' = [] := by
          obtain ⟨is, _, his, hmap⟩ := hti
          cases is with
          | nil =>
            cases es' with
            | nil => rfl
            | cons e es' => cases hmap
          | cons a tl =>
            have ha := (his a).mp List.mem_cons_self
            obtain ⟨e, he, -⟩ := ha
            cases he
        subst hes
        subst hes'
        refine ⟨⟨[], rfl⟩, fun _ => rfl⟩
    · refine ⟨noEventExec, Or.inr rfl, hclean, ?_, ?_⟩
      · have hd : noEventExec.firstDetection none = none := rfl
        rw [hd]
      · intro c es es' hbd hti
        obtain ⟨hes, hes'⟩ := hnil c es es' hbd hti
        subst hes
        subst hes'
        refine ⟨⟨[], rfl⟩, fun _ => rfl⟩

/-- Two program-order enumerations of the same events of a context are the same list: program order is
    irreflexive, transitive and total on the context's non-hardware, non-timing events. -/
theorem po_pairwise_eq {x : Execution} {c : Ctx}
    (hirr : ∀ i, ¬ x.po i i) (htrans : ∀ i j k, x.po i j → x.po j k → x.po i k)
    (htot : ∀ i j, i ≠ j →
      (∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
      (∃ e, x.event j = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
      x.po i j ∨ x.po j i)
    {l1 l2 : List Nat} (h1 : l1.Pairwise x.po) (h2 : l2.Pairwise x.po)
    (hset : ∀ i, i ∈ l1 ↔ i ∈ l2)
    (hmem : ∀ i, i ∈ l1 →
      ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) :
    l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b s => exact absurd ((hset b).mpr List.mem_cons_self) List.not_mem_nil
  | cons a t ih =>
    cases l2 with
    | nil => exact absurd ((hset a).mp List.mem_cons_self) List.not_mem_nil
    | cons b s =>
      have h1c := List.pairwise_cons.mp h1
      have h2c := List.pairwise_cons.mp h2
      have hab_eq : b = a := by
        by_contra hne
        have hbmem : b ∈ a :: t := (hset b).mpr List.mem_cons_self
        have hamem : a ∈ b :: s := (hset a).mp List.mem_cons_self
        have hbt : b ∈ t := by
          rcases List.mem_cons.mp hbmem with h | h
          · exact absurd h hne
          · exact h
        have hat : a ∈ s := by
          rcases List.mem_cons.mp hamem with h | h
          · exact absurd h.symm hne
          · exact h
        exact hirr a (htrans a b a (h1c.1 b hbt) (h2c.1 a hat))
      subst hab_eq
      have hset' : ∀ i, i ∈ t ↔ i ∈ s := by
        intro i
        constructor
        · intro hi
          have hi2 : i ∈ b :: s := (hset i).mp (List.mem_cons_of_mem b hi)
          rcases List.mem_cons.mp hi2 with h | h
          · have hpo := h1c.1 i hi
            rw [h] at hpo
            exact (hirr b hpo).elim
          · exact h
        · intro hi
          have hi2 : i ∈ b :: t := (hset i).mpr (List.mem_cons_of_mem b hi)
          rcases List.mem_cons.mp hi2 with h | h
          · have hpo := h2c.1 i hi
            rw [h] at hpo
            exact (hirr b hpo).elim
          · exact h
      have hmem' : ∀ i, i ∈ t →
          ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false :=
        fun i hi => hmem i (List.mem_cons_of_mem b hi)
      exact congrArg (List.cons b) (ih h1c.2 h2c.2 hset' hmem')

/-- Mapping with `some` is injective on lists. -/
theorem map_some_eq {α : Type} {l1 l2 : List α}
    (h : l1.map Option.some = l2.map Option.some) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b s => cases h
  | cons a t ih =>
    cases l2 with
    | nil => cases h
    | cons b s =>
      simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at h
      rw [h.1, ih h.2]

/-- With no detection point, no step detects a fault. -/
theorem detects_none (x : Execution) (i : Nat) : x.detects none i = false := by
  unfold Execution.detects
  cases hev : x.event i with
  | none => rfl
  | some e =>
    cases e <;> rfl

/-- With no detection point, there is no last detection. -/
theorem firstDetection_none (x : Execution) : x.firstDetection none = none :=
  List.find?_eq_none.mpr fun i _ h => by
    rw [detects_none x i] at h
    cases h

/-- Masking with bound zero, over executions whose program order has the stated shape: an execution with at
    most zero fault locations has no fault at all, so it masks itself (the same environment steps, the same
    course of every context). -/
theorem faultsMasked_zero {E : Execution → Prop} {outside : Ctx → Bool}
    (hpo : ∀ x, E x → (∀ i, ¬ x.po i i) ∧ (∀ i j k, x.po i j → x.po j k → x.po i k) ∧
      ∀ c i j, i ≠ j →
        (∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
        (∃ e, x.event j = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
        x.po i j ∨ x.po j i) :
    FaultsMasked E outside 0 none := by
  refine ⟨?_, ?_⟩
  · intro pt hp
    cases hp
  · intro x hx hk
    obtain ⟨ls, hls, hfault⟩ := hk
    have hls0 : ls = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hls)
    have hfree : ∀ i l v, x.event i ≠ some (.fault l v) := by
      intro i l v hi
      have hmem := hfault i l v hi
      rw [hls0] at hmem
      exact List.not_mem_nil hmem
    obtain ⟨hirr, htrans, htot⟩ := hpo x hx
    refine ⟨x, hx, hfree, ?_, ?_⟩
    · rw [firstDetection_none x]
    · intro c es es' hbd hti
      obtain ⟨is, his1, his2, his3⟩ := hbd
      obtain ⟨is', his'1, his'2, his'3⟩ := hti
      have htw_all : ∀ l : List Nat,
          l.takeWhile (fun i => !(List.range (i + 1)).any fun j => x.detects none j) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons a t ih =>
          have hn : ((List.range (a + 1)).any fun j => x.detects none j) = false :=
            List.any_eq_false.mpr fun j _ => by rw [detects_none x j]; nofun
          rw [List.takeWhile_cons_of_pos (by rw [hn]; rfl), ih]
      have htw : is.takeWhile (fun i => !(List.range (i + 1)).any fun j => x.detects none j) = is := htw_all is
      rw [htw] at his3
      have hset : ∀ i, i ∈ is ↔ i ∈ is' := fun i => Iff.trans (his2 i) (his'2 i).symm
      have hmem : ∀ i, i ∈ is →
          ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false :=
        fun i hi => (his2 i).mp hi
      have heq : is = is' := po_pairwise_eq hirr htrans (htot c) his1 his'1 hset hmem
      have hmap : es.map Option.some = es'.map Option.some := by
        rw [← his3, ← his'3, heq]
      have hes : es = es' := map_some_eq hmap
      subst hes
      refine ⟨List.prefix_refl _, ?_⟩
      intro _
      rfl

/-- Satisfiable: the premise bundle of the masked-faults leg of the goal holds jointly with its conclusion
    over `execsA` and `execsB` — an accepted program text that declares a fault envelope of bound zero (so
    row 3, `reliable`, is not forced and the hardware may fault in memory while row 7 keeps its registers
    reliable), on faulting hardware whose selected row holds, and `FaultsMasked` with bound zero over both
    execution sets of that program on that hardware (every execution it masks has no fault location at all
    and masks itself). -/
theorem FaultsMasked_erfuellbar :
    ∃ (M : Gabbro.Core.Goal.CodeModel) (p : String) (h : Hw), M.accepts p ∧
      M.rowsHold p h ∧ (M.decl p).faults = some (0, none) ∧
      FaultsMasked (M.execsA p h) (M.decl p).outside 0 none ∧
      FaultsMasked (M.execsB p h) (M.decl p).outside 0 none := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pool := none
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, clock := fun _ _ => 0,
    storeBypass := false,
    bufferSampling := false, specBarrier := true, specFollowsCode := true, rsbSafe := true, bhiSafe := true,
    divStaleSafe := true, cpuFaults := false,
    faults := true, crashes := false, dmaCoherent := true, iommuFlushOnRevoke := true,
    persistAtomic8 := true, blindHost := false, domLevel := fun _ => 0, reveals := fun _ => 0, freeTold := false,
    specWindow := 0, stableHw := true, noPartialReset := true } with hhdef
  set M : Gabbro.Core.Goal.CodeModel := {
    elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => true, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => []⟩ } with hMdef
  have hcode0 : (M.code "declare faults 0\n").instr = fun _ => none := rfl
  have hmac : ¬ ((∃ pc r k d pu, (M.code "declare faults 0\n").instr pc =
        some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code "declare faults 0\n").instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code "declare faults 0\n").instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code "declare faults 0\n").instr pc =
        some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code "declare faults 0\n").instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) := by
    rintro (⟨pc, r, k, d, pu, hpc⟩ | ⟨pc, k, n, pu, al, hpc⟩ | ⟨pc, k, d, hpc⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, hpc⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, hpc⟩) <;>
      rw [hcode0] at hpc <;> cases hpc
  have hct : ¬ ∃ pc r a b, (M.code "declare faults 0\n").instr pc =
      some (.ctEq r a b) := by
    rintro ⟨pc, r, a, b, hpc⟩
    rw [hcode0] at hpc
    cases hpc
  have hblind : ¬ ((S.osCatalogue (osOfText "declare faults 0\n")).map
      fun c => c.io.blind).getD false = true := by
    intro hh
    change (false = true) at hh
    cases hh
  have hf : (M.decl "declare faults 0\n").faults = some (0, none) := rfl
  have hfne : ¬ (M.decl "declare faults 0\n").faults = none := by
    rw [hf]
    intro hh
    cases hh
  have htext0 : rowsOfText "declare faults 0\n" = [29, 30] := rfl
  have hrows : M.rowsOf "declare faults 0\n" = [29, 30] := by
    simp only [Gabbro.Core.Goal.CodeModel.rowsOf, htext0]
  have hpoB : ∀ x, M.execsB "declare faults 0\n" h x → (∀ i, ¬ x.po i i) ∧
      (∀ i j k, x.po i j → x.po j k → x.po i k) ∧
      ∀ c i j, i ≠ j →
        (∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
        (∃ e, x.event j = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
        x.po i j ∨ x.po j i := by
    intro x hx
    refine ⟨hx.1.2.2.1.poIrrefl, hx.1.2.2.1.poTrans, ?_⟩
    intro c i j hij hi hj
    obtain ⟨e1, he1, hctx1, hw1, -⟩ := hi
    obtain ⟨e2, he2, hctx2, hw2, -⟩ := hj
    exact hx.1.2.2.1.poTotal i j e1 e2 hij he1 he2 (by rw [hctx1, hctx2]) hw1 hw2
  have hpoA : ∀ x, M.execsA "declare faults 0\n" h x → (∀ i, ¬ x.po i i) ∧
      (∀ i j k, x.po i j → x.po j k → x.po i k) ∧
      ∀ c i j, i ≠ j →
        (∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
        (∃ e, x.event j = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) →
        x.po i j ∨ x.po j i := by
    intro x hx
    obtain ⟨es, u, -, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      exact Nat.lt_irrefl i hi.1
    · intro i j k hij hjk
      obtain ⟨hij_lt, a, b, hai, hbj, hctx, hwa, -⟩ := hij
      obtain ⟨hjk_lt, b', c2, hbj', hck, hctx', -, hwc⟩ := hjk
      have hbb : b = b' := Option.some_inj.mp (hbj.symm.trans hbj')
      subst hbb
      exact ⟨Nat.lt_trans hij_lt hjk_lt, a, c2, hai, hck, hctx.trans hctx', hwa, hwc⟩
    · intro c i j hij hi hj
      obtain ⟨e1, he1, hctx1, hw1, -⟩ := hi
      obtain ⟨e2, he2, hctx2, hw2, -⟩ := hj
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exact Or.inl ⟨hlt, e1, e2, he1, he2, by rw [hctx1, hctx2], hw1, hw2⟩
      · exact absurd heq hij
      · exact Or.inr ⟨hgt, e2, e1, he2, he1, by rw [hctx2, hctx1], hw2, hw1⟩
  refine ⟨M, "declare faults 0\n", h, rfl, ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩, hf,
    faultsMasked_zero hpoA, faultsMasked_zero hpoB⟩
  · intro i hi
    rw [hrows] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · exact ⟨⟨9, by decide, rfl⟩, fun _ _ _ => Nat.zero_lt_one⟩

end Gabbro.Core.Axiomatic
