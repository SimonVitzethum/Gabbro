module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbBEnds.ExecEndsB
public import Core.Trusted.Proofs.K3.PG.PrefixB
public import Core.Trusted.Proofs.K3.B.PortableB
public import Core.Trusted.Proofs.K3.PG.FormsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.ProbB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Classified-event infrastructure for executions of (and appended to) `p_ends` over
  B (assignment K3-W8, continuation r4): an execution built from a list whose events
  all have the classified form of `p_ends` keeps the runtime and multi-copy
  atomicity (no access, allocation, lock or join occurs), and a context other than
  `0` does nothing but crash in it. The forms an appended tail of a `p_ends` thread
  may use are the ask, a tick, a touch, an answer at label `0` with a word payload,
  the loop send at label `0` with zero question and payload, and the end.
-/

/-- A classified event of `p_ends` is no memory access. -/
theorem ends_not_access {e : Ev} (h : endsBEventForm e) {hh : Handle} {ea : Event}
    {a : Option Nat} {d : Nat} : e ≠ .access hh ea a d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no allocation. -/
theorem ends_not_alloc {e : Ev} (h : endsBEventForm e) {c b s g o l p du shp : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} : e ≠ .alloc c b s g o l k p du ly shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no spawn. -/
theorem ends_not_spawn {e : Ev} (h : endsBEventForm e) {c c' d : Nat} :
    e ≠ .spawn c c' d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no forced exit. -/
theorem ends_not_preempt {e : Ev} (h : endsBEventForm e) {c c' shp : Nat} {hs : List Handle} :
    e ≠ .preempt c c' hs shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no domain switch. -/
theorem ends_not_switch {e : Ev} (h : endsBEventForm e) {c d shp : Nat} :
    e ≠ .switchDomain c d shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no join. -/
theorem ends_not_join {e : Ev} (h : endsBEventForm e) {c c' : Nat} : e ≠ .join c c' := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no lock acquisition. -/
theorem ends_not_lockAcquire {e : Ev} (h : endsBEventForm e) {c l r : Nat} :
    e ≠ .lockAcquire c l r := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- A classified event of `p_ends` is no lock wait. -/
theorem ends_not_lockWait {e : Ev} (h : endsBEventForm e) {c l : Nat} :
    e ≠ .lockWait c l := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨m, hcase, -, -⟩ | ⟨shp, hcase⟩ | hcase |
    ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l', hcase⟩ <;> simp only [reduceCtorEq] at hcase

/-- Every classified event of `p_ends` is filed under context `0`. -/
theorem ctx0_of_ends {e : Ev} (h : endsBEventForm e) : e.ctx = 0 := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨m, rfl, -, -⟩ | ⟨shp, rfl⟩ | rfl | ⟨l, v, rfl⟩ |
    ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l', rfl⟩ <;> rfl

/-- A built event of a `p_ends` thread appendage: the ask, a tick, a touch, an answer
    at label `0` with a word payload, the loop send, or the end of context `0`. -/
def endsTailForm (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
    (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
    (∃ m, e = .send 0 m 0 false none ∧ m.qid = 0 ∧ m.payload = 0) ∨
    (∃ shp : Nat, e = .endCtx 0 shp)

/-- A built event has the classified form of `p_ends`. -/
theorem endsTailForm_ends {e : Ev} (h : endsTailForm e) : endsBEventForm e := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ |
    ⟨m, rfl, hq, hp⟩ | ⟨shp, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨dd, _rd, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨m, rfl, hq, hp⟩
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    exact Or.inl ⟨shp, rfl⟩

/-- A built event is filed under context `0` and is no hardware event. -/
theorem ctx0_of_endsTail {e : Ev} (h : endsTailForm e) :
    e.ctx = 0 ∧ e.ofHw = false := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    ⟨m, rfl, -, -⟩ | ⟨shp, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- An execution from a list of classified events of `p_ends` is multi-copy atomic
    under any outside reading: no access stands in it. -/
theorem endsForms_mca {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {outside : Ctx → Bool} (hforms : ∀ e ∈ evs, endsBEventForm e) :
    (Execution.ofList evs dom dur).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (Execution.ofList evs dom dur).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact ends_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact ends_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (ends_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim
  · intro j hh e a d v hj
    exact (ends_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim

/-- The runtime of an execution from a list of classified events of `p_ends`: no
    allocation, access, lock or join occurs, so every runtime clause is vacuous except
    the crashes, which the canonical hand-off edges order. -/
theorem endsForms_runtime {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, endsBEventForm e) : Runtime (Execution.ofList evs dom dur) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (Execution.ofList evs dom dur).event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => ends_not_alloc (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs dom dur).event k = some (.access hh e a d) → False :=
    fun hk => ends_not_access (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockWait c l) → False :=
    fun hk => ends_not_lockWait (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList evs dom dur).event k = some (.join c c') → False :=
    fun hk => ends_not_join (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockAcquire c l r) → False :=
    fun hk => ends_not_lockAcquire (hforms _ (List.mem_of_getElem? hk)) rfl
  have hwf := ofList_wellFormed_any (evs := evs) (dom := dom) (dur := dur)
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, _, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _ =>
      (hnoAlloc ha).elim,
    ?_, fun j hh e a d w hj => (hnoAcc hj).elim,
    fun i j c c' l r r' hi => (hnoAcq hi).elim,
    fun j hh e a d hj => (hnoAcc hj).elim,
    ?_, fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun i j hi _ h => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun j hh e a d w v hj => (hnoAcc hj).elim⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
  · intro j hh e a d i hj
    exact (hnoAcc hj).elim
  · intro k i hk hik hikne
    by_cases hlt : i < k
    · exact Or.inl (hwf.crashIn k i hk hlt)
    · have hgt : k < i := by omega
      have hik' : i < evs.length := hik
      refine Or.inr (hwf.crashOut k i hk ⟨evs[i]'hik', ?_⟩ hgt)
      rw [ofList_event]
      exact List.getElem?_eq_getElem hik'

/-- The crash predicate in `crashPairs` holds exactly at crashes. -/
theorem match_crash_eq_true_ends {e : Ev} :
    (match e with | .crash => true | _ => false) = true ↔ e = .crash := by
  cases e <;> constructor <;> intro h <;> first | rfl | cases h

/-- The crash pairs of a suffix of an execution from classified events of `p_ends` are
    pairwise in happens-before. -/
theorem crashPairs_pairwise_ends {dom : Ctx → Nat} {dur : Option (Nat × Nat)} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, endsBEventForm e) →
      (crashPairs pre.length evs).Pairwise
        (fun p q => Hb (Execution.ofList (pre ++ evs) dom dur) p.1 q.1) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _
    exact List.Pairwise.nil
  | cons e evs ih =>
    intro hforms
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      rw [hfilter]
      apply List.Pairwise.cons
      · intro p hp
        obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
        obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
        have hcrashP : p.2 = .crash := match_crash_eq_true_ends.mp hpBeq
        rw [hcrashP] at hk
        have hevHead : (pre ++ .crash :: evs)[pre.length]? = some .crash := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem?_cons_zero]
        have hevP : (pre ++ .crash :: evs)[p.1]? = some .crash := by
          rw [hik, List.getElem?_append_right (by omega)]
          have hsub : pre.length + 1 + k - pre.length = k + 1 := by omega
          rw [hsub, List.getElem?_cons_succ]
          exact hk
        exact hb_crash_left_pg (by omega) hevHead ⟨.crash, hevP⟩
      · exact ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨m, rfl, -, -⟩ | ⟨shp, rfl⟩ | rfl | ⟨l, v, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l', rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hcrash
        · rfl
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) = crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      rw [hfilter]
      exact ih'

/-- The crash events of an execution from classified events of `p_ends` are the events
    of any other context. -/
theorem eventsOf_ne_ends {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0) (hforms : ∀ e ∈ evs, endsBEventForm e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · have hctx0 := ctx0_of_ends hform
      exact (hc (hctx0.symm.trans hctx).symm).elim
    · subst hcrash
      exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
  · intro p hp
    obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
    have hcrash : p.2 = .crash := match_crash_eq_true_ends.mp hpBeq
    refine ⟨?_, Or.inr hcrash⟩
    show (Execution.ofList evs dom dur).event p.1 = some p.2
    rw [hik]
    simp only [Nat.zero_add, ofList_event]
    exact hk
  · exact crashPairs_pairwise_ends (pre := ([] : List Ev)) (evs := evs) hforms

/-- A context does nothing but crash in an execution from classified events of
    `p_ends`: its thread is its crashes. -/
theorem thread_crashPairs_ends {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {h' : Hw}
    {C : Code} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, endsBEventForm e) → ∀ (t : TCtl) (c : Ctx),
      Thread (Execution.ofList (pre ++ evs) dom dur) C h' c t
        (crashPairs pre.length evs) := by
  intro pre evs
  induction evs generalizing pre with
  | nil =>
    intro _ t _
    exact Thread.done t
  | cons e evs ih =>
    intro hforms t c
    have hformE := hforms e (List.mem_append_right _ List.mem_cons_self)
    by_cases hcrash : e = .crash
    · subst hcrash
      have hbeq : (match (.crash : Ev) with | .crash => true | _ => false) = true := rfl
      have ih' := ih (pre := pre ++ [.crash]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) (TCtl.init C c) c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (.crash :: evs) =
          (pre.length, .crash) :: crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, ↓reduceIte, ite_true]
      show Thread (Execution.ofList (pre ++ .crash :: evs) dom dur) C h' c t
        (crashPairs pre.length (.crash :: evs))
      rw [hfilter]
      exact Thread.crash ih'
    · have hbeq : (match e with | .crash => true | _ => false) = false := by
        rcases hformE with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨m, rfl, -, -⟩ | ⟨shp, rfl⟩ | rfl | ⟨l, v, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l', rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hcrash
        · rfl
        · rfl
        · rfl
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he')) t c
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) = crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      show Thread (Execution.ofList (pre ++ e :: evs) dom dur) C h' c t
        (crashPairs pre.length (e :: evs))
      rw [hfilter]
      exact ih'

end Gabbro.Core.Goal.M1.ProbB
