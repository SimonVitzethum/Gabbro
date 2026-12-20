module

public import Core.Trusted.Proofs.K3.M1.F1.FamB4.PortableSimB
public import Core.Trusted.Proofs.K3.PG.PrefixB
public import Core.Trusted.Proofs.K3.PG.FormsB
public import Core.Trusted.Proofs.K3.B.PortableB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB5

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB4

/-!
  Event-form infrastructure for progress over machine B at a family program (assignment
  K3-W1e): the classified form `f1BEventForm` (which, unlike `p0`'s, keeps a fault
  disjunct for `p_fault`), its exclusions, the runtime and multi-copy atomicity of a
  list execution, the crash-only thread of every other context, the domain of an
  appended execution, and the successor steps of the control invariant `f1BInv`.
  The `p0` originals are in `Proofs/K3/PG/FormsB.lean`.
  -/

/-- A built event of the append construction has the classified family form. -/
theorem f1Y_to_f1B {lbl ch : Nat} {qlab : Nat → Nat} {head : Nat} {e : Ev}
    (h : f1YEvForm lbl ch qlab e) : f1BEventForm head lbl ch qlab e := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨dd, _rd, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- A classified family event is no access. -/
theorem f1B_not_access {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {hh : Handle} {ea : Event}
    {a : Option Nat} {d : Nat} : e ≠ .access hh ea a d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no grant. -/
theorem f1B_not_grant {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c d : Ctx} {hh : Handle}
    {a : Option Nat} {shp : Nat} : e ≠ .grant c d hh a shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no share. -/
theorem f1B_not_share {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c d : Ctx} {hh : Handle}
    {shp : Nat} : e ≠ .share c d hh shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no allocation. -/
theorem f1B_not_alloc {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} {shp : Nat} : e ≠ .alloc c b s g o l k p du ly shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no spawn. -/
theorem f1B_not_spawn {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c c' d : Nat} : e ≠ .spawn c c' d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no forced exit. -/
theorem f1B_not_preempt {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c c' : Nat} {hs : List Handle} :
    e ≠ .preempt c c' hs shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no domain switch. -/
theorem f1B_not_switch {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c d : Nat} : e ≠ .switchDomain c d shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no join. -/
theorem f1B_not_join {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c c' : Nat} : e ≠ .join c c' := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no lock acquisition. -/
theorem f1B_not_lockAcquire {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c l r : Nat} : e ≠ .lockAcquire c l r := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no lock wait. -/
theorem f1B_not_lockWait {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c l : Nat} : e ≠ .lockWait c l := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no end of a context. -/
theorem f1B_not_endCtx {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c : Nat} : e ≠ .endCtx c shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no register fault. -/
theorem f1B_not_glitch {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {c pc r v : Nat} {hh : Handle} :
    e ≠ .glitch c pc r v hh := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified family event is no device write. -/
theorem f1B_not_devWrite {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) {hh : Handle} {ea : Event} :
    e ≠ .devWrite hh ea := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase |
    ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- Every classified family event is filed under context `0`. -/
theorem f1B_ctx0 {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) : e.ctx = 0 := by
  rcases h with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- A built event is no memory fault. -/
theorem f1Y_not_fault {lbl ch : Nat} {qlab : Nat → Nat} {e : Ev} {l v : Nat}
    (h : f1YEvForm lbl ch qlab e) : e ≠ .fault l v := by
  intro heq
  subst heq
  rcases h with hcase | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ | ⟨m, hcase, -, -⟩ | hcase <;>
    simp only [f1SendEv, reduceCtorEq] at hcase

/-- An execution from a list of classified family events is multi-copy atomic. -/
theorem f1B_forms_mca {head lbl ch : Nat} {qlab : Nat → Nat} {evs : List Ev}
    {dom : Ctx → Nat} {dur : Option (Nat × Nat)} {outside : Ctx → Bool}
    (hforms : ∀ e ∈ evs, f1BEventForm head lbl ch qlab e) :
    (Execution.ofList evs dom dur).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (Execution.ofList evs dom dur).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact f1B_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact f1B_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (f1B_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim
  · intro j hh e a d v hj
    exact (f1B_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim

/-- The runtime of an execution from a list of classified family events. -/
theorem f1B_forms_runtime {head lbl ch : Nat} {qlab : Nat → Nat} {evs : List Ev}
    {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    (hforms : ∀ e ∈ evs, f1BEventForm head lbl ch qlab e) :
    Runtime (Execution.ofList evs dom dur) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (Execution.ofList evs dom dur).event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => f1B_not_alloc (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs dom dur).event k = some (.access hh e a d) → False :=
    fun hk => f1B_not_access (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockWait c l) → False :=
    fun hk => f1B_not_lockWait (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList evs dom dur).event k = some (.join c c') → False :=
    fun hk => f1B_not_join (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockAcquire c l r) → False :=
    fun hk => f1B_not_lockAcquire (hforms _ (List.mem_of_getElem? hk)) rfl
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

/-- The crash pairs of a suffix of an execution from classified family events are pairwise
    in happens-before. -/
theorem f1B_crashPairs_pairwise {dom : Ctx → Nat} {dur : Option (Nat × Nat)} :
    ∀ {pre evs : List Ev} {head lbl ch : Nat} {qlab : Nat → Nat},
      (∀ e ∈ pre ++ evs, f1BEventForm head lbl ch qlab e) →
      (crashPairs pre.length evs).Pairwise
        (fun p q => Hb (Execution.ofList (pre ++ evs) dom dur) p.1 q.1) := by
  intro pre evs head lbl ch qlab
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
        have hcrashP : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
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
        rcases hformE with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hcrash
        · rfl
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

/-- The crash events of an execution from classified family events are the events of any
    other context. -/
theorem f1B_eventsOf_ne {head lbl ch : Nat} {qlab : Nat → Nat} {evs : List Ev}
    {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0) (hforms : ∀ e ∈ evs, f1BEventForm head lbl ch qlab e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · have hctx0 := f1B_ctx0 hform
      exact (hc (hctx0.symm.trans hctx).symm).elim
    · subst hcrash
      exact List.mem_filter.mpr ⟨mem_idxList.mpr ⟨i, by omega, hi'⟩, rfl⟩
  · intro p hp
    obtain ⟨hpIdx, hpBeq⟩ := List.mem_filter.mp hp
    obtain ⟨k, hik, hk⟩ := mem_idxList.mp hpIdx
    have hcrash : p.2 = .crash := match_crash_eq_true_pg.mp hpBeq
    refine ⟨?_, Or.inr hcrash⟩
    show (Execution.ofList evs dom dur).event p.1 = some p.2
    rw [hik]
    simp only [Nat.zero_add, ofList_event]
    exact hk
  · exact f1B_crashPairs_pairwise (pre := ([] : List Ev)) (evs := evs) hforms

/-- A context does nothing but crash in an execution from classified family events: its
    thread is its crashes, at any code. -/
theorem f1B_thread_crashPairs {C : Code} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {h' : Hw} {head lbl ch : Nat} {qlab : Nat → Nat} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, f1BEventForm head lbl ch qlab e) →
      ∀ (t : TCtl) (c : Ctx),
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
        rcases hformE with rfl | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
        · rfl
        · rfl
        · rfl
        · rfl
        · exact absurd rfl hcrash
        · rfl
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

/-- Context `0` is in domain `0` at every index of an appended execution: the prefix is
    classified and the tail built, so no domain switch or spawn stands in it. -/
theorem f1_domainAt_append {dom : Ctx → Nat} (hdom0 : dom 0 = 0)
    {head lbl ch : Nat} {qlab : Nat → Nat} {L tail : List Ev}
    (hL : ∀ e ∈ L, f1BEventForm head lbl ch qlab e)
    (htail : ∀ e ∈ tail, f1YEvForm lbl ch qlab e) (i : Nat) :
    (Execution.ofList (L ++ tail) dom none).DomainAt 0 i 0 := by
  apply f1_domainAt_ofList hdom0 _ i
  intro j e hj
  have hform : f1BEventForm head lbl ch qlab e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e) (fun hh => f1Y_to_f1B (htail e hh))
  exact ⟨fun c d shp => f1B_not_switch hform, fun c c' d => f1B_not_spawn hform⟩

/-- Ticking an owed instruction of an invariant control keeps the invariant, with the
    ticked flag set. -/
theorem f1BInv_tick {head lbl ch : Nat} {t : TCtl} {p : Pending}
    (ht : f1BInv head lbl ch t) (hown : t.owed = some p) (htk : p.ticked = false) :
    f1BInv head lbl ch { t with owed := some { p with ticked := true } } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  refine ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, ?_⟩
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩ |
    ⟨qd, h0, hins, -, hpc⟩ | ⟨qd, h0, -, htk0, -⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hins, rfl, hpc⟩))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hins, rfl, hpc⟩)))
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk

/-- Touching a ticked owed instruction of an invariant control keeps the invariant, with
    nothing owed. -/
theorem f1BInv_touch {head lbl ch : Nat} {t : TCtl} {p : Pending}
    (ht : f1BInv head lbl ch t) (hown : t.owed = some p) (htk : p.ticked = true) :
    f1BInv head lbl ch { t with owed := none } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, howed⟩ := ht
  refine ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, ?_⟩
  rcases howed with ⟨h0, -⟩ | ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩ |
    ⟨qd, h0, -, htk0, -⟩ | ⟨qd, h0, -, -, hpc⟩
  · rw [h0] at hown
    cases hown
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · exact Or.inl ⟨rfl, Or.inr hpc⟩
  · have hpp : qd = p := Option.some.inj (h0.symm.trans hown)
    subst hpp
    rw [htk0] at htk
    cases htk
  · exact Or.inl ⟨rfl, Or.inl hpc⟩

/-- Emitting the send from an invariant control at the head leaves it invariant, with the
    send owed unticked just after the head. -/
theorem f1BInv_emit_send {C : Code} {head lbl ch : Nat} {t : TCtl} {dm w : Nat}
    (ht : f1BInv head lbl ch t) (hpc : t.pc = head) :
    f1BInv head lbl ch { (t.atJoin C.joinAt).next with
      owed := some ⟨.send 0 0 lbl ch false none,
        t.view (.send 0 0 lbl ch false none),
        t.touchOf (t.atJoin C.joinAt).next (.send 0 0 lbl ch false none),
        dm, w, false⟩ } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, -⟩ := ht
  have hctl' : (t.atJoin C.joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hpc1 : (t.atJoin C.joinAt).pc + 1 = head + 1 := by
    show t.pc + 1 = head + 1
    rw [hpc]
  exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
    Or.inr (Or.inl ⟨_, rfl, rfl, rfl, hpc1⟩)⟩

/-- The silent jump from an invariant control just after the head leaves it invariant,
    with the jump owed unticked at the head. -/
theorem f1BInv_silent_jump {C : Code} {head lbl ch : Nat} {t : TCtl} {dm w : Nat}
    (ht : f1BInv head lbl ch t) (hpc : t.pc = head + 1) :
    f1BInv head lbl ch { { t.atJoin C.joinAt with pc := head } with
      owed := some ⟨.jump head, t.view (.jump head),
        t.touchOf { t.atJoin C.joinAt with pc := head } (.jump head), dm, w, false⟩ } := by
  obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl, -⟩ := ht
  have hctl' : (t.atJoin C.joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  exact ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl',
    Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, rfl, rfl, rfl⟩)))⟩

end Gabbro.Core.Goal.M1.FamB5
