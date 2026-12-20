module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.RunsBClass
public import Core.Trusted.Proofs.K3.PG.PrefixB
public import Core.Trusted.Proofs.K3.PG.FormsB
public import Core.Trusted.Proofs.K3.B.PortableB
public import Core.Trusted.Proofs.K3.B.PortableBSim

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Event-form infrastructure for appending executions of the session body over
  machine B (assignment K3-W5b r2, tasks 1–2; the `ProcFormsB` pattern of W1e):
  the built-event form `SessYEvForm`, the exclusions of the classified form
  `SessBEventForm`, the runtime and multi-copy atomicity of a list execution,
  the crash-only thread of every other context, and the domain and timing-cell
  state of an appended execution.
-/

/-- An event the append construction builds for the session body. -/
def SessYEvForm (e : Ev) : Prop :=
  e = .ask 0 0 ∨ (∃ v, e = .send 0 ⟨0, 0, v⟩ 0 false none ∧ v < 2 ^ 64) ∨
    (∃ d rd, e = .tick 0 d rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
    ∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64

/-- A built event has the classified session form. -/
theorem sessY_to_sessB {base : Nat} {e : Ev} (h : SessYEvForm e) : SessBEventForm base e := by
  rcases h with rfl | ⟨v, rfl, hv⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hl, hp⟩))))

/-- The classified form cases, for the exclusion lemmas below. -/
theorem sessB_not_access {base : Nat} {e : Ev} (h : SessBEventForm base e) {hh : Handle} {ea : Event}
    {a : Option Nat} {d : Nat} : e ≠ .access hh ea a d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no device write. -/
theorem sessB_not_devWrite {base : Nat} {e : Ev} (h : SessBEventForm base e) {hh : Handle} {ea : Event} :
    e ≠ .devWrite hh ea := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no grant. -/
theorem sessB_not_grant {base : Nat} {e : Ev} (h : SessBEventForm base e) {c d : Ctx} {hh : Handle}
    {a : Option Nat} {shp : Nat} : e ≠ .grant c d hh a shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no share. -/
theorem sessB_not_share {base : Nat} {e : Ev} (h : SessBEventForm base e) {c d : Ctx} {hh : Handle}
    {shp : Nat} : e ≠ .share c d hh shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no allocation. -/
theorem sessB_not_alloc {base : Nat} {e : Ev} (h : SessBEventForm base e) {c b s g o l p du : Nat}
    {k : CellKind} {ly : Nat → Option (Nat × Nat)} {shp : Nat} : e ≠ .alloc c b s g o l k p du ly shp := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no spawn. -/
theorem sessB_not_spawn {base : Nat} {e : Ev} (h : SessBEventForm base e) {c c' d : Nat} :
    e ≠ .spawn c c' d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no forced exit. -/
theorem sessB_not_preempt {base : Nat} {e : Ev} (h : SessBEventForm base e) {c c' : Nat}
    {hs : List Handle} : e ≠ .preempt c c' hs := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no domain switch. -/
theorem sessB_not_switch {base : Nat} {e : Ev} (h : SessBEventForm base e) {c d : Nat} :
    e ≠ .switchDomain c d := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no join. -/
theorem sessB_not_join {base : Nat} {e : Ev} (h : SessBEventForm base e) {c c' : Nat} :
    e ≠ .join c c' := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no lock acquisition. -/
theorem sessB_not_lockAcquire {base : Nat} {e : Ev} (h : SessBEventForm base e) {c l r : Nat} :
    e ≠ .lockAcquire c l r := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no lock wait. -/
theorem sessB_not_lockWait {base : Nat} {e : Ev} (h : SessBEventForm base e) {c l : Nat} :
    e ≠ .lockWait c l := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no end of a context. -/
theorem sessB_not_endCtx {base : Nat} {e : Ev} (h : SessBEventForm base e) {c : Nat} :
    e ≠ .endCtx c := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A classified session event is no register fault. -/
theorem sessB_not_glitch {base : Nat} {e : Ev} (h : SessBEventForm base e) {c pc r v : Nat}
    {hh : Handle} : e ≠ .glitch c pc r v hh := by
  intro heq
  subst heq
  rcases h with hcase | ⟨v, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ | hcase | ⟨pc, n, cell, w, sc, ds, hcase, -⟩ | ⟨l, v, hcase⟩ |
    ⟨cell, w, hcase⟩ | ⟨l, hcase⟩ | ⟨l, hcase⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- Every classified session event is filed under context `0`. -/
theorem sessB_ctx0 {base : Nat} {e : Ev} (h : SessBEventForm base e) : e.ctx = 0 := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- A built event is no memory fault. -/
theorem sessY_not_fault {e : Ev} {l v : Nat} (h : SessYEvForm e) :
    e ≠ .fault l v := by
  intro heq
  subst heq
  rcases h with hcase | ⟨vv, hcase, -⟩ | ⟨dd, _rd, hcase⟩ | ⟨cell, w, hcase⟩ |
    ⟨m, hcase, -, -⟩ <;>
    simp only [reduceCtorEq] at hcase

/-- A built event that is no crash acts for context `0` and is no hardware event. -/
theorem sessY_ctx0_ne {e : Ev} (h : SessYEvForm e) (hne : e ≠ .crash) :
    e.ctx = 0 ∧ e.ofHw = false := by
  rcases h with rfl | ⟨v, rfl, -⟩ | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- An execution from a list of classified session events is multi-copy atomic. -/
theorem sessB_forms_mca {base : Nat} {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {outside : Ctx → Bool}
    (hforms : ∀ e ∈ evs, SessBEventForm base e) :
    (Execution.ofList evs dom dur).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (Execution.ofList evs dom dur).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact sessB_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact sessB_not_access (hforms _ (List.mem_of_getElem? hi)) rfl
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (sessB_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim
  · intro j hh e a d v hj
    exact (sessB_not_access (hforms _ (List.mem_of_getElem? hj)) rfl).elim

/-- The runtime of an execution from a list of classified session events. -/
theorem sessB_forms_runtime {base : Nat} {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} (hforms : ∀ e ∈ evs, SessBEventForm base e) :
    Runtime (Execution.ofList evs dom dur) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (Execution.ofList evs dom dur).event k = some (.alloc c b s g o l kk p du ly shp) →
      False :=
    fun hk => sessB_not_alloc (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs dom dur).event k = some (.access hh e a d) → False :=
    fun hk => sessB_not_access (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockWait c l) → False :=
    fun hk => sessB_not_lockWait (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList evs dom dur).event k = some (.join c c') → False :=
    fun hk => sessB_not_join (hforms _ (List.mem_of_getElem? hk)) rfl
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs dom dur).event k = some (.lockAcquire c l r) → False :=
    fun hk => sessB_not_lockAcquire (hforms _ (List.mem_of_getElem? hk)) rfl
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

/-- The crash pairs of a suffix of an execution from classified session events are
    pairwise in happens-before. -/
theorem sessB_crashPairs_pairwise {base : Nat} {dom : Ctx → Nat} {dur : Option (Nat × Nat)} :
    ∀ {pre evs : List Ev},
      (∀ e ∈ pre ++ evs, SessBEventForm base e) →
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
        rcases hformE with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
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
        · rfl
      have ih' := ih (pre := pre ++ [e]) (fun e' he' => hforms e' (by
        rwa [List.append_assoc] at he'))
      rw [List.append_assoc, List.length_append, List.length_singleton] at ih'
      have hfilter : crashPairs pre.length (e :: evs) = crashPairs (pre.length + 1) evs := by
        simp only [crashPairs, idxList, List.filter_cons, hbeq, Bool.false_eq_true,
          ite_false]
      rw [hfilter]
      exact ih'

/-- The crash events of an execution from classified session events are the events
    of any other context. -/
theorem sessB_eventsOf_ne {base : Nat} {evs : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {c : Ctx} (hc : c ≠ 0)
    (hforms : ∀ e ∈ evs, SessBEventForm base e) :
    (Execution.ofList evs dom dur).EventsOf c (crashPairs 0 evs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi' : evs[i]? = some e := hi
    have hform := hforms e (List.mem_of_getElem? hi')
    rcases hdisj with ⟨hctx, -⟩ | hcrash
    · have hctx0 := sessB_ctx0 hform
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
  · exact sessB_crashPairs_pairwise (pre := ([] : List Ev)) (evs := evs) hforms

/-- A context does nothing but crash in an execution from classified session
    events: its thread is its crashes, at any code. -/
theorem sessB_thread_crashPairs {base : Nat} {C : Code} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} {h' : Hw} :
    ∀ {pre evs : List Ev}, (∀ e ∈ pre ++ evs, SessBEventForm base e) →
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
        rcases hformE with rfl | ⟨v, rfl, -⟩ | ⟨dd, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨l, v, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨l, rfl⟩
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

/-- Context `0` is in domain `0` at every index of an execution from a list with
    no domain switch and no spawn, when context `0` starts in domain `0`. -/
theorem sess_domainAt_ofList {dom : Ctx → Nat} (hdom0 : dom 0 = 0) {evs : List Ev}
    (hno : ∀ (i : Nat) (e : Ev), evs[i]? = some e → (∀ c d, e ≠ Ev.switchDomain c d) ∧
      ∀ c c' d, e ≠ Ev.spawn c c' d) (i : Nat) :
    (Execution.ofList evs dom none).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · intro s d' _ hsw
    exact ((hno s _ hsw).1 0 d' rfl).elim
  · intro s c0 d' hsp
    exact ((hno s _ hsp).2 c0 0 d' rfl).elim
  · exact hdom0

/-- Context `0` is in domain `0` at every index of an appended session execution. -/
theorem sess_domainAt_append {base : Nat} {dom : Ctx → Nat} (hdom0 : dom 0 = 0)
    {L tail : List Ev} (hL : ∀ e ∈ L, SessBEventForm base e)
    (htail : ∀ e ∈ tail, SessYEvForm e) (i : Nat) :
    (Execution.ofList (L ++ tail) dom none).DomainAt 0 i 0 := by
  apply sess_domainAt_ofList hdom0 _ i
  intro j e hj
  have hform : SessBEventForm base e :=
    (List.mem_append.mp (List.mem_of_getElem? hj)).elim (hL e)
      (fun hh => sessY_to_sessB (htail e hh))
  exact ⟨fun c d => sessB_not_switch hform, fun c c' d => sessB_not_spawn hform⟩

/-- Context `0` is in domain `0` at every index of every session execution. -/
theorem sess_domainAt_zero {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {h : Hw} (hc : h.cpuFaults = false) {z : Execution} (hz : M.execsB txt h z) :
    ∀ i d, z.DomainAt 0 i d → d = 0 := by
  have hdom0' : z.domain0 = M.initDom txt := hz.1.2.1
  have hform : ∀ i e, z.event i = some e → SessBEventForm base e :=
    sess_b_class F hc hz
  intro i d hd
  rcases hd with ⟨s, -, hs, -⟩ | ⟨-, hstart⟩
  · rcases hform s _ hs with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
      ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ |
      ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
  · rcases hstart with ⟨s, c0, hs, -⟩ | ⟨-, hdom⟩
    · rcases hform s _ hs with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
        ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨l, v, heq⟩ |
        ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l, heq⟩ <;> cases heq
    · rw [hdom0'] at hdom
      rw [← hdom]
      exact F.domainsF 0

/-- Every event of the event list of a session execution has the classified form. -/
theorem sessBform_evList {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {h : Hw} (hc : h.cpuFaults = false) {y : Execution} (hyE : M.execsB txt h y) :
    ∀ e ∈ evList y, SessBEventForm base e := by
  intro e he
  obtain ⟨i, -, hi⟩ := mem_evList hyE.1.1 he
  exact sess_b_class F hc hyE i e hi

/-- The timing-cell state in the prefix of an appended execution. -/
theorem sess_uarchAt_append_take {dom : Ctx → Nat} {L tail : List Ev} {cell : Nat} :
    (Execution.ofList (L ++ tail) dom none).uarchAt L.length cell =
      cellFold cell L := by
  rw [uarchAt_ofList_take]
  have htake : (L ++ tail).take L.length = L := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [htake]
  rfl

end Gabbro.Core.Goal.M1.Session
