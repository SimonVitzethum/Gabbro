module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.ClassReachA
public import Core.Trusted.Proofs.K3.GuaranteesA
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The A guarantees at `p_spawnjoin` (assignment K3-W6) and the transfer of per-event step
  predicates along a run: most guarantees are discharged step-wise from the allowed steps
  (`SjAllowedStep`), while the stateful ones (leak freedom at the end of context `1`, spawn-once
  at the spawn, declared switches at the spawn, and the held-handle clause of race freedom) go
  through `sj_allSteps_transfer`, which reads a predicate at the state before each emitted step
  from the invariant state before its event.
-/

/-- An allowed step at `p_spawnjoin` is no access. -/
theorem sj_allowed_ne_access {r : Step} (hr : SjAllowedStep r) {c : Ctx} {cap : Cap} {ev : Event}
    {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no wrap. -/
theorem sj_allowed_ne_wrap {r : Step} (hr : SjAllowedStep r) {c : Ctx} {key : Cap} {dest : Loc} :
    r ≠ .wrap c key dest := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no constant-time comparison. -/
theorem sj_allowed_ne_ctEq {r : Step} (hr : SjAllowedStep r) {c : Ctx} {a b : Cap} {d : Nat} :
    r ≠ .ctEq c a b d := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no cryptographic step. -/
theorem sj_allowed_ne_crypto {r : Step} (hr : SjAllowedStep r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no erasure. -/
theorem sj_allowed_ne_erase {r : Step} (hr : SjAllowedStep r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no device write. -/
theorem sj_allowed_ne_devWrite {r : Step} (hr : SjAllowedStep r) {c : Ctx} {via : Cap}
    {ev : Event} : r ≠ .devWrite c via ev := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` is no lock acquisition. -/
theorem sj_allowed_ne_lockAcquire {r : Step} (hr : SjAllowedStep r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` switches no domain. -/
theorem sj_allowed_ne_switchDomain {r : Step} (hr : SjAllowedStep r) {c : Ctx} {d : Domain} :
    r ≠ .switchDomain c d := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` requires no point. -/
theorem sj_allowed_ne_require {r : Step} (hr : SjAllowedStep r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step at `p_spawnjoin` uses no handle. -/
theorem sj_allowed_capUsed_none {r : Step} (hr : SjAllowedStep r) : r.capUsed = none := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> rfl

/-- No step of an allowed run at `p_spawnjoin` uses a handle. -/
theorem sj_allowed_bind_capUsed_false {run : Run} (hallowed : ∀ r ∈ run, SjAllowedStep r)
    {i : Nat} {u : Cap} (h : (run[i]?).bind Step.capUsed = some u) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [sj_allowed_capUsed_none hm] at h
    cases h

/-- An allowed step at `p_spawnjoin` writes no word by wrapping. -/
theorem sj_allowed_not_writesMem {r : Step} (hr : SjAllowedStep r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
    ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
    ⟨cell, w, rfl⟩ <;> intro h <;> exact h

/-- Every step of a run satisfying a per-step predicate at every allowed step satisfies it in
    the run. -/
theorem sj_allSteps_allowed {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, SjAllowedStep r)
    {P : State → Step → Prop} (hP : ∀ s r, SjAllowedStep r → P s r) : AllSteps init run P :=
  fun k st hk => hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed step at `p_spawnjoin` creates a cell, and a crash maps no cell into being:
    after any allowed run from a cell-free state every cell is still absent. -/
theorem sj_cells_none_after {init : State} (hinit : ∀ l, init.cells l = none) {run : Run}
    (hallowed : ∀ r ∈ run, SjAllowedStep r) : ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with rfl | rfl | rfl | rfl | ⟨c₁, d₁, rd, rfl, -⟩ | ⟨c₁, cell, w, rfl, -⟩ |
        ⟨c₁, m, rfl, -, -, -⟩ | rfl | ⟨l₁, rfl⟩ | ⟨c₁, pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) = none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- `AllSteps` over an append of runs. -/
theorem sj_allSteps_append {s : State} {l1 l2 : Run} {P : State → Step → Prop} :
    AllSteps s (l1 ++ l2) P ↔ AllSteps s l1 P ∧ AllSteps (s.after l1) l2 P := by
  constructor
  · intro h
    refine ⟨fun k st hk => ?_, fun k st hk => ?_⟩
    · have hlt : k < l1.length := (List.getElem?_eq_some_iff.mp hk).1
      have h' := h k st (by rw [List.getElem?_append_left hlt]; exact hk)
      rwa [List.take_append_of_le_length hlt.le] at h'
    · have hk' : (l1 ++ l2)[l1.length + k]? = some st := by
        rw [List.getElem?_append_right (Nat.le_add_right _ _)]
        simpa only [Nat.add_sub_cancel_left] using hk
      have h' := h (l1.length + k) st hk'
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left] at h'
      rwa [show s.after (l1 ++ l2.take k) = (s.after l1).after (l2.take k) from by
        simp only [State.after, List.foldl_append]] at h'
  · intro h k st hk
    by_cases hlt : k < l1.length
    · rw [List.getElem?_append_left hlt] at hk
      have h' := h.1 k st hk
      rwa [List.take_append_of_le_length hlt.le]
    · push_neg at hlt
      obtain ⟨j, rfl⟩ : ∃ j, k = l1.length + j := ⟨k - l1.length, by omega⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hk
      have h' := h.2 j st hk
      rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
      rwa [show s.after (l1 ++ l2.take j) = (s.after l1).after (l2.take j) from by
        simp only [State.after, List.foldl_append]]

/-- The state after the steps an event emits is the successor state's reference state. -/
theorem sj_after_emit {h : Hw} {u : CSys} {e : Option CEv} {v : CSys}
    (hstep : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v) :
    u.ref.after (CEv.emit e) = v.ref := by
  cases hstep with
  | act _ _ _ _ _ _ => cases ‹Option Step› <;> rfl
  | _ => rfl

/-- Transfer of a per-event step predicate along a run at `p_spawnjoin`: if the predicate
    holds at the state before each emitted step of every single step from an invariant state,
    it holds at every step of the emitted run. -/
theorem sj_allSteps_transfer {P : State → Step → Prop} {h : Hw}
    (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hP : ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st → P (u.ref.after ((CEv.emit e).take k)) st) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, SjInv s →
      ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h) s es u →
      AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    intro k st hk
    cases hk
  | cons e hstep _ ih =>
    have hcl := cstep_sj_class hf hc hs hstep
    simp only [emitted, List.flatMap_cons]
    rw [sj_allSteps_append]
    exact ⟨fun k st hk => hP hs hstep k st hk,
      by rw [sj_after_emit hstep]; exact ih hcl.1⟩

/-- The confinement predicate at `p_spawnjoin`: the spawn step only starts an unstarted
    context and the join step only joins the ended context `1`. -/
theorem sj_confinement_hP {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        confinementAt (u.ref.after ((CEv.emit e).take k)) st := by
    intro u hu e v hstep k st hk
    obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hstep
    rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, hst1⟩ |
      ⟨d, cell, w, rfl, -, hendJ⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
      simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
        List.nil_append] at hk
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk
      · exact hst1
      · exact True.intro
      · exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk
      · exact hendJ
      · exact True.intro
      · exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro
    · have hlen := (List.getElem?_eq_some_iff.mp hk).1
      simp only [List.length_cons, List.length_nil] at hlen
      interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq] at hk <;> subst hk <;> exact True.intro

/-- The crash-scoped predicate at `p_spawnjoin`: no allowed step uses a handle or allocates. -/
theorem sj_crashScoped_hP {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {u : CSys} (hu : SjInv u) {e : Option CEv} {v : CSys},
      CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u e v →
      ∀ k st, (CEv.emit e)[k]? = some st →
        (fun s st =>
          ((Decl.ofText p_spawnjoin).outside st.ctx = false → ∀ cap, st.capUsed = some cap →
            cap.loc ∈ s.sinceStart ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.gen = cap.gen) ∧
          ∀ c base size label kind purpose d ly ex shp b n, st =
            .alloc c base size label kind purpose d ly ex shp →
            durableOfText p_spawnjoin = some (b, n) → base < b + n → b < base + size →
            base = b ∧ size = n) (u.ref.after ((CEv.emit e).take k)) st := by
      intro u hu e v hstep k st hk
      obtain ⟨-, hev, -⟩ := cstep_sj_class hf hc hu hstep
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -, -⟩ |
        ⟨d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨c, m, rfl, -, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨c, pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
        simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
          List.nil_append] at hk
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
      · have hlen := (List.getElem?_eq_some_iff.mp hk).1
        simp only [List.length_cons, List.length_nil] at hlen
        interval_cases k <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq] at hk <;> subst hk <;>
          exact And.intro (fun _ cap hcap => by cases hcap) (fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => by cases hst)
end Gabbro.Core.Goal.M1
