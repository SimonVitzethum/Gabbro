module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for the session body (assignment K3-W5, the `GuaranteesA`
  pattern of W2b): every run keeps every guarantee because every emitted step
  is allowed (`a_class_sess`): an ask, a send at label `0`, a tick or touch, a
  receive at label `0`, a crash, a write-back, a transient run or noise. No
  access, allocation, wrap, comparison, cryptographic step, erasure, lock
  acquisition or release, end, domain switch or requirement occurs; the
  declarations read only defaults (`SessFacts` fields), so budgets and limits
  are absent, recovery is everywhere and no protocol or reach is declared. The
  ask-once guarantee reads the state before the step and is proved by
  induction on the run (`allSteps_reaches_sess`) from the classification.
-/

/-- An allowed step is no access. -/
theorem allowed_ne_access {r : Step} (hr : AllowedStepSess r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no wrap. -/
theorem allowed_ne_wrap {r : Step} (hr : AllowedStepSess r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no constant-time comparison. -/
theorem allowed_ne_ctEq {r : Step} (hr : AllowedStepSess r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no cryptographic step. -/
theorem allowed_ne_crypto {r : Step} (hr : AllowedStepSess r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no erasure. -/
theorem allowed_ne_erase {r : Step} (hr : AllowedStepSess r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no lock acquisition. -/
theorem allowed_ne_lockAcquire {r : Step} (hr : AllowedStepSess r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step ends no context. -/
theorem allowed_ne_endCtx {r : Step} (hr : AllowedStepSess r) {c : Ctx} :
    r ≠ .endCtx c := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step switches no domain. -/
theorem allowed_ne_switchDomain {r : Step} (hr : AllowedStepSess r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step requires no point. -/
theorem allowed_ne_require {r : Step} (hr : AllowedStepSess r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step uses no handle. -/
theorem allowed_capUsed_none {r : Step} (hr : AllowedStepSess r) : r.capUsed = none := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- An allowed step writes no word by wrapping. -/
theorem allowed_not_writesMem {r : Step} (hr : AllowedStepSess r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> exact h

/-- No step of an allowed run uses a handle. -/
theorem allowed_bind_capUsed_false {run : Run} (hallowed : ∀ r ∈ run, AllowedStepSess r)
    {i : Nat} {uu : Cap} (h : (run[i]?).bind Step.capUsed = some uu) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [allowed_capUsed_none hm] at h
    cases h

/-- Every step of a run satisfying a per-step predicate at every allowed step satisfies
    it in the run. -/
theorem allSteps_allowed_sess {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepSess r) {P : State → Step → Prop}
    (hP : ∀ s r, AllowedStepSess r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed step creates a cell, and a crash maps no cell into being: after any
    allowed run from a cell-free state every cell is still absent. -/
theorem cells_none_after_sess {init : State} (hinit : ∀ l, init.cells l = none)
    {run : Run} (hallowed : ∀ r ∈ run, AllowedStepSess r) :
    ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
        rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) =
              none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- The A guarantees conjunct of `GabbroGoal` for the session body: every run keeps
    every guarantee. -/
theorem k3m1_sessFam_aGuarantees {M : CodeModel} {txt : String}
    (F : SessFacts M txt) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step txt h) (M.init txt) es u → M.AGuarantees txt h es := by
  intro h _ hf hc es u hr
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_sess F hf hc (sessInv_init F) hr
  have hask : AskOnceRun (M.start txt) (emitted CEv.emit es) :=
    askOnceRun_sess F hf hc hr
  have hdisj : DisjointRun (M.start txt) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_sess (init := M.start txt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after_sess (init := M.start txt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | (show (0 : Nat) &&& 0 = 0; rfl)),
      ⟨allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      askProvenance_sess F hf hc hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, -, -, -, -⟩ |
        ⟨c, v, ev, c', e, hi, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e, hi, hj, -, -, -, -, -, -⟩)
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_bind_capUsed_false hallowed hu
      · exact allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_sess hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi)))
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl txt).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap),
          fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed_sess hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` at `p_sessA`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessA_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessA h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_sessA h) (M.init p_sessA) es u →
    M.AGuarantees p_sessA h es :=
  k3m1_sessFam_aGuarantees (sessFacts_p_sessA hE)

/-- The A guarantees conjunct of `GabbroGoal` at `p_sessB`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_sessB_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessB h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_sessB h) (M.init p_sessB) es u →
    M.AGuarantees p_sessB h es :=
  k3m1_sessFam_aGuarantees (sessFacts_p_sessB hE)

end Gabbro.Core.Goal.M1.Session
