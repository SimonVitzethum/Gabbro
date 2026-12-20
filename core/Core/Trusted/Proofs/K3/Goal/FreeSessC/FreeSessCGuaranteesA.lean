module

public import Core.Trusted.Proofs.K3.Goal.FreeSessC.FreeSessCClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for `p_sessC` from a free start: the canonical assembly of
  `GenGuaranteesA` over the free-start classification, with the allowed-step
  helpers reproved over `AllowedStepSessCFree` (the head send carries the free
  question and payload registers).
-/

/-- An allowed free-start step of `p_sessC` is no access. -/
theorem allowed_ne_access_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` is no wrap. -/
theorem allowed_ne_wrap_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` is no constant-time comparison. -/
theorem allowed_ne_ctEq_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` is no cryptographic step. -/
theorem allowed_ne_crypto_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` is no erasure. -/
theorem allowed_ne_erase_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` is no device write. -/
theorem allowed_ne_devWrite_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx}
    {via : Cap} {ev : Event} : r ≠ .devWrite c via ev := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` is no lock acquisition. -/
theorem allowed_ne_lockAcquire_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` ends no context. -/
theorem allowed_ne_endCtx_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} :
    r ≠ .endCtx c := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` switches no domain. -/
theorem allowed_ne_switchDomain_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` requires no point. -/
theorem allowed_ne_require_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> cases h

/-- An allowed free-start step of `p_sessC` uses no handle. -/
theorem allowed_capUsed_none_sessCFree {r : Step} (hr : AllowedStepSessCFree r) :
    r.capUsed = none := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- An allowed free-start step of `p_sessC` writes no word by wrapping. -/
theorem allowed_not_writesMem_sessCFree {r : Step} (hr : AllowedStepSessCFree r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
    intro h <;> exact h

/-- No step of an allowed free-start `p_sessC` run uses a handle. -/
theorem allowed_bind_capUsed_false_sessCFree {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepSessCFree r)
    {i : Nat} {uu : Cap} (h : (run[i]?).bind Step.capUsed = some uu) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [allowed_capUsed_none_sessCFree hm] at h
    cases h

/-- Every step of a run satisfying a per-step predicate at every allowed free-start
    step of `p_sessC` satisfies it in the run. -/
theorem allSteps_allowed_sessCFree {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepSessCFree r) {P : State → Step → Prop}
    (hP : ∀ s r, AllowedStepSessCFree r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed free-start step of `p_sessC` creates a cell, and a crash maps no cell
    into being. -/
theorem cells_none_after_sessCFree {init : State} (hinit : ∀ l, init.cells l = none)
    {run : Run} (hallowed : ∀ r ∈ run, AllowedStepSessCFree r) :
    ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) =
              none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- The A guarantees conjunct of `GabbroGoal` for the generalised session
    body: every run keeps every guarantee. -/
theorem k3m1_sessGenFree_aGuarantees {M : CodeModel} {txt : String}
    (F : SessGenFacts true M txt) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom txt →
      s.durRegion = durableOfText txt → AdmissibleCtl (M.code txt) ctl →
    ∀ {es u}, ReachesBy (M.step txt h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom txt h s es := by
  intro h _ hf hc s ctl hs hdom hdurr hctl es u hr
  have hinit : SessGenInvFree ⟨s, ctl, fun _ => 0, []⟩ :=
    sessGenInvFree_init F hs hdom (hdurr.trans F.durableF) hctl
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_sessGenFree F hf hc hinit hr
  have hask : AskOnceRun s (emitted CEv.emit es) :=
    askOnceRun_sessGenFree F hf hc hinit hr
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_sessCFree (init := s) (fun l => congrFun hs.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after_sessCFree (init := s) (fun l => congrFun hs.1 l)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | (show (0 : Nat) &&& 0 = 0; rfl)),
      ⟨allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap_sessCFree (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap_sessCFree (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap_sessCFree (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      askProvenance_sessGenFree F hf hc hinit hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx_sessCFree (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain_sessCFree (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_access_sessCFree (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_switchDomain_sessCFree (hallowed _ (List.mem_of_getElem? hi)))⟩
      rcases hrace with (⟨c₁, v₁, e₁, a₁, d₁, c₂, v₂, e₂, a₂, d₂, hi, -, -, -, -, -⟩ |
        ⟨u', e', hu, -, -, -, -, -⟩ | ⟨c, key, dest, e', hi, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, c', e', hi, -, -, -, -, -⟩ |
        ⟨ri, l, c₂, v₂, e₂, a₂, d₂, -, -, hj, -, -, -, -⟩ |
        ⟨ri, rj, l, hi, -, hw, -, -, -, -⟩ | ⟨c, a, b, d, e', hi, -, -, -, -⟩ |
        ⟨c, key, n, p, al, d, e', hi, -, -, -, -⟩ |
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩ |
        ⟨c, v, ev, a, d, l, cw, vw, ew, hi, hj, -, -, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c, v, ev, a, d, hi, hj, -, -, -, -, -, -⟩ |
        ⟨c, v, ev, c', e', hi, hj, -, -, -, -⟩ |
        ⟨l, cw, vw, ew, c', e', hi, hj, -, -, -, -, -, -⟩)
      · exact allowed_ne_access_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_bind_capUsed_false_sessCFree hallowed hu
      · exact allowed_ne_wrap_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access_sessCFree (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_not_writesMem_sessCFree (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase_sessCFree (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_access_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access_sessCFree (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_ne_devWrite_sessCFree (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase_sessCFree (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require_sessCFree (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_sessCFree hallowed (by
        intro s r hr
        rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowed_ne_lockAcquire_sessCFree (hallowed _ (List.mem_of_getElem? hi)))
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl txt).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap),
          fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed_sessCFree hallowed (by
      intro s r hr
      rcases hr with ⟨q, v, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- The free-start A guarantees conjunct at `p_sessC`. -/
theorem k3m1_sessC_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_sessC h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_sessC →
      s.durRegion = durableOfText p_sessC → AdmissibleCtl (M.code p_sessC) ctl →
    ∀ {es u}, ReachesBy (M.step p_sessC h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_sessC h s es :=
  k3m1_sessGenFree_aGuarantees (sessGenFacts_p_sessC hE)

end Gabbro.Core.Goal.M1.Session2
