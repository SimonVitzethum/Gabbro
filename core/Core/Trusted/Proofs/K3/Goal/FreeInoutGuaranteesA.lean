module

public import Core.Trusted.Proofs.K3.Goal.FreeInoutClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for the ask-once family from a free start: every emitted step is
  allowed-free, and the ask-once and ask-provenance components are proved by induction
  on the run from the free-start classification at each event (the ask stands at the
  head address, where nothing was asked in this start, whatever free question the
  entry register holds).
-/

/-- An allowed free-start step is no access. -/
theorem allowedFree_ne_access {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no wrap. -/
theorem allowedFree_ne_wrap {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no constant-time comparison. -/
theorem allowedFree_ne_ctEq {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no cryptographic step. -/
theorem allowedFree_ne_crypto {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no erasure. -/
theorem allowedFree_ne_erase {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no device write. -/
theorem allowedFree_ne_devWrite {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {via : Cap}
    {ev : Event} : r ≠ .devWrite c via ev := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step is no lock acquisition. -/
theorem allowedFree_ne_lockAcquire {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step ends no context. -/
theorem allowedFree_ne_endCtx {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} :
    r ≠ .endCtx c := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step switches no domain. -/
theorem allowedFree_ne_switchDomain {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step requires no point. -/
theorem allowedFree_ne_require {r : Step} (hr : AllowedStepInoutFree r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> intro h <;> cases h

/-- An allowed free-start step uses no handle. -/
theorem allowedFree_capUsed_none {r : Step} (hr : AllowedStepInoutFree r) : r.capUsed = none := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> rfl

/-- An allowed free-start step writes no word by wrapping. -/
theorem allowedFree_not_writesMem {r : Step} (hr : AllowedStepInoutFree r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
    intro h <;> exact h

/-- No step of an allowed free-start run uses a handle. -/
theorem allowedFree_bind_capUsed_false {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepInoutFree r)
    {i : Nat} {uu : Cap} (h : (run[i]?).bind Step.capUsed = some uu) : False := by
  cases hri : run[i]? with
  | none =>
    rw [hri] at h
    cases h
  | some r =>
    rw [hri] at h
    simp only [Option.bind_some] at h
    have hm := hallowed r (List.mem_of_getElem? hri)
    rw [allowedFree_capUsed_none hm] at h
    cases h

/-- Every step of a run satisfying a per-step predicate at every allowed free-start step
    satisfies it in the run. -/
theorem allSteps_allowed_inout_free {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepInoutFree r) {P : State → Step → Prop}
    (hP : ∀ s r, AllowedStepInoutFree r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed free-start step creates a cell, and a crash maps no cell into being. -/
theorem cells_none_after_inout_free {init : State} (hinit : ∀ l, init.cells l = none)
    {run : Run} (hallowed : ∀ r ∈ run, AllowedStepInoutFree r) :
    ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro loc
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
        first
          | exact hinit loc
          | (show (init.cells loc).map (fun cell => { cell with state := CellState.freed }) =
              none
             rw [hinit loc]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- Memory safety in a free-start ask-once run: every step is safe by its form, and a
    drain step names a pending device write by the outside-step premise. -/
theorem memorySafe_inout_free {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {s0 : CSys} (hinit : InoutInvFree base s0)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) s0 es u) :
    MemorySafe s0.ref (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout_free F hf hc
    (P := fun s r => memorySafeAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class_free F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨q, d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨q, vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 q)) true d cell w false)) =
            [.ask 0 q, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w true)) =
            [.tick 0 d true, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨q, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨q, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
      · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
            [.tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro (allSteps_cons True.intro allSteps_nil)
      · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.spec 0 pc n cell w sc ds)) =
            [.spec 0 pc n cell w sc ds] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
        rw [hemit]
        refine allSteps_cons ?_ allSteps_nil
        show memorySafeAt u.ref (.drainDev l)
        cases hstep with
        | env houtStep =>
          obtain ⟨c, via, ev, hmem, -⟩ := houtStep.2
          have hpend : u.ref.devPending = [] := hu.1.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hpend] at hmem
          cases hmem)
    hinit hr).2
  exact hall

/-- The A guarantees conjunct of `GabbroGoal` for the ask-once family, from a free
    start. -/
theorem k3m1_inoutFam_aGuaranteesFree {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom txt →
      s.durRegion = durableOfText txt → AdmissibleCtl (M.code txt) ctl →
    ∀ {es u}, ReachesBy (M.step txt h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom txt h s es := by
  intro h _ hf hc s ctl hs hdom hdurr hctl es u hr
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  have hinit : InoutInvFree base ⟨s, ctl, fun _ => 0, []⟩ :=
    inoutInvFree_init F hs hdom (hdurr.trans F.durableF) hctl
  obtain ⟨-, -, hallowed⟩ := a_class_inout_free F hf hc hinit hr
  have hask : AskOnceRun s (emitted CEv.emit es) :=
    askOnceRun_inout_free F hf hc hinit hr
  have hcells0 : ∀ l, s.cells l = none := fun l => congrFun hs.1 l
  have hdisj : DisjointRun s (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_inout_free (init := s) hcells0
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after_inout_free (init := s) hcells0
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨memorySafe_inout_free F hf hc hinit hr,
      allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro | (show (0 : Nat) &&& 0 = 0; rfl)),
      ⟨allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
      askProvenance_inout_free F hf hc hinit hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowedFree_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowedFree_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi))),
        fun i f c d' cap e hi _ _ _ _ _ =>
        absurd rfl (allowedFree_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi)))⟩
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
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_bind_capUsed_false hallowed hu
      · exact allowedFree_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowedFree_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowedFree_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowedFree_ne_devWrite (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowedFree_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowedFree_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_inout_free hallowed (by
        intro s r hr
        rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowedFree_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi)))
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl txt).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap),
          fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed_inout_free hallowed (by
      intro s r hr
      rcases hr with ⟨q, rfl⟩ | ⟨q, v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ <;> exact True.intro)

/-- The free-start A guarantees conjunct at `p_inout`. -/
theorem k3m1_inout_aGuaranteesFree {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p_inout →
      s.durRegion = durableOfText p_inout → AdmissibleCtl (M.code p_inout) ctl →
    ∀ {es u}, ReachesBy (M.step p_inout h) ⟨s, ctl, fun _ => 0, []⟩ es u →
    M.AGuaranteesFrom p_inout h s es :=
  k3m1_inoutFam_aGuaranteesFree (inoutFacts_p_inout hE)

end Gabbro.Core.Goal.M1.Inout
