module

public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The A guarantees for the ask-once family (assignment K3-W2): every run keeps every
  guarantee because every emitted step is allowed (`a_class_inout`): an ask, a send at
  label `0`, a tick or touch, a receive at label `0`, a crash, a write-back, a transient
  run or noise. No access, allocation, wrap, comparison, cryptographic step, erasure,
  lock acquisition or release, end, domain switch or requirement occurs; the
  declarations read only defaults (`InoutFacts` fields), so budgets and limits are
  absent, recovery is everywhere and no protocol or reach is declared. The ask-once
  guarantee is the one component that reads the state before the step, and is proved by
  induction on the run (`allSteps_reaches_inout`) from the classification at each event.
-/

/-- An allowed step is no access. -/
theorem allowed_ne_access {r : Step} (hr : AllowedStepInout r) {c : Ctx} {cap : Cap}
    {ev : Event} {a : Option Msg} {d : Nat} : r ≠ .access c cap ev a d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no wrap. -/
theorem allowed_ne_wrap {r : Step} (hr : AllowedStepInout r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no constant-time comparison. -/
theorem allowed_ne_ctEq {r : Step} (hr : AllowedStepInout r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no cryptographic step. -/
theorem allowed_ne_crypto {r : Step} (hr : AllowedStepInout r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no erasure. -/
theorem allowed_ne_erase {r : Step} (hr : AllowedStepInout r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no lock acquisition. -/
theorem allowed_ne_lockAcquire {r : Step} (hr : AllowedStepInout r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step ends no context. -/
theorem allowed_ne_endCtx {r : Step} (hr : AllowedStepInout r) {c : Ctx} :
    r ≠ .endCtx c := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step switches no domain. -/
theorem allowed_ne_switchDomain {r : Step} (hr : AllowedStepInout r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step requires no point. -/
theorem allowed_ne_require {r : Step} (hr : AllowedStepInout r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> intro h <;> cases h

/-- An allowed step uses no handle. -/
theorem allowed_capUsed_none {r : Step} (hr : AllowedStepInout r) : r.capUsed = none := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> rfl

/-- An allowed step writes no word by wrapping. -/
theorem allowed_not_writesMem {r : Step} (hr : AllowedStepInout r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;>
    intro h <;> exact h

/-- No step of an allowed run uses a handle. -/
theorem allowed_bind_capUsed_false {run : Run} (hallowed : ∀ r ∈ run, AllowedStepInout r)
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
theorem allSteps_allowed_inout {init : State} {run : Run}
    (hallowed : ∀ r ∈ run, AllowedStepInout r) {P : State → Step → Prop}
    (hP : ∀ s r, AllowedStepInout r → P s r) : AllSteps init run P := by
  intro k st hk
  exact hP _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed step creates a cell, and a crash maps no cell into being: after any
    allowed run from a cell-free state every cell is still absent. -/
theorem cells_none_after_inout {init : State} (hinit : ∀ l, init.cells l = none)
    {run : Run} (hallowed : ∀ r ∈ run, AllowedStepInout r) :
    ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := by
      intro x
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
        rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) =
              none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- Memory safety in a canonical ask-once run: every step is safe by its form, and a
    drain step names a pending device write by the outside-step premise. -/
theorem memorySafe_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (hstable : h.stableHw = true)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) (M.init txt) es u) :
    MemorySafe (M.start txt) (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout F hf hc
    (P := fun s r => memorySafeAt s r)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class F hf hc hstable hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩ | ⟨l, rfl⟩ | ⟨d, rfl⟩ | ⟨c, d, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) true d cell w false)) =
            [.ask 0 0, .tick 0 d false, .touch 0 cell w] := rfl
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
      · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, vv⟩ 0 false none)) true
            d cell w false)) =
            [.send 0 ⟨0, 0, vv⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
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
        | env houtStep => exact houtStep.2
      · have hemit : CEv.emit (some (.env (.resetDev d))) = [.resetDev d] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil
      · have hemit : CEv.emit (some (.clockJump c d)) = [.clockJump c d] := rfl
        rw [hemit]
        exact allSteps_cons True.intro allSteps_nil)
    (inoutInv_init F) hr).2
  exact hall

/-- The A guarantees conjunct of `GabbroGoal` for the ask-once family: every run keeps
    every guarantee. -/
theorem k3m1_inoutFam_aGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step txt h) (M.init txt) es u → M.AGuarantees txt h es := by
  intro h hrows hf hc es u hr
  have hstable : h.stableHw = true := hrows.1 29 (by
    show 29 ∈ rowsOfText txt
    simp only [rowsOfText]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hf hc hstable (inoutInv_init F) hr
  have hask : AskOnceRun (M.start txt) (emitted CEv.emit es) :=
    askOnceRun_inout F hf hc hstable hr
  have hdisj : DisjointRun (M.start txt) (emitted CEv.emit es) := by
    refine ⟨fun n _ b cell hcell => ?_, fun n _ b b' cell cell' hb _ => ?_⟩
    · have hnone := cells_none_after_inout (init := M.start txt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hcell
      cases hcell
    · have hnone := cells_none_after_inout (init := M.start txt) (fun l => rfl)
        (run := (emitted CEv.emit es).take n)
        (fun r hr' => hallowed r (List.mem_of_mem_take hr')) b
      rw [hnone] at hb
      cases hb
  have hmemSafe : AllSteps (M.start txt) (emitted CEv.emit es) memorySafeAt := by
    have hP : ∀ {u : CSys} {e : Option CEv} {v : CSys}, InoutInv base u →
        CStep (M.code txt) (M.decl txt) h u e v →
        InoutInv base v ∧ AllSteps u.ref (CEv.emit e) memorySafeAt := by
      intro u e v hu hstep
      obtain ⟨hinv, hev, hemit⟩ := cstep_inout_class F hf hc hstable hu hstep
      refine ⟨hinv, ?_⟩
      intro k st hk
      have hmem : st ∈ CEv.emit e := List.mem_of_getElem? hk
      have hst := hemit st hmem
      rcases hst with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · exact True.intro
      · rcases hev with ⟨dd, cell, w, rfl, -⟩ | ⟨dd, cell, w, rfl, -⟩ |
          ⟨dd, cell, w, rfl, -⟩ | ⟨vv, dd, cell, w, rfl, -, -⟩ |
          ⟨dd, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l0, rfl⟩ |
          ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ | ⟨l0, rfl⟩ | ⟨d0, rfl⟩ | ⟨c0, d0, rfl⟩
        · simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.mem_append, List.mem_cons, List.mem_singleton, or_false, List.not_mem_nil,
            reduceCtorEq] at hmem
        · simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.mem_append, List.mem_cons, List.mem_singleton, or_false, List.not_mem_nil,
            reduceCtorEq] at hmem
        · simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.mem_append, List.mem_cons, List.mem_singleton, or_false, List.not_mem_nil,
            reduceCtorEq] at hmem
        · simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.mem_append, List.mem_cons, List.mem_singleton, or_false, List.not_mem_nil,
            reduceCtorEq] at hmem
        · simp only [CEv.emit, Option.toList_some, Option.toList_none,
            List.mem_append, List.mem_cons, List.mem_singleton, or_false, List.not_mem_nil,
            reduceCtorEq] at hmem
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
        · cases hstep with
          | env hout =>
            simp only [OutsideStep] at hout
            obtain ⟨c, ev, hm, -⟩ := hout.2
            have hpend : u.ref.devPending = [] := hu.1.2.2.2.2.2.2.2.2.2.2.2.2
            rw [hpend] at hm
            cases hm
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
        · simp only [CEv.emit, List.mem_singleton, reduceCtorEq] at hmem
      · exact True.intro
      · exact True.intro
    exact ((allSteps_reaches_inout F hf hc hP) (inoutInv_init F) hr).2
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨memorySafe_inout F hf hc hstable hr,
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> first | exact True.intro | (show (0 : Nat) &&& 0 = 0; rfl)),
      ⟨allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
       fun i j c₀ key₀ dest c₁ via₀ ev authBy₀ dur₀ hi _ _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ a b dur₁ hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi))),
       fun i j c₀ key₀ dest c₂ via hi _ _ _ =>
        absurd rfl (allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)))⟩,
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
      askProvenance_inout F hf hc hstable hr,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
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
        ⟨ri, l, c', e', -, -, hj, -, -, -, -⟩)
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_bind_capUsed_false hallowed hu
      · exact allowed_ne_wrap (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_access (hallowed _ (List.mem_of_getElem? hj)) rfl
      · exact allowed_not_writesMem (hallowed _ (List.mem_of_getElem? hi)) hw
      · exact allowed_ne_ctEq (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_crypto (hallowed _ (List.mem_of_getElem? hi)) rfl
      · exact allowed_ne_erase (hallowed _ (List.mem_of_getElem? hj)) rfl
    · intro d b hb
      rw [hbudget d] at hb
      cases hb
    · refine ⟨allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi)))
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl txt).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap),
          fun _ _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ | ⟨l', rfl⟩ | ⟨d', rfl⟩ | ⟨c', d', rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_inout h) (M.init p_inout) es u →
    M.AGuarantees p_inout h es :=
  k3m1_inoutFam_aGuarantees (inoutFacts_p_inout hE)

end Gabbro.Core.Goal.M1.Inout
