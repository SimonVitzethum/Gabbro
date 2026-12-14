module

public import Core.Trusted.Proofs.K3.M1.Inout.ClassA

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
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no wrap. -/
theorem allowed_ne_wrap {r : Step} (hr : AllowedStepInout r) {c : Ctx} {key : Cap}
    {dest : Loc} : r ≠ .wrap c key dest := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no constant-time comparison. -/
theorem allowed_ne_ctEq {r : Step} (hr : AllowedStepInout r) {c : Ctx} {a b : Cap}
    {d : Nat} : r ≠ .ctEq c a b d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no cryptographic step. -/
theorem allowed_ne_crypto {r : Step} (hr : AllowedStepInout r) {c : Ctx} {key : Cap}
    {n : Option Loc} {p : Nat} {al : Option Msg} {d : Nat} :
    r ≠ .crypto c key n p al d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no erasure. -/
theorem allowed_ne_erase {r : Step} (hr : AllowedStepInout r) {c : Ctx} {via : Cap} :
    r ≠ .erase c via := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step is no lock acquisition. -/
theorem allowed_ne_lockAcquire {r : Step} (hr : AllowedStepInout r) {c : Ctx} {l : Nat}
    {rk : Nat} : r ≠ .lockAcquire c l rk := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step ends no context. -/
theorem allowed_ne_endCtx {r : Step} (hr : AllowedStepInout r) {c : Ctx} :
    r ≠ .endCtx c := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step switches no domain. -/
theorem allowed_ne_switchDomain {r : Step} (hr : AllowedStepInout r) {c : Ctx}
    {d : Domain} : r ≠ .switchDomain c d := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step requires no point. -/
theorem allowed_ne_require {r : Step} (hr : AllowedStepInout r) {c : Ctx} {p : Nat} :
    r ≠ .require c p := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> intro h <;> cases h

/-- An allowed step uses no handle. -/
theorem allowed_capUsed_none {r : Step} (hr : AllowedStepInout r) : r.capUsed = none := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- An allowed step writes no word by wrapping. -/
theorem allowed_not_writesMem {r : Step} (hr : AllowedStepInout r) {l : Loc} :
    ¬ r.WritesMem l := by
  rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d0, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ |
    rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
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
        rfl | ⟨l0, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;>
        first
          | exact hinit x
          | (show (init.cells x).map (fun cell => { cell with state := CellState.freed }) =
              none
             rw [hinit x]
             rfl)
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

/-- `AllSteps` on the empty run. -/
theorem allSteps_nil {s : State} {P : State → Step → Prop} : AllSteps s [] P := by
  intro k st hk
  simp only [List.getElem?_nil] at hk
  cases hk

/-- `AllSteps` on a cons run, from the head step and the tail. -/
theorem allSteps_cons {s : State} {r : Step} {rs : Run} {P : State → Step → Prop}
    (h1 : P s r) (h2 : AllSteps (r.apply s) rs P) : AllSteps s (r :: rs) P := by
  intro k st hk
  cases k with
  | zero =>
    have hkr : st = r := by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      exact hk.symm
    subst hkr
    exact h1
  | succ k =>
    have hk' : rs[k]? = some st := hk
    have htake : (r :: rs).take (k + 1) = r :: rs.take k := by
      simp only [List.take_succ_cons]
    rw [htake]
    exact h2 k st hk'

/-- `AllSteps` on an append run, from the two parts. -/
theorem allSteps_append {s : State} {l1 l2 : Run} {P : State → Step → Prop}
    (h1 : AllSteps s l1 P) (h2 : AllSteps (s.after l1) l2 P) :
    AllSteps s (l1 ++ l2) P := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append]
    exact h2
  | cons r rs ih =>
    simp only [List.cons_append]
    refine allSteps_cons ?_ (ih ?_ ?_)
    · exact h1 0 r rfl
    · intro k st hk
      exact h1 (k + 1) st hk
    · exact h2

/-- The reference state after a step of machine A is the state after its emitted steps. -/
theorem ref_after_emit {code : Code} {decl : Decl} {h : Hw} {u : CSys} {e : Option CEv}
    {v : CSys} (hstep : CStep code decl h u e v) :
    v.ref = u.ref.after (CEv.emit e) := by
  have htoList : ∀ (r : Option Step) (s : State), s.after r.toList = applyOpt s r := by
    intro r s
    cases r with
    | none => rfl
    | some r => rfl
  cases hstep with
  | act hfin hout hstarted hended hinstr hexec =>
    simp only [State.after, CEv.emit, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show List.foldl Step.apply u.ref (Option.toList _) = applyOpt u.ref _ from
      htoList _ _]
  | env hfin hout => rfl
  | spec hfin hout hstarted hended hpcEq hwin htrans => rfl
  | noise hfin htouches => rfl
  | glitch hfin hcpu hout hstarted hended => rfl

/-- A per-step predicate proved at every event of an ask-once run holds on the emitted
    run. -/
theorem allSteps_reaches_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, InoutInv base u → CStep (M.code txt) (M.decl txt) h u e v →
      InoutInv base v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, InoutInv base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    InoutInv base u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact allSteps_append hstepP ihall

/-- The question `0` is asked at most once unanswered in an ask-once run: the ask step
    stands at the head address, where nothing was asked in this start. -/
theorem askOnceRun_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (CStep (M.code txt) (M.decl txt) h) (M.init txt) es u) :
    AskOnceRun (M.start txt) (emitted CEv.emit es) := by
  have hall := (allSteps_reaches_inout F hf hc
    (P := fun s r => match r with
      | .ask c q => s.askedBy.count (c, q) ≤
          s.received.countP (fun p => p.1 == c && p.2.qid == q)
      | _ => True)
    (by
      intro u e v hu hstep
      obtain ⟨hinv, hev, -⟩ := cstep_inout_class F hf hc hu hstep
      refine ⟨hinv, ?_⟩
      rcases hev with (⟨d, cell, w, rfl, hpc⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨d, cell, w, rfl, -⟩ | ⟨vv, d, cell, w, rfl, -, -⟩ | ⟨d, cell, w, rfl, -⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ |
        ⟨cell, w, rfl⟩)
      · have hemit : CEv.emit (some (.act 0 (some (.ask 0 0)) true d cell w false)) =
            [.ask 0 0, .tick 0 d false, .touch 0 cell w] := rfl
        rw [hemit]
        refine allSteps_cons ?_ (allSteps_cons True.intro
          (allSteps_cons True.intro allSteps_nil))
        show u.ref.askedBy.count (0, 0) ≤
          u.ref.received.countP (fun p => p.1 == 0 && p.2.qid == 0)
        rw [(hu.2.2.2.2.1 hpc).1]
        exact Nat.zero_le _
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
        exact allSteps_cons True.intro allSteps_nil)
    (inoutInv_init F) hr).2
  exact hall

/-- The A guarantees conjunct of `GabbroGoal` for the ask-once family: every run keeps
    every guarantee. -/
theorem k3m1_inoutFam_aGuarantees {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) :
    ∀ h, M.rowsHold txt h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step txt h) (M.init txt) es u → M.AGuarantees txt h es := by
  intro h _ hf hc es u hr
  have hproto := F.protocolF
  have hreach := F.reachF
  have hbudget := F.budgetF
  have hmem := F.memLimitF
  have hhold := F.holdLimitF
  have hrecover := F.recoverF
  obtain ⟨-, -, hallowed⟩ := a_class_inout F hf hc (inoutInv_init F) hr
  have hask : AskOnceRun (M.start txt) (emitted CEv.emit es) :=
    askOnceRun_inout F hf hc hr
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
  refine ⟨?_, ⟨hdisj, ?_, ?_, hask, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact rfl),
      ⟨allSteps_allowed_inout hallowed (by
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
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · refine ⟨fun i j hrace => ?_, fun i f c cap e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_endCtx (hallowed _ (List.mem_of_getElem? hi))),
        fun i c d' z cz e hi _ _ =>
        absurd rfl (allowed_ne_switchDomain (hallowed _ (List.mem_of_getElem? hi))),
        fun i j c v ev a d cz e hi _ _ _ _ _ =>
        absurd rfl (allowed_ne_access (hallowed _ (List.mem_of_getElem? hi)))⟩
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
          ⟨cell, w, rfl⟩ <;> exact True.intro),
        fun i c p hi => absurd rfl (allowed_ne_require (hallowed _ (List.mem_of_getElem? hi)))⟩
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun img _ => hrecover img)
    · intro k _ img _
      exact hrecover img
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> refine ⟨?_, ?_, ?_⟩ <;>
          first
            | (intro d lim hlim; rw [hmem d] at hlim; cases hlim)
            | (intro l lim c rank hlim _; rw [hhold l] at hlim; cases hlim)
            | (intro c d hsw; cases hsw))
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
    · exact allSteps_allowed_inout hallowed (by
        intro s r hr
        rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
          ⟨cell, w, rfl⟩ <;> exact True.intro)
  · intro i j c c' l r r' _ hi
    exact absurd rfl (allowed_ne_lockAcquire (hallowed _ (List.mem_of_getElem? hi)))
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro | exact fun hrel => by cases hrel)
  · intro ch ts hch
    rw [hproto ch] at hch
    cases hch
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> first | exact True.intro |
          exact fun rr hr' => by
            change (M.decl txt).reach 0 = some rr at hr'
            rw [hreach 0] at hr'
            cases hr')
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;>
        exact ⟨fun _ cap hcap => (by cases hcap),
          fun _ _ _ _ _ _ _ _ _ _ _ hst _ => (by cases hst)⟩)
  · exact allSteps_allowed_inout hallowed (by
      intro s r hr
      rcases hr with rfl | ⟨v, rfl, -⟩ | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ |
        ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ |
        ⟨cell, w, rfl⟩ <;> exact True.intro)

/-- The A guarantees conjunct of `GabbroGoal` at `p_inout`, for a model elaborating by
    `elaborateText`. -/
theorem k3m1_inout_aGuarantees {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∀ h, M.rowsHold p_inout h → h.faults = false → h.cpuFaults = false →
    ∀ {es u}, ReachesBy (M.step p_inout h) (M.init p_inout) es u →
    M.AGuarantees p_inout h es :=
  k3m1_inoutFam_aGuarantees (inoutFacts_p_inout hE)

end Gabbro.Core.Goal.M1.Inout
