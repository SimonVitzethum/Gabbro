module

public import Core.Trusted.Proofs.AB.Several.Serial
public import Core.Trusted.Proofs.AB.Run.Coupled
public import Core.Trusted.Proofs.RunGuarantees
public import Core.Trusted.Proofs.Goal.WaitsGroupNil

/-
  An execution of B of a program with several contexts, race free on A, has a run of A in which every context does the
  same (`serialised`), and is itself race free (`raceFree_of_A`). What the theorem asks of the execution holds of every
  run of A of such a program, read as events (`serialised_erfuellbar`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {device : Ctx → Bool}
  {clr : Ctx → Nat} {ua : Nat → Nat}

/-- The event happens to a context and is not its own doing: an answer, a fault of a register, a reset, a crash. -/
def Ev.Befalls : Ev → Prop
  | .recv .. | .glitch .. | .glitchPc .. | .undSet .. | .resetDev _ | .crash | .crashWarm => True
  | _ => False

/-- The contexts of the program are alone but for what others do to the timing cells. -/
def Execution.Alone (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ i e, x.event i = some e →
    (∃ cell w, e = .noise cell w) ∨ (outside e.ctx = false ∧ e.ofHw = false ∧ ¬ e.Befalls)

/-- What the contexts of such a program do is plain. -/
theorem ThreadSteps.plain {c : Ctx} {s : ThreadStage} {evs : List (Nat × Ev)}
    (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (h : ThreadSteps x code hw c s evs) :
    (∀ p ∈ evs, ¬ p.2.Befalls) → ∀ p ∈ evs, p.2.Shared := by
  induction h with
  | done => exact fun _ _ h => by cases h
  | ran _ _ _ _ _ _ ih => exact ih
  | go s s' i e evs h1 _ ih =>
    intro h2 p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · have h3 := h2 _ List.mem_cons_self
      cases h1 with
      | answer | crash | crashWarm | resetDev | glitch | glitchPc | undSet => exact (h3 trivial).elim
      | tick | touch | spec | stop | overTick | overTouch => trivial
      | emit t t' ins _ dm _ h4 h5 =>
        have hi := hc _ _ h4
        cases h5 with
        | load => exact ⟨hi, nofun, rfl⟩
        | store _ _ _ _ _ _ _ _ h6 =>
          obtain ⟨rfl, rfl⟩ := hi
          cases h6
          exact ⟨rfl, nofun, rfl⟩
        | spawn | spawnFail | join | lock | lockWait | unlock => trivial
        | _ => exact hi.elim
    · exact ih (fun q hq => h2 q (List.mem_cons_of_mem _ hq)) p hp

/-- The assumptions of the serialisation, from an execution of B of the code. -/
theorem ExecutionOfFrom.several
    (h : ExecutionOfFrom code hw decl.outside device clr dom (TCtl.init code) (fun _ => 0) ua x)
    (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (ha : x.Alone decl.outside)
    (hr : NoRaceOnA code decl hw dom) : Several code decl hw dom x := by
  obtain ⟨-, -, hwf, -, hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, hh⟩ := h
  refine ⟨hwf, hrt, hh, hd, fun i e he => ?_, fun i e he => (ha i e he).imp_right fun h => ⟨h.1, h.2.1⟩,
    fun i e he h1 h2 h3 => ?_, hc, hr⟩
  · rcases ha i e he with ⟨cell, w, rfl⟩ | ⟨h1, h2, h3⟩
    · trivial
    · obtain ⟨evs, h4, h5, -⟩ := ht e.ctx
      refine (h5 h1).1.steps.plain hc (fun p hp hb => ?_) (i, e) (h4.1 i e he (.inl ⟨rfl, h2⟩))
      rcases ha _ _ (h4.2.1 p hp).1 with ⟨cell, w, h6⟩ | h6
      · rw [h6] at hb; exact hb
      · exact h6.2.2 hb
  · obtain ⟨evs, h4, h5, -⟩ := ht e.ctx
    have h6 : e ≠ .crash ∧ e ≠ .crashWarm := by constructor <;> rintro rfl <;> cases h1
    obtain ⟨s, c₀, d, h7, h8, -⟩ := (h5 h3).2.1 h2 (i, e) (h4.1 i e he (.inl ⟨rfl, h1⟩)) h6
    exact ⟨s, c₀, d, hwf.hbForward _ _ h8, h7⟩

/-- A run of A goes beside the execution to its end. -/
theorem ExecutionOfFrom.whole
    (h : ExecutionOfFrom code hw decl.outside device clr dom (TCtl.init code) (fun _ => 0) ua x)
    (S : Several code decl hw dom x) : ∃ u run ix L, Standing code decl hw dom x x.size u run ix L := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ht, -⟩ := h
  refine S.beside ⟨.start, .nil x, .start x dom, fun _ _ => rfl, fun c hc => ?_⟩ _ (Nat.le_refl _)
  obtain ⟨evs, h1, h2, -⟩ := ht c
  exact ⟨_, evs, h1.left S.wf, (h2 hc).1.steps, rfl, ctlRel_init _ code c 0, nofun⟩

/-- Every execution of B of a program with several contexts, race free on A, has a run of A in which each context does
    the same. -/
theorem serialised (h : ExecutionOfFrom code hw decl.outside device clr dom (TCtl.init code) (fun _ => 0) ua x)
    (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (ha : x.Alone decl.outside)
    (hr : NoRaceOnA code decl hw dom) :
    ∃ es u, ReachesBy (CStep code decl hw) (codeInit code dom none) es u ∧ SameThreadsInside decl.outside x
      (Execution.ofList (readRun (State.empty dom none) [] (emitted CEv.emit es)) dom none) := by
  have S := h.several hd hc ha hr
  obtain ⟨u, run, ix, L, H⟩ := h.whole S
  obtain ⟨es, h1, -, rfl⟩ := H.reached.by_
  refine ⟨es, u, h1, .of (fun i e he => S.wf.lt_size he) fun c hc => ?_⟩
  rw [← H.reached.reads]
  exact H.same c hc

/-- Race freedom on A is race freedom on B. -/
theorem raceFree_of_A (h : ExecutionOfFrom code hw decl.outside device clr dom (TCtl.init code) (fun _ => 0) ua x)
    (hd : x.durRegion = none) (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) (ha : x.Alone decl.outside)
    (hr : NoRaceOnA code decl hw dom) : RaceFree x := by
  have S := h.several hd hc ha hr
  obtain ⟨u, run, ix, L, H⟩ := h.whole S
  obtain ⟨es, h1, h2, rfl⟩ := H.reached.by_
  have hO := H.track.orders S.wf S.handoff S.plain (S.free es u h1 h2)
  refine ⟨fun i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne hl hk _ => ?_, ?_, ?_, ?_, ?_⟩
  · rcases Nat.lt_trichotomy i j with h3 | rfl | h3
    · exact .inl (hO i j _ _ _ _ _ _ _ _ h3 (S.wf.lt_size hj) hi hj hl hk)
    · cases hi.symm.trans hj
      exact absurd rfl hne
    · exact .inr (hO j i _ _ _ _ _ _ _ _ h3 (S.wf.lt_size hi) hj hi hl.symm hk.symm)
  · exact fun _ _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim
  · exact fun _ _ _ _ _ _ _ _ _ _ h => (S.plain _ _ h).elim

/-- The steps of an instruction of such a program are of its context and befall no one. -/
theorem _root_.Gabbro.Core.Ref.Exec.own {s : State} {c d : Nat} {l l' : Ctl} {tl : List (Ctx × Nat)} {ins : Instr}
    {st : Step} (hi : ins.Threaded) (h : Exec hw s c l d tl ins (some st) l') (s' : State) (evs : List Ev) :
    (readStep s' evs st).ctx = c ∧ (readStep s' evs st).ofHw = false ∧ ¬ (readStep s' evs st).Befalls := by
  cases h <;> first | exact hi.elim | exact ⟨rfl, rfl, id⟩

theorem readRun_all {P : Ev → Prop} : ∀ (rs : Run) (s : State) (evs : List Ev), (∀ e ∈ evs, P e) →
    (∀ st ∈ rs, ∀ s evs, P (readStep s evs st)) → ∀ e ∈ readRun s evs rs, P e
  | [], _, _, h, _ => h
  | r :: rs, s, evs, h, h1 => readRun_all rs (r.apply s) (evs ++ [readStep s evs r]) (fun e he => by
      rcases List.mem_append.mp he with he | he
      · exact h e he
      · rw [List.mem_singleton.mp he]; exact h1 r List.mem_cons_self s evs)
      fun st hst => h1 st (List.mem_cons_of_mem _ hst)

/-- The steps of instructions alone, from any state. -/
theorem acts_alone (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) {u u' : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es u') : (∀ o ∈ es, CEv.Acts o) → ∀ st ∈ emitted CEv.emit es, ∀ s evs,
      decl.outside (readStep s evs st).ctx = false ∧ (readStep s evs st).ofHw = false ∧
        ¬ (readStep s evs st).Befalls := by
  induction h with
  | refl => exact fun _ _ h => by cases h
  | cons e h1 _ ih =>
    intro h2 st hst s evs
    rcases List.mem_append.mp (show st ∈ CEv.emit e ++ emitted CEv.emit _ from hst) with h3 | h3
    swap
    · exact ih (fun o ho => h2 o (List.mem_cons_of_mem _ ho)) st h3 s evs
    cases h1 with
    | @act c _ r _ _ ho _ _ hi hx =>
      rcases List.mem_append.mp (show st ∈ r.toList ++ _ from h3) with h4 | h4
      · cases r with
        | none => cases h4
        | some r =>
          cases List.mem_singleton.mp h4
          obtain ⟨h5, h6⟩ := hx.own (hc _ _ hi) s evs
          exact ⟨by rw [h5]; exact ho, h6⟩
      · rcases List.mem_cons.mp h4 with rfl | h4
        · exact ⟨ho, rfl, id⟩
        · cases List.mem_singleton.mp h4
          exact ⟨ho, rfl, id⟩
    | _ => exact (h2 _ List.mem_cons_self).elim

/-- Every run of A by the instructions of such a program that keeps the guarantees is, read as events, an execution of B
    as `serialised` asks for it. -/
theorem serialised_of_run (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded) {es : List (Option CEv)} {u : CSys}
    (h : ReachesBy (CStep code decl hw) (codeInit code dom none) es u) (ha : ∀ o ∈ es, CEv.Acts o)
    (hg : RunGuarantees decl (State.empty dom none) (emitted CEv.emit es) hw) (hcoh : hw.dmaCoherent = true) :
    ∃ x : Execution, ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom (TCtl.init code) (fun _ => 0)
      (fun _ => 0) x ∧ x.durRegion = none ∧ x.Alone decl.outside ∧ x.size = (emitted CEv.emit es).length := by
  have hR : RunOk decl hw dom none (emitted CEv.emit es) :=
    ⟨(reaches_origin h (fun _ h => absurd h List.not_mem_nil) (not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2,
      hg, hcoh⟩
  refine ⟨_, readX_executionOf h hg hcoh (agree_confined hR) (agree_sharesConfined hR), rfl, fun i e he => .inr ?_, ?_⟩
  · exact readRun_all (P := fun e => decl.outside e.ctx = false ∧ e.ofHw = false ∧ ¬ e.Befalls) _ _ _
      (fun _ h => absurd h List.not_mem_nil)
      (acts_alone hc h ha) e (List.mem_of_getElem? he)
  · exact (readRun_length _ _ _).trans (Nat.zero_add _)

/-- What `serialised` asks for holds together, for all declarations without a budget and all
    coherent hardware. -/
theorem serialised_erfuellbar (decl : Decl) (dom : Ctx → Domain) (hb : ∀ d, decl.budget d = none)
    (hcoh : hw.dmaCoherent = true) :
    ∃ (code : Code) (x : Execution), ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom
      (TCtl.init code) (fun _ => 0) (fun _ => 0) x ∧ x.durRegion = none ∧
      (∀ pc ins, code.instr pc = some ins → ins.Threaded) ∧ x.Alone decl.outside ∧ NoRaceOnA code decl hw dom := by
  have hc : ∀ pc ins, (⟨fun _ => none, fun _ => 0⟩ : Code).instr pc = some ins → ins.Threaded := nofun
  obtain ⟨x, h1, h2, h3, -⟩ := serialised_of_run (hw := hw) (decl := decl) (dom := dom) hc (.refl _) nofun
    (emptyRun_guarantees hb) hcoh
  refine ⟨_, x, h1, h2, hc, h3, fun es u h ha i j => ?_⟩
  have : es = [] := by
    cases h with
    | refl => rfl
    | cons e h1 =>
      cases h1 with
      | act _ _ _ _ hi => cases hi
      | _ => exact (ha _ List.mem_cons_self).elim
  subst this
  exact Goal.stepRace_nil _ i j

end Gabbro.Core.Axiomatic
