module

public import Core.Lang.M0a.Proofs.Goal.Nothing
public import Core.Lang.M0a.Proofs.Goal.Public
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Trusted.Proofs.Runs.Flow.SameChoice

/-
  The conjuncts of the goal about secrets, on machine A and on machine B, from the start of the model and from every
  free one: noninterference, and noninterference in probability. All data of the stage is public, so each run is its
  own secret-free one, and a step is determined by the state and the pick of the adversary.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

theorem trace_reaches {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u : Sys} {tr : List (Option Ev × Sys)}
    (h : Trace step u tr) : ∃ v, ReachesBy step u (tr.map Prod.fst) v := by
  induction h with
  | nil u => exact ⟨u, .refl u⟩
  | cons h1 _ ih => obtain ⟨v, h2⟩ := ih; exact ⟨v, .cons _ h1 h2⟩

/-- What a valid adversary reaches is reached by steps of the machine. -/
theorem reachedF_reaches {code : Code} {decl : Decl} {hw : Hw} {fresh : Bool} {A : Adversary} {u₀ : CSys}
    (hA : A.ValidF fresh code decl hw u₀) {h : List Choice} (hr : ReachedF fresh decl u₀ A h) :
    ∃ es, ReachesBy (CStep code decl hw) u₀ es (lastState u₀ h) := by
  have last : ∀ (h : List Choice) (x : Choice), lastState u₀ (h ++ [x]) = x.2 := fun h x => by
    simp only [lastState, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some,
      Option.getD_some]
  induction hr with
  | nil => exact ⟨[], .refl _⟩
  | @step h d hd hr ih =>
    obtain ⟨es, ih⟩ := ih
    rw [last]
    have key : ∀ ch : Choice, CStepOrWait code decl hw (lastState u₀ h) ch.1 ch.2 →
        ∃ es, ReachesBy (CStep code decl hw) u₀ es ch.2 := by
      intro ch hs
      rcases hs with hs | ⟨-, hs⟩
      · exact ⟨_, fairProgress_reachesBy_snoc ih hs⟩
      · exact ⟨es, by rw [hs]; exact ih⟩
    refine key _ ?_
    cases hw₀ : rndF fresh decl (A h).1 with
    | some ws =>
      dsimp only [hw₀]
      exact hA h d hr hd
    | none =>
      dsimp only [hw₀]
      exact hA.undrawn hr hw₀

section
variable {code : Code} {decl : Decl} {hw : Hw} (hi : ∀ pc i, code.instr pc = some i → TeamForm i)
  (hq : ∀ q, decl.qlabel q = 0) (hc : ∀ c, decl.clearance c = 0) (hn : hw.noRestore = true)
include hi hq hc hn

/-- Every write of an outside party on the runs of a program of the stage goes into a live cell of the label zero,
    where the runs are memory safe. -/
theorem allPublicAt_of {u₀ : CSys} {ℓ : Nat} (hf : u₀.ref.forced = []) (hcell : PublicCells u₀.ref)
    (hs : ∀ {es v}, ReachesBy (CStep code decl hw) u₀ es v → MemorySafe u₀.ref (emitted CEv.emit es)) :
    AllPublicAt code decl hw u₀ ℓ := by
  refine ⟨fun q => by rw [hq]; exact Nat.zero_and _, fun A h hA hr c via ev a d he => ?_⟩
  have hw₀ : rndF hw.freshRandom decl (A h).1 = none := by
    rw [he]
    cases hw.freshRandom <;> rfl
  obtain ⟨es, h1⟩ := reachedF_reaches hA hr
  have h2 := hA.undrawn hr hw₀
  rw [he] at h2
  rcases h2 with h2 | ⟨h2, -⟩
  swap
  · cases h2
  have h3 := fairProgress_reachesBy_snoc h1 h2
  have pub := publicStep_run hi hq hc hn h1
  obtain ⟨h4, -⟩ := AB.reaches_origin h1 (fun c hm => by rw [hf] at hm; cases hm) fun snap hm => pub _ hm
  have happ : emitted CEv.emit (es ++ [some (CEv.env (.access c via ev a d))]) =
      emitted CEv.emit es ++ [.access c via ev a d] := by
    rw [emitted, List.flatMap_append]
    rfl
  have h5 := hs h3 (emitted CEv.emit es).length (.access c via ev a d) (by
    rw [happ]
    exact List.getElem?_concat_length)
  rw [happ, List.take_left' rfl] at h5
  change memorySafeAt (u₀.ref.after (emitted CEv.emit es)) _ at h5
  rw [← h4] at h5
  obtain ⟨⟨-, cell, h6, h7, h8⟩, -⟩ := h5
  have h9 := publicCells_run pub hcell
  rw [← h4] at h9
  generalize (A h).2 = v at h2
  cases h2 with
  | env _ _ =>
    have h10 : cellLabel (Step.apply (lastState u₀ h).ref (.access c via ev a d)) via = 0 := by
      unfold cellLabel
      rw [show (Step.apply (lastState u₀ h).ref (.access c via ev a d)).cells via.loc = some cell from h6]
      exact (if_pos ⟨h8.symm, by rw [h7]; exact nofun⟩).trans (h9 _ _ h6)
    show Ref.Flows (cellLabel (Step.apply (lastState u₀ h).ref (.access c via ev a d)) via) ℓ
    rw [h10]
    exact Nat.zero_and _

end

variable (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)

section
variable {p : String} {h : Hw} (hp : Ordered p) (hh : M.rowsHold p h)

include hp

theorem model_qlabel (q : Nat) : (M.decl p).qlabel q = 0 := by
  obtain ⟨_, _, _, _, _, cls⟩ := hp.headed
  exact cls.label q

theorem model_clearance (c : Nat) : (M.decl p).clearance c = 0 := by
  obtain ⟨_, _, _, _, _, cls⟩ := hp.headed
  exact cls.clearance c

theorem model_weights (q : Nat) (ws : List Nat) (h : (M.decl p).random q = ws) (hn : ws ≠ []) : 0 < ws.sum := by
  obtain ⟨_, _, _, _, _, cls⟩ := hp.headed
  exact absurd (h.symm.trans (cls.random q)) hn

theorem model_within (es : List (Option CEv)) : WithinEnvelope (M.decl p) es := by
  obtain ⟨_, _, _, _, _, cls⟩ := hp.headed
  exact fun k pt hf => absurd (hf.symm.trans cls.faults) (Option.some_ne_none _)

include hh

theorem model_reveals (c : Nat) : h.reveals c = 0 := by
  obtain ⟨_, _, _, _, _, cls⟩ := hp.headed
  rw [hh.2.2.2.2.1, show (M.decl p).reveal = fun _ => 0 from cls.reveal]

theorem model_noRestore : h.noRestore = true := hh.1 27 (hp.row (mem_named (by omega)))
theorem model_stableHw : h.stableHw = true := hh.1 29 (hp.row (.inr (.inl rfl)))
theorem model_zeroesFresh : h.zeroesFresh = true := hh.1 31 (hp.row (mem_named (by omega)))

include he

theorem secureA_of {u₀ : CSys} {s : State} {ℓ : Nat} : M.SecureAFrom p h ℓ u₀ s := by
  refine M.secureAFrom_same (model_reveals M hp hh) fun tr ht => ?_
  obtain ⟨v, h1⟩ := trace_reaches ht
  exact secretsZero_read (model_clearance M hp) (publicStep_run (fun _ _ hi => hp.form M he hi)
    (model_qlabel M hp) (model_clearance M hp) (model_noRestore M hp hh) h1)

theorem probA_of {Obs : Type} {u₀ : CSys} {ℓ : Nat} {obs : List Choice → Obs} (hf : u₀.ref.forced = [])
    (hcell : u₀.ref.cells = fun _ => none)
    (hs : ∀ {es v}, ReachesBy (M.step p h) u₀ es v → MemorySafe u₀.ref (emitted CEv.emit es)) :
    ProbNoninterferent (M.code p) (M.decl p) h.simulated u₀ ℓ obs := by
  have hst := model_stableHw M hp hh
  refine probNoninterferent_public (hw := h.simulated) hst ?_ (model_weights M hp) obs
  have hn := model_noRestore M hp hh
  refine allPublicAt_of (hw := h.simulated) (fun _ _ hi => hp.form M he hi) (model_qlabel M hp)
    (model_clearance M hp) hn hf (fun l cell hl => ?_) fun {es v} hr => ?_
  · rw [hcell] at hl
    cases hl
  · rw [show CStep (M.code p) (M.decl p) h.simulated = _ from CStep.simulated_eq (model_reveals M hp hh)] at hr
    exact hs hr

/-- Any set of executions of the program whose answers carry their declared labels is noninterferent. -/
theorem secureB_of {E : Hw → Execution → Prop} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {ℓ : Nat}
    (hE : E h.simulated = E h) (X : ∀ x, E h x → ExecutionOfFrom (M.code p) h (M.decl p).outside (M.decl p).device
      (M.decl p).clearance (M.initDom p) t0 img ua0 x)
    (hr : ∀ x, E h x → ∀ i c m, x.event i = some (.recv c m) → m.label = 0) : M.Secure p h ℓ E := by
  unfold CodeModel.Secure
  rw [hE]
  exact NoninterferentAt.same fun x hx => secretsZero_of_labels (model_clearance M hp) (hr x hx)
    fun _ _ _ _ _ _ _ _ hk => created_public (fun _ _ hi => hp.form M he hi) (model_zeroesFresh M hp hh)
      (X x hx) (model_clearance M hp) hk

theorem probB_of {Obs : Type}
    {E : Execution → Prop} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} {ℓ : Nat} {obs : List Execution → Obs} {fresh : Bool}
    (X : ∀ x, E x → ExecutionOfFrom (M.code p) h.simulated (M.decl p).outside (M.decl p).device
      (M.decl p).clearance (M.initDom p) t0 img ua0 x) (hd : ∀ x, E x → x.durRegion = durableOfText p)
    (hns : ∀ x, E x → x.SpawnsOnce)
    (hr : ∀ x, E x → ∀ i c m, x.event i = some (.recv c m) → m.label = 0) :
    ProbNoninterferentB E (M.decl p) (M.initDom p) ℓ obs fresh := by
  have hi := fun pc i (hi : (M.code p).instr pc = some i) => hp.form M he hi
  have hst := model_stableHw M hp hh
  have hz := model_zeroesFresh M hp hh
  exact probNoninterferentB_public (hw := h.simulated) ⟨X, hd, hns⟩ hst hz
    (fun x hx e hv => allPublic_event (hw := h.simulated) hi hz (X x hx) (model_clearance M hp) (hr x hx) hv)
    (model_weights M hp) obs fresh

end

include he in
/-- The legs about secrets on A for a program of several contexts, from every start: each run is one of the machine
    without secrets, with the same choices and the same view of the observer, and no adversary that sees only this view
    learns a secret with any probability. -/
theorem Starts.secret {q : Prog} (hq : q.Ok) {h : Hw} (hh : M.rowsHold q.text h) {u : CSys} (st : Starts q h u)
    (hf : u.ref.forced = []) {ℓ : Nat} {s : State} {Obs : Type} {obs : List Choice → Obs} :
    M.SecureAFrom q.text h ℓ u s ∧
      ProbNoninterferent (M.code q.text) (M.decl q.text) h.simulated u ℓ obs := by
  have ho : Ordered q.text := ⟨q, hq, rfl⟩
  have hc : M.code q.text = elaborateText q.text := by
    rw [CodeModel.code, hq.headed.devices, (he _).1]
    rfl
  refine ⟨secureA_of M he ho hh, probA_of M he ho hh hf (funext st.cells) fun {es v} hr => ?_⟩
  rw [CodeModel.step, hc] at hr
  exact (st.guarantees hq (selected he hh) hr).2.1.memorySafe

section executions

variable {p : String} (ho : Ordered p) {h : Hw} (hh : M.rowsHold p h) {ℓ : Nat}
  {Obs : Type} {obs : List Execution → Obs} {fresh : Bool}
include he ho hh

/-- The legs about secrets on B for a program of several contexts, from the start of the model. -/
theorem Ordered.secretB : M.Secure p h ℓ (M.execsB p) ∧
    ProbNoninterferentB (M.execsB p h.simulated) (M.decl p) (M.initDom p) ℓ obs fresh := by
  have hl := model_qlabel M ho
  have hs := execsB_simulated_eq (M := M) (p := p) (model_reveals M ho hh)
  have once : ∀ x, M.execsB p h.simulated x → x.SpawnsOnce := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := ho
    exact (hq.ranInit M he hh (hs ▸ hx)).spawnsOnce hq (selected he hh)
  exact ⟨secureB_of M he ho hh hs (fun x hx => hx.1) fun x hx i c m hm => ((hx.2.2.1 i c m hm).1).trans (hl _),
    probB_of M he ho hh (fun x hx => hx.1) (fun x hx => hx.2.1) once
      fun x hx i c m hm => ((hx.2.2.1 i c m hm).1).trans (hl _)⟩

/-- The legs about secrets on B for a program of several contexts, from every free start. -/
theorem Ordered.secretBFrom {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} :
    M.Secure p h ℓ (fun h => M.execsBFrom p h t0 img ua0) ∧
      ProbNoninterferentB (M.execsBFrom p h.simulated t0 img ua0) (M.decl p) (M.initDom p) ℓ obs
        fresh := by
  have hl := model_qlabel M ho
  have hs := execsBFrom_simulated_eq (M := M) (p := p) (t0 := t0) (img := img) (ua0 := ua0) (model_reveals M ho hh)
  have once : ∀ x, M.execsBFrom p h.simulated t0 img ua0 x → x.SpawnsOnce := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := ho
    exact (hq.ranFrom M he hh (hs ▸ hx)).spawnsOnce hq (selected he hh)
  exact ⟨secureB_of M he ho hh (E := fun h => M.execsBFrom p h t0 img ua0) hs (fun x hx => hx.1)
      fun x hx i c m hm => ((hx.2.2.2.1 i c m hm).1).trans (hl _),
    probB_of M he ho hh (fun x hx => hx.1) (fun x hx => hx.2.1) once
      fun x hx i c m hm => ((hx.2.2.2.1 i c m hm).1).trans (hl _)⟩

end executions

variable (ha : ∀ t, M.accepts t = accepts t)
  (hA : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ {es u},
    ReachesBy (M.step p h) (M.init p) es u → WithinEnvelope (M.decl p) es → M.AGuarantees p h es)
  (hAf : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
        ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u → WithinEnvelope (M.decl p) es →
        M.AGuaranteesFrom p h s es)

include ha he

include hA in
theorem goal_secure : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    timeKept p h → ∀ ℓ, M.SecureA p h ℓ ∧ M.Secure p h ℓ (M.execsB p) ∧
    ProbNoninterferent (M.code p) (M.decl p) h.simulated (M.init p) ℓ (M.lowObs p h.simulated ℓ) ∧
    ProbNoninterferentB (M.execsB p h.simulated) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h.simulated ℓ)
      h.freshRandom := by
  intro p h hp hh _ hcpu _ ℓ
  have ho := model_ordered M ha hp
  exact ⟨secureA_of M he ho hh, (ho.secretB M he hh (Obs := Unit) (obs := fun _ => ()) (fresh := false)).1,
    probA_of M he ho hh rfl rfl fun hr => (hA p h hp hh hcpu hr (model_within M ho _)).1.memorySafe,
    (ho.secretB M he hh).2⟩

include hAf in
/-- The bounds a text declares are a part of the statement; `hP` has them. -/
theorem goal_secureFree (hP : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ
      (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
      AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      AdmissibleTCtl (M.code p) t0 →
      ProbGuarantees (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ ℓ (WithinEnvelope (M.decl p)) (timeKept p h) ∧
      ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p) h.outsideTouches h.wall
        h.isolated h.freshRandom ℓ (M.initDom p) (timeKept p h)) : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults =
            false → ∀ ℓ
    (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    (h.faults = false → timeKept p h → M.SecureAFrom p h ℓ ⟨s, ctl, ua, []⟩ s ∧
      M.Secure p h ℓ (fun h => M.execsBFrom p h t0 img ua0) ∧
      ProbNoninterferent (M.code p) (M.decl p) h.simulated ⟨s, ctl, ua, []⟩ ℓ (M.lowObsFrom p h.simulated ℓ ⟨s, ctl,
        ua, []⟩ s) ∧
      ProbNoninterferentB (M.execsBFrom p h.simulated t0 img ua0) (M.decl p) (M.initDom p) ℓ
        (M.lowObsBFrom p h.simulated ℓ (M.execsBFrom p h.simulated t0 img ua0)) h.freshRandom) ∧
    ProbGuarantees (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ ℓ (WithinEnvelope (M.decl p)) (timeKept p h) ∧
    ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p) h.outsideTouches h.wall h.isolated
      h.freshRandom ℓ (M.initDom p) (timeKept p h) := by
  intro p h hp hh hcpu ℓ s ctl ua t0 img ua0 hs hd hdr hctl ht0
  have ho := model_ordered M ha hp
  have hsafe := fun {es v} (hr : ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es v) =>
    (hAf p h hp hh hcpu s ctl ua hs hd hdr hctl hr (model_within M ho _)).1.memorySafe
  refine ⟨fun _ _ => ⟨secureA_of M he ho hh,
    (ho.secretBFrom M he hh (Obs := Unit) (obs := fun _ => ()) (fresh := false)).1, probA_of M he ho hh ?_ hs.1 hsafe,
    (ho.secretBFrom M he hh).2⟩, hP p h hp hh hcpu ℓ s ctl ua t0 img ua0 hs hd hdr hctl ht0⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hf, -⟩ := hs
  exact hf

end Gabbro.Core.Lang.M0a
