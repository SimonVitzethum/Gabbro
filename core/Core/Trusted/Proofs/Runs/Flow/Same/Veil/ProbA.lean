module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Picked

/-
  Noninterference in probability over machine A for a text whose secrets keep to static bounds
  (`probNoninterferent_beside`): two adversaries that pick alike where an observer sees alike keep their histories
  beside
  each other.
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat} {u₀ : CSys} {A A' : Adversary}

theorem lastState_add (u₀ : CSys) (h : List Choice) (p : Choice) : lastState u₀ (h ++ [p]) = p.2 := by
  unfold lastState
  rw [List.getLast?_append]
  rfl

theorem lastState_beside {h h' : List Choice} (hr : List.Forall₂ (ChoiceBeside decl Γ ℓ) h h')
    (hu : u₀.Beside decl Γ ℓ u₀) : (lastState u₀ h).Beside decl Γ ℓ (lastState u₀ h') := by
  have h1 := CSys.Beside.lastState hr hu h.length
  rwa [List.take_length, ← forall₂_length hr, List.take_length] at h1

/-- The same drawn answer from two states beside each other leads to states beside each other. -/
theorem CSys.Beside.answer {u u' : CSys} (hu : u.Beside decl Γ ℓ u') {c : Ctx} {m : Msg}
    (hq : m.label = decl.qlabel m.qid) :
    ChoiceBeside decl Γ ℓ (some (.env (.recv c m)), ⟨(Step.recv c m).apply u.ref, u.ctl, u.uarch, u.timeline⟩)
      (some (.env (.recv c m)), ⟨(Step.recv c m).apply u'.ref, u'.ctl, u'.uarch, u'.timeline⟩) := by
  refine ⟨.inr ⟨_, _, rfl, rfl, rfl, fun q hq => by cases List.mem_singleton.mp hq; exact trivial⟩,
    hu.ref.recv c rfl, hu.ctl, hu.uarch, hu.timeline, hu.told.apply (fun c' m₀ h => ?_) fun _ h => (nomatch h)⟩
  cases h
  exact hq

theorem ChoiceBeside.pickMatch {p p' : Choice} (h : ChoiceBeside decl Γ ℓ p p') (hr : restartOf p = restartOf p')
    (hn : ∀ c m ch rel a, p'.1 ≠ some (.env (.send c m ch rel a))) : PickMatch ℓ p p' :=
  (h.symm.pick hn).match_ hr.symm (.same p')

theorem Hw.Even.simulated (h : hw.Even) : hw.simulated.Even := ⟨h.steady, h.buffers, h.reads, h.blind⟩

theorem Hw.Still.simulated (h : hw.Still) : hw.simulated.Still := ⟨h.faults, h.stable, h.declared, h.onward⟩

/-- What the picks of the outside write goes to cells an observer may read. -/
def PicksShown (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (ℓ : Nat) : Prop :=
  ∀ (A : Adversary) h, A.ValidF hw.freshRandom code decl hw u₀ → ReachedF hw.freshRandom decl u₀ A h →
    ShownWrite ℓ (A h)

/-- **Two adversaries that pick alike keep their histories beside each other.** -/
theorem Adversary.step_beside (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still)
    (hu : u₀.Beside decl Γ ℓ u₀) (hw₀ : PicksShown code decl hw u₀ ℓ) (hA : A.ValidF hw.freshRandom code decl hw u₀)
    (hA' : A'.ValidF hw.freshRandom code decl hw u₀) {h h' : List Choice}
    (hr : ReachedF hw.freshRandom decl u₀ A h) (hr' : ReachedF hw.freshRandom decl u₀ A' h')
    (hb : List.Forall₂ (ChoiceBeside decl Γ ℓ) h h') (hp : PickMatch ℓ (A h) (A' h'))
    (ht : ∀ x y, toldOf (A h).1 = some x → toldOf (A' h').1 = some y → x = y) :
    rndF hw.freshRandom decl (A h).1 = rndF hw.freshRandom decl (A' h').1 ∧
      ∀ d, Drawable (rndF hw.freshRandom decl (A h).1) d →
        let p := drawnTo (fun _ ch => rndF hw.freshRandom decl ch.1)
          (fun h ch d => withDrawF hw.freshRandom decl (lastState u₀ h) ch d) A h d
        let p' := drawnTo (fun _ ch => rndF hw.freshRandom decl ch.1)
          (fun h ch d => withDrawF hw.freshRandom decl (lastState u₀ h) ch d) A' h' d
        ChoiceBeside decl Γ ℓ p p' ∧ PickMatch ℓ p p' := by
  have hs := lastState_beside hb hu
  unfold drawnTo
  dsimp only
  cases hf : rndF hw.freshRandom decl (A h).1 with
  | none =>
    have hf' : rndF hw.freshRandom decl (A' h').1 = none := by
      cases hf' : rndF hw.freshRandom decl (A' h').1 with
      | none => rfl
      | some ws =>
        cases hr0 : hw.freshRandom with
        | false => rw [hr0] at hf'; cases hf'
        | true =>
          rw [hr0] at hf hf'
          obtain ⟨⟨c, m, ws'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hf'
          obtain ⟨m', h2, -⟩ := randomDraw_of_pick (ℓ := ℓ) hp.1.symm hp.2.2.1.symm
            (fun h3 h4 => (hp.2.2.2.1 (hp.1.trans h3) (hp.2.2.1.trans h4)).symm) h1
          rw [rndF, h2] at hf
          cases hf
    rw [hf']
    refine ⟨rfl, fun d _ => ⟨?_, hp⟩⟩
    exact CStepOrWait.beside_of_pick hc hh hS hs (hA.undrawn hr hf) (hA'.undrawn hr' hf') hp ht (hw₀ A h hA hr)
      (hw₀ A' h' hA' hr')
  | some ws =>
    cases hr0 : hw.freshRandom with
    | false => rw [hr0] at hf; cases hf
    | true =>
      have hv := hA h
      rw [hf] at hv
      rw [hr0] at hf hv hr
      obtain ⟨⟨c, m, ws'⟩, h1, rfl⟩ := Option.map_eq_some_iff.1 hf
      obtain ⟨m', h2, hm⟩ := randomDraw_of_pick hp.1 hp.2.2.1 hp.2.2.2.1 h1
      have h3 : rndF true decl (A' h').1 = some ws' := by rw [rndF, h2]; rfl
      rw [h3]
      refine ⟨rfl, fun d hd => ?_⟩
      have h4 := hv d hr hd
      show ChoiceBeside decl Γ ℓ (withDraw decl _ (A h) d) (withDraw decl _ (A' h') d) ∧ _
      change CStepOrWait code decl hw _ (withDraw decl _ (A h) d).1 (withDraw decl _ (A h) d).2 at h4
      show _ ∧ PickMatch ℓ (withDraw decl _ (A h) d) (withDraw decl _ (A' h') d)
      unfold withDraw at h4 ⊢
      rw [h1] at h4 ⊢
      rw [h2]
      dsimp only at h4 ⊢
      rw [← hm d]
      have h5 := hs.answer (c := c) h4.recv_label
      exact ⟨h5, h5.pickMatch rfl nofun⟩

open Classical in
/-- **Noninterference in probability over machine A for a text with secrets.** An observation that does not tell runs
    beside each other apart tells no two adversaries apart that pick alike where it sees alike. -/
theorem probNoninterferent_beside {Obs : Type} {obs : List Choice → Obs} (hc : code.Levelled decl Γ) (hh : hw.Even)
    (hS : hw.Still) (hu : u₀.Beside decl Γ ℓ u₀) (hw₀ : PicksShown code decl hw u₀ ℓ)
    (hpos : ∀ q ws, decl.random q = ws → ws ≠ [] → 0 < ws.sum)
    (hobs : ∀ {h h'}, List.Forall₂ (ChoiceBeside decl Γ ℓ) h h' → obs h = obs h') :
    ProbNoninterferent code decl hw u₀ ℓ obs := by
  refine ⟨hpos, fun A A' hA hA' _ _ _ _ hs k T => ?_⟩
  refine expOfG_related (R := fun h h' => List.Forall₂ (ChoiceBeside decl Γ ℓ) h h' ∧ List.Forall₂ (PickMatch ℓ) h h')
    (fun h h' hr hr' ⟨h1, h2⟩ => ?_) (fun h h' _ _ ⟨h1, _⟩ => by
      show (if T (obs h) then _ else _) = if T (obs h') then _ else _
      rw [hobs h1]) k .nil .nil ⟨.nil, .nil⟩
  obtain ⟨h3, h4⟩ := hs h h' hr hr' (hobs h1) h2
  obtain ⟨h5, h6⟩ := Adversary.step_beside hc hh hS hu hw₀ hA hA' hr hr' h1 h3 h4
  refine ⟨h5, fun d hd => ?_⟩
  obtain ⟨h7, h8⟩ := h6 d hd
  exact ⟨forall₂_append h1 (.cons h7 .nil), forall₂_append h2 (.cons h8 .nil)⟩

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- Runs of A beside each other show an observer the same. -/
theorem CodeModel.lowObsFrom_beside (M : CodeModel) {p : String} {h : Hw} {ℓ : Nat} {u0 : CSys} {s : State}
    {Γ : Nat → Bound} (hc : (M.code p).Levelled (M.decl p) Γ) (hh : h.Even) (hS : h.Still)
    (hu : u0.Beside (M.decl p) Γ ℓ u0) {tr tr' : List Choice}
    (hb : List.Forall₂ (ChoiceBeside (M.decl p) Γ ℓ) tr tr') :
    M.lowObsFrom p h ℓ u0 s tr = M.lowObsFrom p h ℓ u0 s tr' := by
  have B := M.readOf_beside (s := s) (ua := u0.uarch) hb
  unfold CodeModel.lowObsFrom
  rw [B.lowOutputs, B.lowInputs, sharedSeen_beside hb, enabledChanges_beside hb hc hh hS hu ℓ]

/-- An admissible start is beside itself: every register and every state of a transient is public there. -/
theorem _root_.Gabbro.Core.Ref.CSys.Beside.start {code : Code} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat} {s : State}
    {ctl : Ctx → Ctl} {ua : Nat → Nat} (hc : code.Levelled decl Γ) (hs : AdmissibleStart s)
    (hl : AdmissibleCtl code ctl) : CSys.Beside decl Γ ℓ ⟨s, ctl, ua, []⟩ ⟨s, ctl, ua, []⟩ := by
  refine ⟨.refl, fun c => hc.entry (hl c).1, rfl, rfl, fun p hp => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hs
  rw [show s.received = [] from h1] at hp
  cases hp

end Gabbro.Core.Goal
