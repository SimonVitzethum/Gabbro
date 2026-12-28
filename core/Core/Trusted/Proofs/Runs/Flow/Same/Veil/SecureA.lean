module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Trace
public import Core.Trusted.Proofs.Runs.Flow.Unrevealed
public import Core.Trusted.Goal.Legs2

/-
  Noninterference over machine A of a text whose secrets keep to static bounds (`CodeModel.secureAFrom_beside`): each
  run is matched by the run beside it in which every answer above the observer is zero.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What outside parties do holds no secret above `ℓ`: no write of theirs into a cell above `ℓ`, no memory provided and
    no handle given by one of a clearance above `ℓ`, other than at zero (`Execution.SecretsZero` without the answers).
    -/
def Execution.PartiesZero (x : Execution) (outside : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) → outside e.ctx = true → e.kind.writes = true →
    x.LocAbove i e.loc ℓ → e.value = 0) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp,
    x.event i = some (.alloc c base size gen owner label kind purpose dur ly shp) → outside c = true →
    ¬ Flows (clearance c) ℓ → base = 0 ∧ gen = 0) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp content,
    x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) →
    outside c = true → ¬ Flows (clearance c) ℓ → base = 0 ∧ gen = 0) ∧
  (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → outside c = true → outside d = false →
    ¬ Flows (clearance c) ℓ → h.base = 0 ∧ h.gen = 0) ∧
  ∀ i c d h shp, x.event i = some (.share c d h shp) → outside c = true → outside d = false →
    ¬ Flows (clearance c) ℓ → h.base = 0 ∧ h.gen = 0

theorem Execution.Beside.partiesZero {chan : Nat → Nat} {ℓ : Nat} {x y : Execution} (h : x.Beside chan ℓ y)
    {outside : Ctx → Bool} {clearance : Ctx → Nat} (hz : x.PartiesZero outside clearance ℓ) :
    y.PartiesZero outside clearance ℓ := by
  unfold Execution.PartiesZero
  simp only [h.event.all, h.locAbove]
  exact hz

/-- Cells of label zero and parties of clearance zero hold no secret. -/
theorem Execution.partiesZero_of_labels {x : Execution} {outside : Ctx → Bool} {clearance : Ctx → Nat} {ℓ : Nat}
    (hc : ∀ c, clearance c = 0) (hl : ∀ a base size gen owner label kind purpose,
      x.Created a base size gen owner label kind purpose → label = 0) : x.PartiesZero outside clearance ℓ := by
  have h0 : ∀ c, Flows (clearance c) ℓ := fun c => by rw [hc]; exact flows_zero ℓ
  refine ⟨fun i h e a d _ _ _ hf => (not_locAbove hl i _ hf).elim, ?_, ?_, ?_, ?_⟩
  all_goals intros; exact absurd (h0 _) ‹_›

end Gabbro.Core.Axiomatic

namespace Gabbro.Core.AB

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

theorem readRun_recv {i : Nat} {c : Ctx} {m : Message} : ∀ {run : Run} {s : State} {evs : List Ev},
    (readRun s evs run)[i]? = some (.recv c m) → evs[i]? = some (.recv c m) ∨
      ∃ n, Step.recv c n ∈ run ∧ m = toMessage n := by
  intro run
  induction run with
  | nil => exact fun h => .inl h
  | cons r run ih =>
    intro s evs h
    rcases ih h with h1 | ⟨n, h1, h2⟩
    · by_cases hi : i < evs.length
      · rw [List.getElem?_append_left hi] at h1
        exact .inl h1
      · rw [List.getElem?_append_right (Nat.not_lt.mp hi)] at h1
        have h2 := List.mem_of_getElem? h1
        have h3 := List.mem_singleton.mp h2
        cases r with
        | recv c' n =>
          injection h3 with h4 h5
          subst h4
          exact .inr ⟨n, .head _, h5⟩
        | _ => cases h3
    · exact .inr ⟨n, .tail _ h1, h2⟩

end Gabbro.Core.AB

namespace Gabbro.Core.Ref

variable {code : Code} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat}

/-- With the payload zero, no answer above the observer is anything else. -/
theorem recv_hidden {tr tr' : List Choice}
    (h : List.Forall₂ (fun p p' => ChoiceBeside decl Γ ℓ p p' ∧ Given (Msg.hide ℓ) p p') tr tr') {c : Ctx}
    {m : Msg} (hm : Step.recv c m ∈ emitted CEv.emit (tr'.map Prod.fst))
    (hr : ∀ p ∈ tr, ∀ c r v d cell w rd, p.1 = some (.act c r v d cell w rd) → ∀ c' m', r ≠ some (.recv c' m'))
    (hl : ¬ Flows m.label ℓ) : m.payload = 0 := by
  induction h with
  | nil => cases hm
  | @cons p p' tr tr' h1 _ ih =>
    rcases List.mem_append.mp (show Step.recv c m ∈ CEv.emit p'.1 ++ emitted CEv.emit (tr'.map Prod.fst) from hm)
      with h5 | h5
    obtain ⟨⟨⟨-, h3⟩ | ⟨e, e', h2, h3, h6, -⟩, -⟩, h4⟩ := h1
    · rw [h3] at h5
      cases h5
    · rw [h3] at h5
      cases e' with
      | act c' r v d cell w rd =>
        cases e with
        | act _ r0 =>
          injection h6 with _ h7
          rcases List.mem_append.mp h5 with h8 | h8
          · rw [Option.mem_toList] at h8
            subst h8
            obtain ⟨q, rfl, h9⟩ := Option.map_eq_some_iff.mp h7.symm
            cases q with
            | recv => exact (hr p (.head _) _ _ _ _ _ _ _ h2 _ _ rfl).elim
            | _ => cases h9
          · rcases List.mem_cons.mp h8 with h9 | h9
            · cases h9
            · cases List.mem_singleton.mp h9
        | _ => cases h6
      | env r =>
        cases List.mem_singleton.mp h5
        cases e with
        | env q =>
          cases q with
          | recv c0 m0 =>
            cases h3.symm.trans (h4 _ _ h2)
            unfold Msg.hide at hl ⊢
            split
            · rw [if_pos ‹_›] at hl
              exact (hl ‹_›).elim
            · rfl
          | _ => cases h6
        | _ => cases h6
      | _ => cases List.mem_singleton.mp h5
    · exact ih h5 fun p hp => hr p (.tail _ hp)

theorem Trace.act_recv {hw : Hw} {u : CSys} {tr : List Choice} (ht : Trace (CStep code decl hw) u tr) :
    ∀ p ∈ tr, ∀ c r v d cell w rd, p.1 = some (.act c r v d cell w rd) → ∀ c' m', r ≠ some (.recv c' m') := by
  induction ht with
  | nil => exact fun _ h => (nomatch h)
  | cons h1 _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · intro c r v d cell w rd h c' m' hr
      cases h
      cases h1 with
      | act _ _ _ _ _ hx => subst hr; exact hx.no_recv
    · exact ih p hp

end Gabbro.Core.Ref

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- What an observer sees of two runs of A beside each other is the same. -/
theorem CodeModel.readOf_beside (M : CodeModel) {p : String} {Γ : Nat → Bound} {ℓ : Nat} {s : State}
    {ua : Nat → Nat} {tr tr' : List Choice} (h : List.Forall₂ (ChoiceBeside (M.decl p) Γ ℓ) tr tr') :
    (M.readOfFrom p s ua tr).Beside (M.decl p).channelLevel ℓ (M.readOfFrom p s ua tr') :=
  (AB.readRun_beside (emitted_beside h) .refl (.refl [])).ofList _ _ _ _

/-- **Noninterference over machine A for a text with secrets.** Where every instruction keeps to static bounds of what
    may hold a secret, each run is matched by the run in which every answer above the observer is zero. -/
theorem CodeModel.secureAFrom_beside (M : CodeModel) {p : String} {h : Hw} {ℓ : Nat} {u0 : CSys} {s : State}
    {Γ : Nat → Bound} (hc : (M.code p).Levelled (M.decl p) Γ) (hh : h.Even) (hS : h.Still)
    (hr : ∀ c, h.reveals c = 0) (h0 : ∀ c, (u0.ctl c).Beside ℓ (Γ (u0.ctl c).pc) (u0.ctl c))
    (ht0 : Told (M.decl p) u0.ref) (hz : ∀ tr, Trace (M.step p h) u0 tr →
      (M.readOfFrom p s u0.uarch tr).PartiesZero (M.decl p).outside (M.decl p).clearance ℓ) :
    M.SecureAFrom p h ℓ u0 s := by
  have hu : u0.Beside (M.decl p) Γ ℓ u0 := ⟨.refl, h0, rfl, rfl, ht0⟩
  have both : ∀ {tr tr' : List Choice},
      List.Forall₂ (fun q q' => ChoiceBeside (M.decl p) Γ ℓ q q' ∧ Given (Msg.hide ℓ) q q') tr tr' →
      List.Forall₂ (ChoiceBeside (M.decl p) Γ ℓ) tr tr' := forall₂_imp And.left
  have zero : ∀ {tr tr' : List Choice}, Trace (M.step p h) u0 tr →
      List.Forall₂ (fun q q' => ChoiceBeside (M.decl p) Γ ℓ q q' ∧ Given (Msg.hide ℓ) q q') tr tr' →
      (M.readOfFrom p s u0.uarch tr').SecretsZero (M.decl p).outside (M.decl p).clearance ℓ := by
    intro tr tr' h1 h2
    refine ⟨fun i c m h3 h4 => ?_, (M.readOf_beside (both h2)).partiesZero (hz tr h1)⟩
    rcases AB.readRun_recv h3 with h5 | ⟨n, h5, rfl⟩
    · cases h5
    · exact recv_hidden h2 h5 h1.act_recv h4
  intro tr ht
  rw [step_simulated_eq hr]
  obtain ⟨tr', h1, h2⟩ := ht.beside hc hh hS (.zero ℓ) hu
  have shown : ∀ {tr tr' : List Choice}, List.Forall₂ (ChoiceBeside (M.decl p) Γ ℓ) tr tr' →
      (M.readOfFrom p s u0.uarch tr).Beside (M.decl p).channelLevel ℓ (M.readOfFrom p s u0.uarch tr') :=
    fun h2 => M.readOf_beside h2
  have B := shown (both h2)
  refine ⟨tr', h1, zero ht h2, B.sameChoices, B.lowInputs _ _ _ _, noiseOf_beside (both h2), B.lowOutputs _ _ _ _ _ _ _,
    sharedSeen_beside (both h2), enabledChanges_simulated.trans (enabledChanges_beside (both h2) hc hh hS hu ℓ), ?_, ?_⟩
  · rintro z hz1 ⟨suf, rfl⟩
    obtain ⟨suf', h3, h4⟩ := hz1.beside_onto hc hh hS (.zero ℓ) (both h2) hu h1
    have h4 := forall₂_append h2 h4
    have B := shown (both h4)
    exact ⟨_, h3, ⟨suf', rfl⟩, zero hz1 h4, B.sameChoices, B.lowInputs _ _ _ _, noiseOf_beside (both h4),
      B.lowOutputs _ _ _ _ _ _ _, sharedSeen_beside (both h4),
      enabledChanges_simulated.trans (enabledChanges_beside (both h4) hc hh hS hu ℓ)⟩
  · rintro z' hz1 ⟨suf', rfl⟩ -
    obtain ⟨suf, h3, h4⟩ := hz1.beside_onto hc hh hS (.same ℓ) (forall₂_flip ChoiceBeside.symm (both h2)) hu ht
    have h4 := forall₂_append (both h2) (forall₂_flip ChoiceBeside.symm (forall₂_imp And.left h4))
    have B := shown h4
    exact ⟨_, h3, ⟨suf, rfl⟩, B.sameChoices, B.lowInputs _ _ _ _, noiseOf_beside h4,
      B.lowOutputs _ _ _ _ _ _ _, sharedSeen_beside h4,
      enabledChanges_simulated.trans (enabledChanges_beside h4 hc hh hS hu ℓ)⟩

end Gabbro.Core.Goal
