module

public import Core.Trusted.Proofs.AB.Several.Kept.Within

/-
  Who runs and who receives, in an execution with several contexts: a context is started once and no outside party is
  (`Watch.spawns`), and memory is passed on only to a context that runs (`Watch.cleared`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {k₀ n : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {t0 : Ctx → TCtl} {img ua : Nat → Nat}

section reading

variable (H : Footing code decl hw dom x k₀ n R u run ix L) (hK : RunOk decl hw dom none (R.run ++ run))
include H hK

/-- No crash lies between two places of the reading of which the first is after its last start. -/
theorem Footing.whole {j q : Nat} : ¬ (mirror dom R run).CrashBetween (R.run.length + j) q := fun ⟨_, h1, h2, _⟩ =>
  H.lasts (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_lt (hK.wf.hbForward _ _ h2))) h1

/-- A context that runs in the reading runs in the execution. -/
theorem Footing.runs (S : Several code decl hw dom x) {j i d : Nat} {e' : Ev} (hj : ix[j]? = some i)
    (he : (mirror dom R run).event (R.run.length + j) = some e') (hs : ∀ c c' d, e' ≠ .spawn c c' d)
    (hp : ¬ e'.Paces) (h : (mirror dom R run).StartedAt d (R.run.length + j)) : x.StartedAt d i := by
  rcases h with h | ⟨s, c₀, d', h1, h2, h3⟩
  · exact .inl h
  have hs' : R.run.length ≤ s := Nat.le_of_not_lt fun h => by
    obtain ⟨q, h4, h5⟩ := H.apart hK h (Nat.le_add_right _ j) he (by rw [h1]; nofun)
    have h6 := h3 q (hK.wf.hbForward _ _ h5.1) (hK.wf.hbForward _ _ h5.2)
    exact h4.elim h6.1 h6.2
  obtain ⟨a, s', rfl, h4⟩ := H.origin hs' h1
  obtain ⟨_, h5, h6⟩ := H.back h4 h1 id
  cases h6
  obtain ⟨e, h7, h8⟩ := H.back hj he hp
  have h9 : s' < i := Nat.lt_of_le_of_ne (H.track.le h4 hj (Nat.lt_of_add_lt_add_left h2)) fun h => by
    subst h
    cases h5.symm.trans h7
    cases h8
    exact hs _ _ _ rfl
  refine .inr ⟨s', c₀, d', h5, h9, fun k h10 h11 => ?_⟩
  have h12 := H.up k (Nat.le_trans (H.track.above _ (List.mem_of_getElem? h4)) (Nat.le_of_lt h10))
    (Nat.lt_trans h11 (H.track.below _ (List.mem_of_getElem? hj)))
  exact ⟨fun h => h12 (.inl h), fun h => h12 (.inr h)⟩

end reading

variable (W : Watch code decl hw dom t0 img ua x)
include W

/-- Every spawn starts a context that does not run, and none starts context 0. -/
theorem Watch.spawns {device : Ctx → Bool} : SpawnsConfined x device := by
  have S := W.several
  have ordered : ∀ {i j c₁ c₂ c' d₁ d₂ : Nat}, x.event i = some (.spawn c₁ c' d₁) → x.event j = some (.spawn c₂ c' d₂) →
      i < j → x.CrashBetween i j := by
    intro i j c₁ c₂ c' d₁ d₂ h1 h2 h3
    obtain ⟨k, R, u, run, ix, L, H, h4, h5, hK, -⟩ := W.seen h2 rfl
    rcases Nat.lt_or_ge i k with h6 | h6
    · exact h5 i _ h1 rfl h6
    obtain ⟨a, _, g1, g2, g3⟩ := H.mirrored h6 (Nat.lt_succ_of_lt h3) h1 rfl
    obtain ⟨b, _, g4, g5, g6⟩ := H.mirrored h4 (Nat.lt_succ_self j) h2 rfl
    cases g3
    cases g6
    have g7 := Nat.add_lt_add_left (H.track.lt g1 g4 h3) R.run.length
    rcases (agree_spawnsConfined (ua := fun _ => 0) hK.guar.confinement hK.guar.outsideCleared
      fun snap => not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap).2.1 _ _ _ _ _ _ _ g2 g5
        (Nat.ne_of_lt g7) with g8 | g8 <;> exact (H.whole hK g8).elim
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ h1 h2 h3 => ?_, fun _ _ _ _ _ he => (S.plain _ _ he).elim⟩
  · obtain ⟨k, R, u, run, ix, L, H, h4, -, hK, -⟩ := W.seen he rfl
    obtain ⟨a, _, -, g2, g3⟩ := H.mirrored h4 (Nat.lt_succ_self i) he rfl
    cases g3
    exact (agree_spawnsConfined (ua := fun _ => 0) hK.guar.confinement hK.guar.outsideCleared
      fun snap => not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap).1 _ _ _ g2
  · rcases Nat.lt_or_gt_of_ne h3 with h | h
    · exact .inl (ordered h1 h2 h)
    · exact .inr (ordered h2 h1 h)

/-- A context of the program passes memory on only to a context of the program, one that runs and has not ended. -/
theorem Watch.cleared (hd : ∀ c, decl.device c = false) :
    OutsideCleared x hw decl.outside decl.clearance decl.device decl.level := by
  have S := W.several
  refine ⟨fun i c d h he hc ho => ?_, fun i c d h he hc hdc hdv => ?_, fun i c c' d he => ?_,
    fun _ _ _ _ _ he => (S.plain _ _ he).elim⟩
  · have key : ∀ e, x.event i = some e → ((∃ a shp, e = .grant c d h a shp) ∨ ∃ shp, e = .share c d h shp) → False :=
      fun e h1 h2 => by
        have h3 := (W.low h1).2.2 c d h h2 hc
        rcases ho with h4 | h4
        · cases h3.symm.trans h4
        · cases (hd d).symm.trans h4
    rcases he with ⟨a, shp, he⟩ | ⟨shp, he⟩ | ⟨-, _, _, _, _, he, -⟩
    · exact (key _ he (.inl ⟨a, shp, rfl⟩)).elim
    · exact (key _ he (.inr ⟨shp, rfl⟩)).elim
    · exact (S.plain _ _ he).elim
  · have key : ∀ e, x.event i = some e → ((∃ a shp, e = .grant c d h a shp) ∨ ∃ shp, e = .share c d h shp) →
        x.StartedAt d i ∧ ∀ q shp, q < i → x.event q = some (.endCtx d shp) →
          ∃ k, q ≤ k ∧ k < i ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm) := by
      intro e h1 h2
      have h3 : e.ofHw = false ∧ e.idle = false := by rcases h2 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
      obtain ⟨k, R, u, run, ix, L, H, h4, -, hK, -⟩ := W.seen h1 h3.1
      obtain ⟨j, e', h5, h6, h7⟩ := H.mirrored h4 (Nat.lt_succ_self i) h1 h3.2
      have h8 : ((∃ a shp, e' = .grant c d h a shp) ∨ ∃ shp, e' = .share c d h shp) := by
        rcases h2 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h7 <;>
          first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩
      have h9 := (agree_outsideCleared (ua := fun _ => 0) hK.guar.confinement hK.guar.outsideCleared
        fun snap => not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap).2.1 (R.run.length + j) c d h
          (h8.imp (fun ⟨a, shp, h⟩ => ⟨a, shp, h ▸ h6⟩) fun ⟨shp, h⟩ => ⟨shp, h ▸ h6⟩) hc hdc hdv
      refine ⟨H.runs hK S h5 h6 (fun _ _ _ h => ?_) (fun h => ?_) h9.1, fun q shp h10 h11 => ?_⟩
      · rcases h8 with ⟨_, _, h8⟩ | ⟨_, h8⟩ <;> cases h8.symm.trans h
      · rcases h8 with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact h
      · rcases Nat.lt_or_ge q k with h12 | h12
        · rcases H.base with rfl | ⟨r, rfl, h13⟩
          · exact absurd h12 (Nat.not_lt_zero _)
          · exact ⟨r, Nat.le_of_lt_succ h12, h4, .inl h13⟩
        · obtain ⟨a, _, g1, g2, g3⟩ := H.mirrored h12 (Nat.lt_succ_of_lt h10) h11 rfl
          cases g3
          obtain ⟨r, g4, -, g5⟩ := h9.2 _ _ (Nat.add_lt_add_left (H.track.lt g1 h5 h10) _) (.inl g2)
          exact (H.lasts (Nat.le_trans (Nat.le_add_right _ _) g4) g5).elim
    have h1 : x.StartedAt d i ∧ ∀ q shp, q < i → x.event q = some (.endCtx d shp) →
        ∃ k, q ≤ k ∧ k < i ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm) := by
      rcases he with ⟨a, shp, he⟩ | ⟨shp, he⟩
      · exact key _ he (.inl ⟨a, shp, rfl⟩)
      · exact key _ he (.inr ⟨shp, rfl⟩)
    refine ⟨h1.1, fun q shp h2 h3 => h1.2 q shp h2 (h3.resolve_right fun ⟨_, _, _, h4⟩ => (S.plain _ _ h4).elim)⟩
  · obtain ⟨k, R, u, run, ix, L, H, h4, -, hK, -⟩ := W.seen he rfl
    obtain ⟨a, _, -, g2, g3⟩ := H.mirrored h4 (Nat.lt_succ_self i) he rfl
    cases g3
    exact (agree_outsideCleared (ua := fun _ => 0) hK.guar.confinement hK.guar.outsideCleared
      fun snap => not_mem_restore_of_cryptoHygienic hK.guar.cryptoHygienic snap).2.2.1 _ _ _ _ g2

end Gabbro.Core.Axiomatic
