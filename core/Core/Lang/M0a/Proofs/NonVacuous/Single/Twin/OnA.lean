module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.Guess

/-!
  On hardware without speculation and faults every run on A of a code that `Idles` is one of any other such code
  with the
  same declarations.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Twin

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Hardware on which nothing happens but what the code does and what the outside may do. -/
structure Calm (h : Hw) : Prop where
  plain : PlainHw h
  window : h.specWindow = 0
  crashes : h.crashes = false
  cpu : h.cpuFaults = false
  stable : h.stableHw = true
  access : h.noUndeclaredAccess = true
  restore : h.noRestore = true
  reset : h.noPartialReset = true
  physical : h.noPhysicalObservation = true
  follows : Follows h

/-- Two machines that differ in the lines two contexts of the same number stand at only by their registers. -/
structure Alike (F G : Five) (n : Nat) (u v : CSys) : Prop where
  ref : u.ref = v.ref
  uarch : u.uarch = v.uarch
  time : u.timeline = v.timeline
  ctl : ∀ c, ∃ j, Stands F n j (u.ctl c) ∧ Stands G n j (v.ctl c)

variable {F G : Five} {P Q : Code} {n : Nat} {hw : Hw} {decl : Decl}

theorem init_alike (LP : Lines F P n) (LQ : Lines G Q n) {dom : Ctx → Domain} {dur : Option (Nat × Nat)} :
    Alike F G n (codeInit P dom dur) (codeInit Q dom dur) :=
  ⟨rfl, rfl, rfl, fun c => ⟨0, ⟨LP.entry c, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩,
    ⟨LQ.entry c, fun _ => rfl, fun _ h => absurd h List.not_mem_nil, rfl⟩⟩⟩

theorem step_alike (H : Calm hw) (LP : Lines F P n) (LQ : Lines G Q n) (hl : P.instr (n + 11) = none) {u v u' : CSys}
    {e : Option CEv} (h : CStep P decl hw u e u') (A : Alike F G n u v) :
    ∃ v', CStep Q decl hw v e v' ∧ Alike F G n u' v' := by
  obtain ⟨s, cu, ua, tl⟩ := u
  obtain ⟨s', cv, ua', tl'⟩ := v
  obtain ⟨h1, h2, h3, hc⟩ := A
  cases h1
  cases h2
  cases h3
  have nospec : ¬ hw.stableHw = false := by rw [H.stable]; exact nofun
  cases h with
  | @act c i r l h1 h2 h3 h4 h5 h6 =>
    obtain ⟨j, hj, hk⟩ := hc c
    have hne : j ≠ 11 := by
      rintro rfl
      rw [hj.pc, hl] at h5
      cases h5
    have hd : ∀ i w x i' w' x', hw.dur i w x = hw.dur i' w' x' := fun _ _ _ _ _ _ => by rw [H.plain.dur]
    have ht : ∀ w i x w' i' x', hw.touch w i x = hw.touch w' i' x' := fun _ _ _ _ _ _ => by rw [H.plain.touch]
    obtain ⟨i₁, l₁, a1, a2, -, a4, a5⟩ := LP.does (hw := hw) (s := s) (c := c)
      (d := hw.dur i (ua (hw.timingCell (s.dom c))) (ctlView s (cu c) i)) (tl := s.clockTicks hw.isolated c)
      (hj.join (code := P)) hne
    have hi : i₁ = i := Option.some.inj (a1.symm.trans h5)
    subst hi
    obtain ⟨rfl, rfl⟩ := a5 _ _ h6
    obtain ⟨i₂, l₂, b1, b2, b3, b4, -⟩ := LQ.does (hw := hw) (s := s) (c := c)
      (d := hw.dur i₁ (ua (hw.timingCell (s.dom c))) (ctlView s (cu c) i₁)) (tl := s.clockTicks hw.isolated c)
      (hk.join (code := Q)) hne
    rw [hd i₁ _ _ i₂ (ua (hw.timingCell (s.dom c))) (ctlView s (cv c) i₂)] at b3 ⊢
    rw [ht _ i₁ _ (ua (hw.timingCell (s.dom c))) i₂ (touchOf s (cv c) l₂ i₂), a2, ← b2]
    refine ⟨_, .act h1 h2 h3 h4 b1 b3, rfl, rfl, rfl, fun c' => ?_⟩
    show ∃ j, Stands F n j (upd cu c l c') ∧ Stands G n j (upd cv c l₂ c')
    unfold upd
    split
    · exact ⟨_, a4, b4⟩
    · exact hc c'
  | @env r ctl' h1 h2 =>
    have hs : ctl' = cu ∧ afterOutside Q r cv = cv ∧ r ≠ .crash ∧ r ≠ .crashWarm := by
      have hr : r ≠ .crash ∧ r ≠ .crashWarm ∧ ∀ d, r ≠ .resetDev d := by
        refine ⟨?_, ?_, fun d => ?_⟩ <;> rintro rfl
        · exact h1.elim (fun h => by rw [H.crashes] at h; cases h) nospec
        · exact h1.1.elim (fun h => by rw [H.crashes] at h; cases h) nospec
        · exact Bool.noConfusion (H.reset.symm.trans h1.1)
      rw [h2.2 ⟨hr.1, hr.2.1⟩]
      cases r <;> first | exact ⟨rfl, rfl, hr.1, hr.2.1⟩ | exact absurd rfl hr.1 | exact absurd rfl hr.2.1 |
        exact absurd rfl (hr.2.2 _)
    obtain ⟨rfl, h3, h4, h5⟩ := hs
    exact ⟨_, .env h1 ⟨fun h => (h.elim h4 h5).elim, fun _ => h3.symm⟩, rfl, rfl, rfl, hc⟩
  | @spec c pc m w ds sc h1 h2 h3 h4 h5 h6 h7 =>
    rw [H.window] at h6
    cases Nat.le_zero.mp h6
    obtain ⟨j, hj, hk⟩ := hc c
    have hp : (cv c).pc = (cu c).pc := hk.pc.trans hj.pc.symm
    have hn : near j = true := by
      have h := hj.regs
      match j, h with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 10, _ | 11, _ => rfl
    rcases h7 with h7 | ⟨h7, -⟩
    · obtain ⟨rfl, rfl, h8⟩ := guess_alike H.follows LP LQ h7 rfl j hn (h5.trans hj.pc)
      exact ⟨_, .spec h1 h2 h3 h4 (h5.trans hp.symm) (Nat.zero_le _) (.inl (h8 (h5.trans hj.pc))), rfl, rfl, rfl, hc⟩
    · exact absurd h7 nospec
  | noise h1 => exact ⟨_, .noise h1, rfl, rfl, rfl, hc⟩
  | glitch _ h => exact (h.elim (fun h => by rw [H.cpu] at h; cases h) nospec).elim
  | undSet _ h => rw [H.access] at h; cases h
  | restore h => rw [H.restore] at h; cases h
  | clockJump h1 => exact ⟨_, .clockJump h1, rfl, rfl, rfl, hc⟩
  | undRegRead h => rw [H.access] at h; cases h
  | physObsCF h => rw [H.physical] at h; cases h
  | glitchPc _ h => exact (h.elim (fun h => by rw [H.cpu] at h; cases h) nospec).elim

/-- **Every run of the one is a run of the other, with the same events.** -/
theorem run_alike (H : Calm hw) (LP : Lines F P n) (LQ : Lines G Q n) (hl : P.instr (n + 11) = none) {u u' : CSys}
    {es : List (Option CEv)} (h : ReachesBy (CStep P decl hw) u es u') :
    ∀ {v : CSys}, Alike F G n u v → ∃ v', ReachesBy (CStep Q decl hw) v es v' := by
  induction h with
  | refl => exact fun _ => ⟨_, .refl _⟩
  | cons e h1 _ ih =>
    intro v A
    obtain ⟨v', h2, A'⟩ := step_alike H LP LQ hl h1 A
    obtain ⟨v'', h3⟩ := ih A'
    exact ⟨v'', .cons e h2 h3⟩

end Gabbro.Core.Lang.M0a.Twin
