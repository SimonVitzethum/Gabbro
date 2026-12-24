module

public import Core.Trusted.Proofs.AB.Agree.Erasure
public import Core.Trusted.Proofs.AB.Run.Read.BypassRead
public import Core.Trusted.Proofs.AB.Agree.Crash

/-
  Hardware steps in happens-before and the value transfer of non-drain steps, split out of
  `Crash2` for size.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


theorem ctx_of_ofHw {r : Step} (h : r.ofHw = true) : r.ctx = 0 := by
  cases r <;> first | rfl | cases h

/-- In A a step of the hardware other than a crash happens after a step only across a crash between them:
    it is in no program order, and only a crash, or a spawn of context `0` (which confinement forbids),
    synchronises with it. -/
theorem stepHb_to_hw {run : Run} (hsp : ∀ (i : Nat) (c : Ctx) (d : Domain), run[i]? ≠ some (Step.spawn c 0 d))
    {u p : Nat}
    (h : StepHb run u p) : ∀ {r : Step}, run[p]? = some r → r.ofHw = true → r ≠ .crash → r ≠ .crashWarm →
      (∀ l, r ≠ .drainDev l) → (∀ c via ev val, r ≠ .drainDevTo c via ev val) →
      ∃ k, u ≤ k ∧ k < p ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
  induction h with
  | po _ _ hb _ _ hbf =>
    intro r hr hhw _ _ _ _
    rw [hb] at hr
    cases hr
    rw [hbf] at hhw
    cases hhw
  | @sync i j hs =>
    intro r hr hhw hnc hncw hnd hndTo
    obtain ⟨hij, hd⟩ := hs
    rcases hd with ⟨c, c', l, rk, hI, hJ, _⟩ | ⟨c, c', d, s, hI, hJ, hs⟩ | ⟨c, c', _shp, hI, hJ, _⟩ | ⟨_, hJ⟩ |
      ⟨hI, _⟩ | ⟨c, q, m, hI, hJ, _⟩ | ⟨c, cap, d, shp, b, sz, a, asz, hI, hJ, _⟩ | ⟨c, c', l, hI, hJ⟩ |
      ⟨c1, v1, e1, a1, d1, c2, v2, e2, a2, d2, hI, hJ, _⟩ | ⟨c, c', s, _shp, hJ, _, _, _⟩ | ⟨c, c', c'', _shp, hI, hJ, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨_, _, _, _, _, _, _, hJ, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hJ, _, _, _⟩ | ⟨c, v, e, l, hI, hJ, hloc, hlatest, hnodrain, hnoc⟩ | ⟨c, v, e, val, hI, hJ, _⟩ |
      ⟨_, _, _, _, _, _, hJ, _⟩ | ⟨_, _, _, _, _, _, _, hJ, _, hw⟩ | ⟨_, _, _, _, _, _, hJ, _, hw⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hJ, _, _, _, _, _, _, _, _, _, ⟨rfl, _⟩ | ⟨_, hJ'⟩⟩
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr
      cases hr
      have h0 := ctx_of_ofHw hhw
      rw [hs] at h0
      subst h0
      exact absurd hI (hsp i c d)
    · rw [hJ] at hr; cases hr; cases hhw
    · rcases hJ with hJ | hJ
      · rw [hJ] at hr; cases hr; exact absurd rfl hnc
      · rw [hJ] at hr; cases hr; exact absurd rfl hncw
    · exact ⟨i, Nat.le_refl _, hij, hI⟩
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hr] at hJ
      cases r <;> first | (cases hJ; done) | (cases hhw; done)
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; exact absurd rfl (hnd _)
    · rw [hJ] at hr; cases hr; exact absurd rfl (hndTo c v e val)
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ] at hr; cases hr; cases hhw.symm.trans hw
    · rw [hJ] at hr; cases hr; cases hhw.symm.trans hw
    · rw [hJ] at hr; cases hr; cases hhw
    · rw [hJ'] at hr; cases hr; cases hhw
  | trans h1 _ _ ih2 =>
    intro r hr hhw hnc hncw hnd hndTo
    obtain ⟨k, hk1, hk2, hk3⟩ := ih2 hr hhw hnc hncw hnd hndTo
    exact ⟨k, Nat.le_trans (Nat.le_of_lt (stepHb_lt h1)) hk1, hk2, hk3⟩

/-- The value of a step of A that is not a drain is the value of its reading in B. -/
theorem value_AB {dom : Ctx → Domain} {run : Run} {u l v : Nat} {r : Step} (hr : run[u]? = some r)
    (hnd : ∀ l', r ≠ Step.drainDev l') (hnrd : ∀ d, r ≠ Step.resetDev d)
    (hndTo : ∀ c via ev val, r ≠ Step.drainDevTo c via ev val)
    (h : Step.updateValue ((State.empty dom dR).after (run.take u)) l r v) :
    (readX dom dR ua run).UpdateValue u l v := by
  have hev := ev_of_run (ua := ua) (dR := dR) (dom := dom) hr
  unfold Execution.UpdateValue
  cases r with
  | access c via ev a d =>
    exact Or.inl ⟨_, _, _, _, hev, h⟩
  | alloc c base size label kind purpose dur layout exec shp =>
    exact Or.inr (Or.inl ⟨Or.inl ⟨c, base, size, _, _, label, _, purpose, dur, layout, shp, hev⟩, h⟩)
  | erase c via =>
    exact Or.inr (Or.inl ⟨Or.inr ⟨c, toHandle via, hev⟩, h⟩)
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    obtain ⟨hl1, hl2, hl3⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨c, base, size, _, _, label, _, purpose, dur, layout, shp, content,
      hev, hl1, hl2, hl3⟩))
  | fault l' v' =>
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l', hev⟩))))
  | drainDevTo c via ev val =>
    exact (hndTo c via ev val rfl).elim
  | undWrite l' v' =>
    subst h
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l', v', hev, rfl⟩))))))
  | drainDev l' =>
    exact (hnd l' rfl).elim
  | resetDev d =>
    exact (hnrd d rfl).elim
  | _ => cases h

end Gabbro.Core.AB
