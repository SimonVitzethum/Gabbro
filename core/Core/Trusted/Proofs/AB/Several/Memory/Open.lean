module

public import Core.Trusted.Proofs.AB.Several.Memory.Lent
public import Core.Trusted.Proofs.Ref.RaceSteps

/-
  A word an outside party can write stays open until its cell ends (`Open.step`), and what the party does right after an
  access of the program is ordered with nothing the access did (`unordered`): the two race.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {decl : Decl} {hw : Hw} {s : State} {st : Step} {outside : Ctx → Bool} {l : Nat} {run : Run} {i j : Nat}

/-- The steps the run of A lets the outside make: accesses, cells of a party's own, handles it shares, and answers to
    the contexts. -/
def _root_.Gabbro.Core.Ref.Step.Lends : Step → Prop
  | .access .. | .alloc .. | .share .. | .recv .. => True
  | _ => False

/-- An outside party loses no handle by the steps of the others and by its own. -/
theorem outside_keeps (ht : st.tracked = true) (h : outside st.ctx = false ∨ st.Lends) {d : Ctx} {cap : Cap}
    (hd : outside d = true) (hh : cap ∈ s.held d) : cap ∈ (st.apply s).held d := by
  have hne : outside st.ctx = false → d ≠ st.ctx := fun h1 h2 => by rw [← h2, hd] at h1; cases h1
  cases st with
  | alloc c b m lb k p t ly ex shp =>
    show cap ∈ (if d = c then _ else s.held d)
    split
    · rename_i hc
      exact List.mem_cons_of_mem _ (hc ▸ hh)
    · exact hh
  | free c v t shp =>
    show cap ∈ (if d = c then _ else s.held d)
    rw [if_neg (show ¬ d = c from hne (h.resolve_right id))]
    exact hh
  | endCtx c shp =>
    show cap ∈ (if d = c then [] else s.held d)
    rw [if_neg (show ¬ d = c from hne (h.resolve_right id))]
    exact hh
  | grant c d' v a shp =>
    show cap ∈ (if d = d' then s.given c d' v else if d = c then _ else s.held d)
    rw [if_neg (show ¬ d = c from hne (h.resolve_right id))]
    split
    · rename_i hc
      exact mem_given.mpr (.inr (hc ▸ hh))
    · exact hh
  | share c d' v shp =>
    show cap ∈ (if d = d' then s.given c d' v else s.held d)
    split
    · rename_i hc
      exact mem_given.mpr (.inr (hc ▸ hh))
    · exact hh
  | access | lockWait | lockAcquire | lockRelease | spawn | spawnFail | join | tick | touch | allocFail | send |
    ask | recv | clause | mark | require => exact hh
  | _ => cases ht

/-- An open word stays open: no step frees a cell an outside party holds. -/
theorem Open.step (O : Open decl hw s l) (ht : st.tracked = true) (h : decl.outside st.ctx = false ∨ st.Lends)
    (h1 : memorySafeAt s st) (h4 : ∀ c v d shp, st = .free c v d shp → ∀ c' cap, decl.outside c' = true →
      cap ∈ s.held c' → cap.loc = v.loc → cap.gen ≠ v.gen) (hv : s.revoked = []) :
    Open decl hw (st.apply s) l := by
  obtain ⟨d, cap, cell, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := O
  have hc : (st.apply s).cells cap.loc = some cell := by
    cases st with
    | alloc c b m lb k p t ly ex shp =>
      refine Eq.trans (if_neg fun h2 => ?_) g4
      rw [h1.2.1 cell (by rw [← h2]; exact g4)] at g5
      cases g5
    | free c v t shp =>
      refine Eq.trans (if_neg fun h2 => ?_) g4
      refine h4 _ _ _ _ rfl d cap g1 g2 h2 ?_
      rcases h1 with ⟨⟨-, c₁, h5, -, h6⟩, -⟩ | ⟨-, h5, -⟩
      · rw [h2] at g4
        cases g4.symm.trans h5
        exact g6.trans h6.symm
      · rw [hv] at h5; cases h5
    | access | lockWait | lockAcquire | lockRelease | spawn | spawnFail | join | tick | touch | allocFail | endCtx |
      grant | share | send | ask | recv | clause | mark | require => exact g4
    | _ => cases ht
  have hr : (st.apply s).revoked = s.revoked := by cases st <;> first | rfl | cases ht
  exact ⟨d, cap, cell, g1, outside_keeps ht h g1 g2, g3, hc, g5, g6, g7, g8, g9, by rw [hr]; exact g10⟩

/-- The step orders nothing after it but what its own context does: an access that releases nothing, a tick, a touch. -/
def _root_.Gabbro.Core.Ref.Step.Mute : Step → Prop
  | .access _ _ ev _ _ => ev.order.releases = false ∧ ev.order ≠ .beforeDevice
  | .tick .. | .touch .. => True
  | _ => False

/-- No synchronisation leads from a mute step to an access. -/
theorem mute_sync {s : Step} (hi : run[i]? = some s) (hs : s.Mute) {d : Ctx} {v : Cap} {ev : Event} {a : Option Msg}
    {t : Nat} (hj : run[j]? = some (.access d v ev a t)) : ¬ stepSync run i j := by
  have no : ∀ {s' : Step}, run[i]? = some s' → ¬ s'.Mute → False := fun h1 h2 => by
    cases hi.symm.trans h1
    exact h2 hs
  have nj : ∀ {s' : Step}, run[j]? = some s' → s' = .access d v ev a t := fun h => Option.some.inj (h.symm.trans hj)
  rintro ⟨-, h⟩
  rcases h with ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨-, h1 | h1⟩ | ⟨h1 | h1, -⟩ |
    ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1, -, -, h2, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h0, -, -, -, -, -, -, -, -, -, ⟨rfl, h2⟩ | ⟨-, h1⟩, -⟩
  case inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    refine no h1 fun h => ?_
    rw [show _ = false from h.1] at h2
    cases h2
  case inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    exact no h0 fun h => h.2 h2
  all_goals first | exact no h1 id | (have h3 := nj h1; cases h3)

/-- An access of a context and the next step of another context are not ordered where only the pace of the first lies
    between. -/
theorem unordered {c d : Ctx} (hcd : c ≠ d) {v : Cap} {ev : Event} {a : Option Msg} {t : Nat}
    (hj : run[j]? = some (.access d v ev a t))
    (hm : ∀ k, i ≤ k → k < j → ∃ s, run[k]? = some s ∧ s.Mute ∧ s.ctx = c) : ¬ StepHb run i j := by
  suffices h : ∀ k j', StepHb run k j' → i ≤ k → j' ≠ j from fun h1 => h i j h1 (Nat.le_refl i) rfl
  intro k j' h
  induction h with
  | @po k j' _ _ h1 h2 h3 h4 =>
    rintro h5 rfl
    obtain ⟨s, h6, -, h7⟩ := hm k h5 h1
    cases h2.symm.trans h6
    cases h3.symm.trans hj
    exact hcd (h7.symm.trans h4)
  | @sync k j' h1 =>
    rintro h5 rfl
    obtain ⟨s, h6, h7, -⟩ := hm k h5 h1.1
    exact mute_sync h6 h7 hj h1
  | trans h1 _ _ ih => exact fun h3 => ih (Nat.le_trans h3 (Nat.le_of_lt (stepHb_lt h1)))

end Gabbro.Core.Axiomatic
