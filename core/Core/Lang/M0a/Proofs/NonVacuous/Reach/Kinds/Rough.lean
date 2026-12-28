module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Fit
public import Core.Lang.M0a.Proofs.NonVacuous.Full

/-
  The kinds of steps of A that occur in runs of accepted texts, on hardware that crashes and shares its timing cells:
  no row an accepted text selects rules that out.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The hardware crashes, and the outside shares every timing cell. -/
def roughHw (h : Hw) : Hw := { h with crashes := true, outsideTouches := fun _ => true }

/-- A row of a kind an accepted text selects says nothing of crashes and of who shares a timing cell. -/
theorem holds_rough {h : Hw} {i : Nat} (hk : rowKinds.contains (i % 32) = true) (hh : (catalogue i).holds h) :
    (catalogue i).holds (roughHw h) := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hh ⊢
  generalize i % 32 = k at hlt hk hh ⊢
  match k, hlt with
  | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 8, _ | 10, _ | 11, _ | 12, _ | 14, _ | 15, _ | 16, _ | 17, _ | 20, _ | 23, _
  | 28, _ => cases hk
  | 13, _ | 22, _ | 24, _ =>
    have hh : Row.holds (if i / 32 = 1 then _ else _) _ := hh
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hh ⊢
      exact hh
    · rw [if_neg ha] at hh ⊢
      exact hh
  | 0, _ | 3, _ | 7, _ | 9, _ | 18, _ | 19, _ | 21, _ | 25, _ | 26, _ | 27, _ | 29, _ | 30, _ | 31, _ => exact hh
  | n + 32, h => omega

/-- **Hardware that crashes and shares its timing cells admits the rows of every accepted text.** -/
theorem accepted_rough {p : String} (h : stage.accepts p) : ∃ hw, stage.rowsHold p hw ∧ hw.crashes = true ∧
    (∀ cell, hw.outsideTouches cell = true) ∧ hw.dmaCoherent = true ∧ hw.pageWords = 512 := by
  obtain ⟨h', hr, H⟩ := accepted_calm h
  refine ⟨roughHw h', ⟨fun i hi => holds_rough ?_ (hr.1 i hi), hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2⟩,
    rfl, fun _ => rfl, H.dma, H.page⟩
  cases hk : rowKinds.contains (i % 32)
  · exact accepted_other h hk ⟨i, hi, rfl⟩
  · rfl

/-- A step of the kind of `e` occurs in a run of an accepted text on A. -/
def KindSeen (e : CEv) : Prop :=
  ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧ ∃ s t e', Reaches (stage.step p h) (stage.init p) s ∧
    stage.step p h s (some e') t ∧ e'.ctorIdx = e.ctorIdx

/-- A step the start allows. -/
theorem kind_start {e e' : CEv} {h : Hw} {t : CSys} (hr : stage.rowsHold Prog.asker.text h)
    (hs : stage.step Prog.asker.text h (stage.init Prog.asker.text) (some e') t) (he : e'.ctorIdx = e.ctorIdx) :
    KindSeen e := ⟨_, h, Prog.asker_ok.accepts, hr, _, t, e', .refl _, hs, he⟩

/-- **Every kind of step an accepted text may meet on A occurs in a run of one.** -/
theorem kinds_seen : ∀ e : CEv, (∀ c pc r v cap, e ≠ .glitch c pc r v cap) →
    (∀ c pc r v cap npc, e ≠ .undSet c pc r v cap npc) → (∀ c g v, e ≠ .undRegRead c g v) →
    (∀ c pc nxt, e ≠ .physObsCF c pc nxt) → (∀ snap, e ≠ .restore snap) → (∀ c d, e ≠ .clockJump c d) →
    (∀ c pc r v cap npc, e ≠ .glitchPc c pc r v cap npc) →
    ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧ ∃ s t e', Reaches (stage.step p h) (stage.init p) s ∧
      stage.step p h s (some e') t ∧ e'.ctorIdx = e.ctorIdx := by
  intro e h1 h2 h3 h4 h5 h6 h7
  have ha := Prog.asker_ok.accepts
  have hi : (stage.decl Prog.asker.text).outside 0 = false := Prog.asker_ok.1.home_inside
  obtain ⟨h, hr, hc, ht, -, -⟩ := accepted_rough ha
  cases e with
  | act =>
    obtain ⟨es, w, sh, v, d, cell, x, rd, u, -, h8, h9, -⟩ := ending_run ha hr
    exact ⟨_, h, ha, hr, w, u, _, reaches_of_by h9, h8, rfl⟩
  | env =>
    exact kind_start hr (.env (r := .writeBack 0) (.inl hc)
      ⟨fun h => h.elim (fun h => nomatch h) (fun h => nomatch h), fun _ => rfl⟩) rfl
  | spec =>
    exact kind_start hr (.spec (c := 0) (fun hf => absurd (hf 0 rfl hi) Bool.false_ne_true) hi rfl rfl rfl
      (Nat.zero_le _) (.inl .stop)) rfl
  | noise => exact kind_start hr (.noise (cell := 0) (w := 0) (.inl (ht 0))) rfl
  | glitch => exact absurd rfl (h1 _ _ _ _ _)
  | undSet => exact absurd rfl (h2 _ _ _ _ _ _)
  | undRegRead => exact absurd rfl (h3 _ _ _)
  | physObsCF => exact absurd rfl (h4 _ _ _)
  | restore => exact absurd rfl (h5 _)
  | clockJump => exact absurd rfl (h6 _ _)
  | glitchPc => exact absurd rfl (h7 _ _ _ _ _ _)

end Gabbro.Core.Lang.M0a
