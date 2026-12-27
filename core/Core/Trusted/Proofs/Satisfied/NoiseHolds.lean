module

public import Core.Trusted.Proofs.Satisfied.NoiseSeen
import Mathlib.Tactic.NormNum

/-!
  Two conjuncts of `NonVacuous` on S for the noisy release, in their wording there: the bound of a private answer and
  the bound of a guess speak of runs that exist and in which the observer learns something.
-/

@[expose] public section

namespace Gabbro.Core.Satisfied

open Gabbro.Core.Goal
open Gabbro.Core.S (LoneAct Lone Play)

variable {hw : S.SHw} {D : S.SDecl}

open Classical in
/-- The probability that the observer sees the thread end. -/
theorem noisy_prob (H : NoisyDecl D) {x : Nat} (hx : x < 2) :
    S.probSF (noisyImg D) noisyOs hw ((noisyPlay x).adv noisyOs hw) (fun h => ∃ a t, S.SObs.call 4 a t ∈
      S.observe (noisyImg D) hw 0 (S.traceOf noisyOs h)) 22 = if x = 0 then 6 / 8 else 2 / 8 := by
  have h := (noisy_fits (hw := hw) H hx).expected (fun h => if (∃ a t, S.SObs.call 4 a t ∈
    S.observe (noisyImg D) hw 0 (S.traceOf noisyOs h)) then 1 else 0) 11
  refine Eq.trans h ?_
  have hs : ∀ d, (if (∃ a t, S.SObs.call 4 a t ∈ S.observe (noisyImg D) hw 0
      (S.traceOf noisyOs ((noisyPlay x).hist noisyOs hw d 22))) then (1 : ℚ) else 0) =
      if (x + d) % 2 = 1 then 1 else 0 := fun d => if_congr (noisy_end H hx) rfl rfl
  show ((List.range 4).map fun d => (([1, 3, 1, 3].getD d 0 : ℕ) : ℚ) / (([1, 3, 1, 3].sum : ℕ) : ℚ) *
    (if (∃ a t, S.SObs.call 4 a t ∈ S.observe (noisyImg D) hw 0
      (S.traceOf noisyOs ((noisyPlay x).hist noisyOs hw d 22))) then (1 : ℚ) else 0)).sum = _
  simp only [hs]
  match x, hx with
  | 0, _ =>
    show (((1 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (0 + 0) % 2 = 1 then 1 else 0) +
      (((3 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (0 + 1) % 2 = 1 then 1 else 0) +
      (((1 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (0 + 2) % 2 = 1 then 1 else 0) +
      (((3 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (0 + 3) % 2 = 1 then 1 else 0) + 0)))) = _
    norm_num
  | 1, _ =>
    show (((1 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (1 + 0) % 2 = 1 then 1 else 0) +
      (((3 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (1 + 1) % 2 = 1 then 1 else 0) +
      (((1 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (1 + 2) % 2 = 1 then 1 else 0) +
      (((3 : ℕ) : ℚ) / ((8 : ℕ) : ℚ) * (if (1 + 3) % 2 = 1 then 1 else 0) + 0)))) = _
    norm_num

/-- The hardware of both witnesses. -/
theorem noisy_hw : ∃ hw, noisyModel.hwOkS noisyText hw := by
  obtain ⟨h, hc⟩ := Ref.Hw.CryptoOk_erfuellbar
  refine ⟨_, hwOkS_good hc noisyModel noisyText noisy_kept ?_⟩
  rw [noisy_image]
  intro i hi
  have hi' : i < noisyCode.length := by
    by_contra hn
    rw [show (noisyImg (noisyModel.sdeclOf noisyText)).code i = (noisyCode[i]?).map Prod.fst from rfl,
      List.getElem?_eq_none (Nat.not_lt.1 hn)] at hi
    cases hi
  exact Nat.lt_of_lt_of_le hi' (Nat.le_trans (by decide : 18 ≤ 2 ^ 5) (Nat.pow_le_pow_right Nat.two_pos (by omega)))

/-- Up to the private answer both runs are one. -/
theorem noisy_one : (noisyPlay 1).hist noisyOs hw 0 4 = (noisyPlay 0).hist noisyOs hw 0 4 := by
  refine List.map_congr_left fun i hi => ?_
  match i, List.mem_range.1 hi with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | i + 4, h => exact absurd h (Nat.not_lt.2 (Nat.le_add_left 4 i))

theorem noisy_apart (H : NoisyDecl D) : (noisyPlay 0).adv noisyOs hw ((noisyPlay 0).hist noisyOs hw 0 4) ≠
    (noisyPlay 1).adv noisyOs hw ((noisyPlay 0).hist noisyOs hw 0 4) := by
  intro h
  rw [(noisy_fits H Nat.two_pos).adv_before (by decide : 4 ≤ 10), ← noisy_one,
    (noisy_fits H Nat.one_lt_two).adv_before (by decide : 4 ≤ 10)] at h
  exact Nat.zero_ne_one (congrArg (fun c : S.SChoice => match c.1 with
    | some (.call _ _ _ r _) => r
    | _ => 0) h)

/-- The witness of the privacy of a question. -/
theorem noisy_private : ∃ p os hw q pr r ℓ, ∃ A A' : S.SAdversary, noisyModel.accepts p ∧ noisyModel.hwOkS p hw ∧
    S.OsOk (noisyModel.scontract p) os ∧
    (noisyModel.simage p).decl.privacy q = some (pr, r) ∧ (noisyModel.simage p).decl.random q = [] ∧
    S.ValidSF (noisyModel.simage p) os hw A ∧ S.OnceS (noisyModel.simage p) os hw A ∧
    S.ValidSF (noisyModel.simage p) os hw A' ∧ S.OnceS (noisyModel.simage p) os hw A' ∧
    (∃ j, S.AlikeSF (noisyModel.simage p) os hw ℓ (some (q, j)) A A') ∧
    S.AlikeSF (noisyModel.simage p) os hw ℓ none A A ∧ S.AlikeSF (noisyModel.simage p) os hw ℓ none A' A' ∧
    (∃ h, S.ReachedSF (noisyModel.simage p) os hw A h ∧ S.ReachedSF (noisyModel.simage p) os hw A' h ∧ A h ≠ A' h ∧
      S.beforeHwS h = h) ∧
    ∃ m, ∃ T : List S.SObs → Prop,
      S.probSF (noisyModel.simage p) os hw A (fun h => T (S.observe (noisyModel.simage p) hw ℓ (S.traceOf os h))) m ≠
        S.probSF (noisyModel.simage p) os hw A' (fun h => T (S.observe (noisyModel.simage p) hw ℓ (S.traceOf os h)))
          m := by
  obtain ⟨hw, hk⟩ := noisy_hw
  have H := noisy_decl
  have F0 := noisy_fits (hw := hw) H Nat.two_pos
  have F1 := noisy_fits (hw := hw) H Nat.one_lt_two
  refine ⟨noisyText, noisyOs, hw, 0, 3, 1, 0, (noisyPlay 0).adv noisyOs hw, (noisyPlay 1).adv noisyOs hw,
    noisy_accepted, hk, noisy_osOk, ?_⟩
  rw [noisy_image]
  refine ⟨noisy_bounds.1, H.random 0, F0.validSF, F0.once, F1.validSF, F1.once,
    ⟨0, noisy_alike H Nat.two_pos Nat.one_lt_two (.inr rfl)⟩, noisy_alike H Nat.two_pos Nat.two_pos (.inl rfl),
    noisy_alike H Nat.one_lt_two Nat.one_lt_two (.inl rfl),
    ⟨_, F0.reaches (d := 0) F0.zero 4, ?_, noisy_apart H, S.Play.beforeHw 0 4⟩, 22,
    fun o => ∃ a t, S.SObs.call 4 a t ∈ o, ?_⟩
  · rw [← noisy_one]
    exact F1.reaches (d := 0) F1.zero 4
  · rw [noisy_prob H Nat.two_pos, noisy_prob H Nat.one_lt_two]
    norm_num

/-- The witness of the bound of a guess. -/
theorem noisy_guessed : ∃ p os hw q pr r b, ∃ A : S.SAdversary, noisyModel.accepts p ∧ noisyModel.hwOkS p hw ∧
    S.OsOk (noisyModel.scontract p) os ∧
    (noisyModel.simage p).decl.guess q = some (pr, r, b) ∧ (noisyModel.simage p).decl.random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    S.ValidSF (noisyModel.simage p) os hw A ∧ S.OnceS (noisyModel.simage p) os hw A ∧
    S.AlikeSF (noisyModel.simage p) os hw 0 none A A ∧
    (∃ h, S.ReachedSF (noisyModel.simage p) os hw A h ∧
      (Ref.answerAt q 0 (S.answeredS (noisyModel.simage p) (S.beforeHwS h))).isSome ∧
      (Ref.answersFrom q 0 (S.answeredS (noisyModel.simage p) (S.beforeHwS h))).length ≤ b) ∧
    ∃ h h' a a', S.ReachedSF (noisyModel.simage p) os hw A h ∧ S.ReachedSF (noisyModel.simage p) os hw A h' ∧
      h.length = h'.length ∧
      Ref.answerAt q 0 (S.answeredS (noisyModel.simage p) (S.beforeHwS h)) = some a ∧
      Ref.answerAt q 0 (S.answeredS (noisyModel.simage p) (S.beforeHwS h')) = some a' ∧
      a ≠ a' ∧ S.answersButS (noisyModel.simage p) os q (S.beforeHwS h) =
        S.answersButS (noisyModel.simage p) os q (S.beforeHwS h') ∧
      S.observe (noisyModel.simage p) hw 0 (S.traceOf os (S.beforeHwS h)) ≠
        S.observe (noisyModel.simage p) hw 0 (S.traceOf os (S.beforeHwS h')) := by
  obtain ⟨hw, hk⟩ := noisy_hw
  have H := noisy_decl
  have F0 := noisy_fits (hw := hw) H Nat.two_pos
  have hd1 : Ref.Drawable (some (noisyPlay 0).ws) 1 := by
    rintro _ ⟨⟩
    exact ⟨(Nat.one_lt_succ_succ 2 : 1 < 4), (Nat.succ_pos 2 : 0 < 3)⟩
  refine ⟨noisyText, noisyOs, hw, 1, 1, 2, 2, (noisyPlay 0).adv noisyOs hw, noisy_accepted, hk, noisy_osOk, ?_⟩
  rw [noisy_image]
  refine ⟨noisy_bounds.2, ?_, Nat.two_pos, Nat.one_lt_two, F0.validSF, F0.once,
    noisy_alike H Nat.two_pos Nat.two_pos (.inl rfl), ⟨_, F0.reaches (d := 0) F0.zero 22, ?_, ?_⟩,
    _, _, 0, 1, F0.reaches (d := 0) F0.zero 22, F0.reaches hd1 22, ?_, ?_, ?_, Nat.zero_ne_one, ?_, ?_⟩
  · rw [show (noisyImg (noisyModel.sdeclOf noisyText)).decl.random 1 = _ from H.random 1]
    exact List.cons_ne_nil _ _
  · rw [S.Play.beforeHw]
    rfl
  · rw [S.Play.beforeHw]
    exact Nat.le_of_ble_eq_true rfl
  · rw [S.Play.hist_length, S.Play.hist_length]
  · rw [S.Play.beforeHw]
    rfl
  · rw [S.Play.beforeHw]
    rfl
  · rw [S.Play.beforeHw, S.Play.beforeHw, S.answersButS, S.answersButS, F0.trace, F0.trace]
    exact Eq.trans (b := [(0, 0, 0)]) rfl rfl
  · rw [S.Play.beforeHw, S.Play.beforeHw]
    intro h
    have h1 := (noisy_end (hw := hw) H (x := 0) (d := 1) Nat.two_pos).2 rfl
    rw [← h] at h1
    exact absurd ((noisy_end H Nat.two_pos).1 h1) (by decide)

end Gabbro.Core.Satisfied
