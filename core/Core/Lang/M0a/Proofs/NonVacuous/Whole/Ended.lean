module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Script
public import Core.Lang.M0a.Proofs.NonVacuous.Hard.S2
public import Core.Lang.M0a.Proofs.Goal.Assembly
public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Ended
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.Cast.Order.Ring

/-
  The accepted program that says of itself that it ends and in how many steps, on machine S: its first thread executes
  its first instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The instruction loads a number the processor can encode. -/
def loadsNumber : S.SInstr → Bool
  | .movRI r v => (S.SInstr.movRI r v).encodable
  | _ => false

/-- The image of `Prog.ender` begins with a number. -/
theorem ender_begins : ∃ r v, (stage.simage Prog.ender.text).code 0 = some (.movRI r v) ∧
    (S.SInstr.movRI r v).encodable = true := by
  rw [Prog.ender_ok.code_at]
  have h : ((Prog.ender.code.fullImage[0]?).map Prod.fst).elim false loadsNumber = true := rfl
  cases hi : (Prog.ender.code.fullImage[0]?).map Prod.fst with
  | none => rw [hi] at h; cases h
  | some i =>
    rw [hi] at h
    cases i <;> first | exact ⟨_, _, rfl, h⟩ | cases h

/-- An image without a further entry starts its first context at its beginning. -/
theorem starts_alone {t : String} (h : entriesOfText t = []) : (stage.simage t).decl.ctxOf (0, 0) = some 0 := by
  show srules.ctxOf t (familiesOfText t) (0, 0) = _
  rw [S.Rules.ctxOf, List.map_eq_nil_iff.mp h]
  rfl

/-- The adversary that lets a program take its first step, a number, on S. -/
theorem first_moves {t : String} (ha : accepts t = true) (hn : entriesOfText t = []) (h0 :
    ∃ r v, (stage.simage t).code 0 = some (.movRI r v) ∧ (S.SInstr.movRI r v).encodable = true) : ∃ os hw, ∃ A :
        S.SAdversary, stage.hwOkS t hw ∧
    S.OsOk (stage.scontract t) os ∧ S.ValidSF (stage.simage t) os hw A ∧
    S.OnceS (stage.simage t) os hw A ∧
    (∀ h, S.ReachedSF (stage.simage t) os hw A h →
      S.InEnvelope (stage.simage t) (S.traceOf os h)) ∧
    ∃ h, S.ReachedSF (stage.simage t) os hw A h ∧
      S.stepsOfS (stage.simage t) os 0 (S.beforeHwS h) = 1 ∧
      ∀ X : List S.SChoice → ℚ, S.expSF (stage.simage t) os hw A X 1 = X h := by
  obtain ⟨r, v, h0, he⟩ := h0
  have ho : stage.hwOkS t (openHw t) := open_ok ha
  have hl : (openHw t).bufLimit = some 7 := rfl
  generalize openHw t = hw at ho hl
  have hs := (on_start (textHost t)).ran (os := textHost t) (hw := hw) hl h0 he
    (.movRI _ _) rfl rfl
  generalize putT _ _ = s at hs
  have F : Scripted (stage.simage t) (textHost t) hw (once₁ s) := by
    refine ⟨fun n => mute_undrawn fun k m args r ps h => ?_, fun n => ?_⟩
    · match n with
      | 0 | _ + 1 => cases h
    · match n with
      | 0 => exact .inr ⟨_, rfl, hs⟩
      | n + 1 =>
        refine .inl ⟨rfl, ?_⟩
        rw [last_played]
        cases n <;> rfl
  have ev : ∀ {n : Nat} {q : S.SState × S.SEv}, q ∈ S.traceOf (textHost t) (played₁ (once₁ s) n) →
      q.2 = .exec 0 0 := fun h => by
    obtain ⟨j, hj⟩ := trace_played h
    match j with
    | 0 => exact (Option.some.inj hj).symm
    | _ + 1 => cases hj
  refine ⟨textHost t, hw, scriptOf (once₁ s), ho, host_ok stage t, F.valid fun n =>
      ⟨fun _ _ _ _ _ h => (nomatch ev (List.mem_of_getElem? h)),
        fun _ _ _ _ h => (nomatch ev (List.mem_of_getElem? h))⟩,
    F.once, fun h hr k pt _ => ?_, played₁ (once₁ s) 1, F.reaches 1, ?_, fun X => F.exp X 1 0⟩
  · rw [F.reached hr, unfaulted fun q hq a v e => by rw [ev hq] at e; cases e]
    exact Nat.zero_le _
  · show ([0].filter fun _ => (stage.simage t).decl.ctxOf (0, 0) == some 0).length = 1
    rw [starts_alone hn]
    rfl

/-- What is needed of a text to say so: it is accepted, starts one context with a number, and keeps its word. -/
structure KeepsWord (t : String) : Prop where
  accepted : accepts t = true
  alone : entriesOfText t = []
  begins : ∃ r v, (stage.simage t).code 0 = some (.movRI r v) ∧ (S.SInstr.movRI r v).encodable = true
  ends : (stage.simage t).decl.terminates 0 = true
  steps : ∃ b, (stage.simage t).decl.expected 0 = some b
  keeps : ∀ os hw, S.OsOk (stage.scontract t) os → stage.hwOkS t hw → S.ProbGuaranteesS (stage.simage t) os hw

/-- The image says of ends what the text says. -/
theorem image_ends {t : String} (h : (Decl.ofText t).terminates 0 = true) :
    (stage.simage t).decl.terminates 0 = true := (congrFun (simage_terminates stage t) 0).trans h

theorem image_steps {t : String} (h : ∃ b, (Decl.ofText t).expected 0 = some b) :
    ∃ b, (stage.simage t).decl.expected 0 = some b := by
  rw [congrFun (simage_expected stage t) 0]
  exact h

theorem Prog.Lone.keepsWord {p : Prog} (hp : p.Lone) (h1 : p.code.latched = [])
    (hw : p.main.whileless = true) (hm : p.most < wordBound)
    (h0 : ∃ r v, (stage.simage p.text).code 0 = some (.movRI r v) ∧ (S.SInstr.movRI r v).encodable = true) :
    KeepsWord p.text :=
  have h4 := hp.noEntry
  have h5 := image_ends (Prog.says_end (Prog.ending h1))
  have h6 := image_steps (Prog.says_steps (Prog.expecting h1 hw hm))
  have h7 : ∀ os hw, S.OsOk (stage.scontract p.text) os → stage.hwOkS p.text hw →
    S.ProbGuaranteesS (stage.simage p.text) os hw := fun _ _ => hp.1.probGuaranteesS stage stage_srules stage_ownMemory
  have h8 : accepts p.text = true := hp.accepts
  ⟨h8, h4, h0, h5, h6, h7⟩

theorem word_kept : ∃ t, KeepsWord t :=
  ⟨_, Prog.ender_ok.keepsWord rfl rfl (Nat.le_of_ble_eq_true rfl) ender_begins⟩

/-- **On S an accepted program that says it ends does.** -/
theorem open_endsS : ∃ p os hw c, ∃ A : S.SAdversary, stage.accepts p ∧ stage.hwOkS p hw ∧
    S.OsOk (stage.scontract p) os ∧ (stage.simage p).decl.terminates c = true ∧ S.ValidSF (stage.simage p) os hw A ∧
    S.OnceS (stage.simage p) os hw A ∧
    ∃ h, S.ReachedSF (stage.simage p) os hw A h ∧ 0 < S.stepsOfS (stage.simage p) os c (S.beforeHwS h) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ m, S.probSF (stage.simage p) os hw A
      (fun hh => S.WithoutEndS (stage.simage p) os hw c n (S.beforeHwS hh)) m ≤ ε) := by
  obtain ⟨t, E⟩ := word_kept
  obtain ⟨os, hw, A, ho, hos, h1, h2, h3, h, h4, h5, -⟩ := first_moves E.accepted E.alone E.begins
  exact ⟨t, os, hw, 0, A, E.accepted, ho, hos, E.ends, h1, h2, h, h4, by rw [h5]; exact Nat.one_pos,
    ((E.keeps os hw hos ho).2 A h1 h2 h3).2.1 0 E.ends⟩

/-- **On S an accepted program that says how many steps it takes takes some, and no more than it says.** -/
theorem open_stepsS : ∃ p os hw c b, ∃ A : S.SAdversary, stage.accepts p ∧ stage.hwOkS p hw ∧
    S.OsOk (stage.scontract p) os ∧ (stage.simage p).decl.expected c = some b ∧ S.ValidSF (stage.simage p) os hw A ∧
    S.OnceS (stage.simage p) os hw A ∧
    ∃ h, S.ReachedSF (stage.simage p) os hw A h ∧ 0 < S.stepsOfS (stage.simage p) os c (S.beforeHwS h) ∧
    ∃ m, 0 < S.expSF (stage.simage p) os hw A (fun hh => (S.stepsOfS (stage.simage p) os c (S.beforeHwS hh) : ℚ)) m ∧
      S.expSF (stage.simage p) os hw A (fun hh => (S.stepsOfS (stage.simage p) os c (S.beforeHwS hh) : ℚ)) m ≤ b := by
  obtain ⟨t, E⟩ := word_kept
  obtain ⟨b, he⟩ := E.steps
  obtain ⟨os, hw, A, ho, hos, h1, h2, h3, h, h4, h5, h6⟩ := first_moves E.accepted E.alone E.begins
  refine ⟨t, os, hw, 0, b, A, E.accepted, ho, hos, he, h1, h2, h, h4, by rw [h5]; exact Nat.one_pos, 1, ?_,
    ((E.keeps os hw hos ho).2 A h1 h2 h3).2.2.1 0 b he 1⟩
  rw [h6, h5]
  exact Nat.cast_pos.mpr Nat.one_pos

end Gabbro.Core.Lang.M0a
