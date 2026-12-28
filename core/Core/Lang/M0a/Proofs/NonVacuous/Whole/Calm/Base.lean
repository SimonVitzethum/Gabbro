module

public import Core.Lang.M0a.Proofs.NonVacuous.Full
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Loop

/-
  The legs of the code of an image on S that compare runs or follow runs without end, for texts that select every row an
  accepted one of their shape must, on hardware on which these rows hold (`Broken`). The small text that only spins
  breaks four of them there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- Leg `j` of the list of an image on S fails for a text the checker refuses, although it selects what the goal asks of
    an accepted one. -/
def Broken (j : Nat) : Prop := ∃ p os hw, ¬ stage.accepts p ∧ WellFormedText p ∧ (j ≠ 11 → Selects stage p) ∧
  stage.hwOkS p hw ∧ (j ≠ 12 → hw.faults = false) ∧ S.OsOk (stage.scontract p) os ∧
  ¬ (sImageList (stage.simage p) os hw).getD j True

/-- Hardware on which the rows of the text `p` hold, with room for eight stores in a buffer; `f` says whether faults of
    memory happen on it. -/
noncomputable def calmHw (p : String) (f : Bool) : S.SHw :=
  { goodSHw keyedHw p with bufLimit := some 7, faults := f }

theorem calm_own (p : String) (f : Bool) : OwnHw (calmHw p f) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {ds : List DeclLine} {p : String}

/-- An image has no instruction behind its code. -/
theorem code_short (M : CodeModel) {n : Nat} (hl : (M.srules.code p).length ≤ n) (i : Nat)
    (h : ((M.simage p).code i).isSome) : i < n := by
  obtain ⟨x, h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.mp h
  exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 hl

theorem calm_ok (H : HeadIs ds p) (h : rowsOk ds = true) (hl : (stage.srules.code p).length ≤ 2 ^ 32) (f : Bool)
    (hf : f = true → ((rowsIn ds).all fun i => i % 32 != 3) = true) : stage.hwOkS p (calmHw p f) := by
  have hc := code_short stage hl
  have r : ∀ i ∈ rowsOfText p, (catalogue i).holds
      { goodHw keyedHw false (fun _ => 0) (fun _ => 0) with faults := f } := fun i hi => by
    have hi' := goodHw_row keyedHw_ok false (fun _ => 0) (fun _ => 0) (H.kept h i hi).1
    match f, hf with
    | false, _ => exact hi'
    | true, hf => exact holds_faults true (bne_iff_ne.mp (List.all_eq_true.mp (hf rfl) i (H.rows ▸ hi))) hi'
  refine ⟨_, r, ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl, (contractOf_page p).symm,
    nofun, id, nofun, fun i => Nat.mod_lt _ (Nat.two_pow_pos 32),
    fun i j hi hj hij => ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩,
    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ⟨7, rfl⟩, fun c => ?_, rfl, fun _ _ => rfl⟩
  · show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (hc i hi), Nat.mod_eq_of_lt (hc j hj)]
    exact hij
  · refine decide_eq_true_iff.trans ⟨fun h => ⟨_, h, Nat.mul_mod_right 32 c, Nat.mul_div_right c (Nat.succ_pos 31)⟩, ?_⟩
    rintro ⟨i, hi, h0, rfl⟩
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0)]

/-- A leg that fails for the image shows that its text is refused. -/
theorem Broken.of_not {j : Nat} {f : Bool} (hw : WellFormedText p) (H : HeadIs ds p) (h : rowsOk ds = true)
    (hl : (stage.srules.code p).length ≤ 2 ^ 32)
    (hf : f = true → j = 12 ∧ ((rowsIn ds).all fun i => i % 32 != 3) = true)
    (hn : ¬ (sImageList (stage.simage p) (textHost p) (calmHw p f)).getD j True) : Broken j := by
  have hk := calm_ok H h hl f fun e => (hf e).2
  have M := goal_machineS stage (fun _ => rfl) stage_srules stage_ownMemory stage_lockMemory
    (goal_system stage (fun _ => rfl) stage_srules stage_ownMemory)
  have hq : j ≠ 12 → f = false := fun hj => by
    cases f with
    | false => rfl
    | true => exact (hj (hf rfl).1).elim
  exact ⟨p, textHost p, calmHw p f, fun ha => hn (whole_list ((M.1 p ha).2 _ hk) hk (host_ok stage p) j fun h => hq
    (by omega)), hw, fun _ => H.selects h, hk, hq, host_ok stage p, hn⟩

/-- What the small text declares here. -/
def wideDecls : List DeclLine :=
  fullHead [.outside 1 1, .outside 2 0, .row 32, .row 64, .expected 0 0, .share 0 1, .deterministic]

theorem wide_named : namedOk wideDecls spinTree = true := rfl

theorem wide_rows : rowsOk wideDecls = true := rfl

abbrev wideText : String := namedText wideDecls spinTree wide_named

theorem wide : Spins wideDecls wideText := named_speaks _

/-- The header of a named text is the one it is made of. -/
theorem Speaks.head {k : KCode} (T : Speaks ds k p) (h : closedIn ds = true) : HeadIs ds p := head_is T.lines h

theorem wide_broken {j : Nat} (hn : ¬ (sImageList (stage.simage wideText) (textHost wideText)
    (calmHw wideText false)).getD j True) : Broken j := by
  refine .of_not (f := false) wide.well (wide.head rfl) wide_rows ?_ nofun hn
  rw [show stage.srules.code _ = _ from wide.code]
  exact Nat.le_of_ble_eq_true rfl

theorem wide_share : (stage.simage wideText).decl.share 0 = some 1 := by
  show (Decl.ofText _).share 0 = _
  unfold Decl.ofText
  dsimp only
  rw [wide.lines]
  rfl

theorem wide_expected : (stage.simage wideText).decl.expected 0 = some 0 := by
  show (Decl.ofText _).expected 0 = _
  unfold Decl.ofText
  dsimp only
  rw [wide.lines, headOfText, List.map_eq_nil_iff.mp wide.alone]
  rfl

theorem wide_domain : (stage.simage wideText).decl.domain0 0 = 0 := by
  show domainsOfText _ 0 = 0
  unfold domainsOfText
  rw [wide.lines, headOfText, List.map_eq_nil_iff.mp wide.alone]
  rfl

theorem wide_endless (c : Nat) : (stage.simage wideText).decl.endless c = false := by
  show (Decl.ofText _).endless c = _
  unfold Decl.ofText
  dsimp only
  rw [wide.lines]
  rfl

theorem bound_calm : Broken 3 := wide_broken (wide.bound_broken rfl wide_expected)
theorem progress_calm : Broken 7 := wide_broken (wide.progress_broken (calm_own _ _) rfl)
theorem share_calm : Broken 8 := wide_broken (wide.share_broken wide_share wide_domain)
theorem going_calm : Broken 9 := wide_broken (wide.going_broken (calm_own _ _))
theorem finish_calm : Broken 13 := wide_broken (wide.finish_broken (calm_own _ _) rfl wide_endless)

end Gabbro.Core.Lang.M0a
