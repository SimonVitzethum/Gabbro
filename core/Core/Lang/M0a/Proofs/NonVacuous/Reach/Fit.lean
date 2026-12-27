module

public import Core.Lang.M0a.Proofs.NonVacuous.Named
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Sizes
public import Core.Lang.M0a.Proofs.Decls.Static
public import Core.Trusted.Proofs.Satisfied.Hardware
public import Core.Trusted.Proofs.Platform.Hardware

/-
  Every accepted text runs: hardware admits its rows, on S also hardware whose core forwards what it holds and follows
  no code when it speculates.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The kinds of rows an accepted text selects. -/
def rowKinds : List Nat := [0, 3, 7, 9, 13, 18, 19, 21, 22, 24, 25, 26, 27, 29, 30, 31]

theorem accepted_row {p : String} (h : accepts p = true) {i : Nat} (hi : i ∈ rowsOfText p) :
    i ∈ rowsNamed ∨ i % 32 = 0 ∨ i = 29 ∨ i = 30 := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp hi
    have hs := hp.headed d hd
    cases d with
    | row j =>
      cases List.mem_singleton.mp hi
      rcases hs with hs | ⟨c, _, _, rfl⟩
      · exact .inl hs
      · exact .inr (.inl (Nat.mul_mod_right 32 c))
    | constTime | isolated => exact hs.elim
    | _ => cases hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (List.mem_singleton.mp hi)))

/-- A row of another kind is none an accepted text selects. -/
theorem accepted_other {p : String} (h : accepts p = true) {k : Nat} {P : Prop} (hk : rowKinds.contains k = false)
    (hi : ∃ i ∈ rowsOfText p, i % 32 = k) : P := by
  obtain ⟨i, hi, rfl⟩ := hi
  rcases accepted_row h hi with h1 | h1 | rfl | rfl
  · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hk
  · rw [h1] at hk
    cases hk
  · cases hk
  · cases hk

theorem accepted_kept {p : String} (h : accepts p = true) : ∀ i ∈ rowsOfText p, Core.Kept i := by
  refine fun i hi => ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_⟩ <;> exact accepted_other h rfl ⟨i, hi, hk⟩

/-- **Hardware of A and B admits the rows of every accepted text.** -/
theorem accepted_hw (p : String) (h : stage.accepts p) : ∃ hw, stage.rowsHold p hw := by
  obtain ⟨h', hc⟩ := Hw.CryptoOk_erfuellbar
  exact ⟨_, rowsHold_good hc stage p (accepted_kept h)⟩

theorem accepted_short {p : String} (h : accepts p = true) : (srules.code p).length ≤ 2 ^ 32 := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  by_cases hc : p.code.alone = true
  · have H : p.Lone := ⟨hp, hc⟩
    rw [H.code_text]
    exact H.image_length
  · exact hp.code_length ((Bool.not_eq_true _).mp hc)

theorem image_short (M : CodeModel) {p : String} (h : (M.srules.code p).length ≤ 2 ^ 32) (i : Nat)
    (hi : ((M.simage p).code i).isSome) : i < 2 ^ 32 := by
  obtain ⟨x, h1⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨y, h1, _⟩ := Option.map_eq_some_iff.mp h1
  exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h1).1 h

/-- Hardware of A without keyed operations on which every row but a keyed one holds, and which crashes. -/
def flatHw (h : Hw) : Hw := { goodHw h false (fun _ => 0) (fun _ => 0) with
  crashes := true, hash := fun _ _ => 0, mac := fun _ _ => 0, keyOf := fun _ _ => 0 }

theorem flat_row {p : String} (h : accepts p = true) {h' : Hw} (hc : h'.CryptoOk) {i : Nat} (hi : i ∈ rowsOfText p) :
    (catalogue i).holds (flatHw h') := by
  have hold := goodHw_row hc false (fun _ => 0) (fun _ => 0) (accepted_kept h i hi)
  rcases accepted_row h hi with h1 | h1 | rfl | rfl
  · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold
  · unfold catalogue at hold ⊢
    rw [h1] at hold ⊢
    exact hold
  · exact hold
  · exact hold

/-- Hardware of S whose core forwards whatever it holds, follows no code when it speculates, may tear a write to durable
    memory and crashes. Everything a row of an accepted text asks for holds on it. -/
def openHw (p : String) : S.SHw := { goodSHw hwZero p with
  crashes := true, sampling := true, specBarrier := false, specFollowsCode := false, rsbSafe := false,
  bhiSafe := false, storeBypass := true, divStaleSafe := false, persistAtomic8 := false, bufLimit := some 7,
  hash := fun _ _ => 0, mac := fun _ _ => 0, keyOf := fun _ _ => 0 }

theorem open_ok {p : String} (h : accepts p = true) : stage.hwOkS p (openHw p) := by
  obtain ⟨h', hc⟩ := Hw.CryptoOk_erfuellbar
  have hin := image_short stage (accepted_short h)
  have no : ∀ {k : Nat} {P : Prop}, rowKinds.contains k = false → (∃ i ∈ rowsOfText p, i % 32 = k) → P :=
    fun hk => accepted_other h hk
  refine ⟨flatHw h', fun i hi => flat_row h hc hi, goodHw_platform h' false (fun _ => 0) (fun _ => 0), rfl, rfl,
    rfl, rfl,
    rfl,
    (contractOf_page p).symm, fun _ => rfl, nofun, nofun, fun i => Nat.mod_lt _ (Nat.two_pow_pos 32),
    fun i j hi hj hij => ?_, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, no rfl, no rfl, no rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, no rfl, ⟨7, rfl⟩, fun c => ?_, rfl, fun _ _ => rfl⟩
  · show i % 2 ^ 32 < j % 2 ^ 32
    rw [Nat.mod_eq_of_lt (hin i hi), Nat.mod_eq_of_lt (hin j hj)]
    exact hij
  · refine decide_eq_true_iff.trans ⟨fun h =>
      ⟨_, h, Nat.mul_mod_right 32 c, Nat.mul_div_cancel_left c (Nat.succ_pos 31)⟩,
      fun ⟨i, hi, h1, h2⟩ => ?_⟩
    rw [← h2, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)]
    exact hi

/-- **Hardware of S admits every accepted text, and an operating system keeps its contract.** -/
theorem accepted_hwS (p : String) (h : stage.accepts p) :
    ∃ hw os, stage.hwOkS p hw ∧ S.OsOk (stage.scontract p) os :=
  ⟨_, _, open_ok h, host_ok stage p⟩

end Gabbro.Core.Lang.M0a
