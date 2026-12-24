module

public import Core.Lang.M0a.Proofs.Image.OnA.Back
import Core.Trusted.Proofs.Platform.S.Whole.Pages

/-
  The premises about the hardware in the second part of `SRealises` hold together for every accepted text, with crashes
  and without.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- Hardware with pages of 512 words that crashes as said. -/
def paged (h : Hw) (crashes : Bool) : Hw := { h with pageWords := 512, crashes := crashes }

theorem paged_row {p : Prog} (hp : p.Ok) {h : Hw} {c : Bool} {i : Nat} (hi : i ∈ rowsOfText p.text)
    (hold : (catalogue i).holds h) : (catalogue i).holds (paged h c) := by
  rcases List.mem_append.mp hi with hi | hi
  · obtain ⟨d, hd, hi⟩ := List.mem_flatMap.mp hi
    have hs := hp.headed d hd
    cases d with
    | row j =>
      cases List.mem_singleton.mp hi
      rcases hs with hs | ⟨c, _, _, rfl⟩
      · simp only [rowsNamed, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hold
      · rw [catalogue, Nat.mul_mod_right] at hold ⊢
        exact ⟨hold.1, hold.2.1, Nat.succ_ne_zero 511⟩
    | constTime | isolated => exact hs.elim
    | _ => cases hi
  · rcases List.mem_cons.mp hi with rfl | hi
    · exact hold
    · cases List.mem_singleton.mp hi
      exact hold

/-- Hardware of S that keeps what every row says, and confines the parties the rows `rows` name. -/
def keeping (h : Hw) (rows : List Nat) : S.SHw :=
  { S.shwZero with
    crashes := h.crashes, hash := h.hash, mac := h.mac, keyOf := h.keyOf, retAddr := fun i => i % 2 ^ 32,
    doit := true, fixedFreq := true, specBarrier := true, specFollowsCode := true, rsbSafe := true, bhiSafe := true,
    divStaleSafe := true, bufLimit := some 0, imageIntact := true, authenticLink := true, monotonicClock := true,
    stableHw := true, noPartialReset := true, memPartitioned := fun _ => true, corePartitioned := fun _ => true,
    persistAtomic8 := true, storeBypass := false,
    confined := fun c => rows.any fun i => i % 32 == 0 && i / 32 == c }

theorem keeping_ret {h : Hw} {rows : List Nat} (i : Nat) : (keeping h rows).retAddr i = i % 2 ^ 32 := rfl

theorem keeping_ret_lt {h : Hw} {rows : List Nat} (i : Nat) : (keeping h rows).retAddr i < 2 ^ 32 := by
  rw [keeping_ret]
  exact Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem keeping_confined {h : Hw} {rows : List Nat} (c : Nat) :
    (keeping h rows).confined c = true ↔ ∃ i ∈ rows, i % 32 = 0 ∧ i / 32 = c := by
  have h1 : (keeping h rows).confined c = rows.any fun i => i % 32 == 0 && i / 32 == c := rfl
  rw [h1]
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

theorem paged_ok {h : Hw} {c : Bool} (hp : h.PlatformOk) : (paged h c).PlatformOk :=
  ⟨⟨9, Nat.le_of_ble_eq_true rfl, rfl⟩, hp.2⟩

theorem paged_words {h : Hw} {c : Bool} {rows : List Nat} : (keeping (paged h c) rows).pageBytes =
    8 * (paged h c).pageWords := by
  have h1 : (keeping (paged h c) rows).pageBytes = 4096 := rfl
  have h2 : (paged h c).pageWords = 512 := rfl
  rw [h1, h2]

/-- That hardware is admitted wherever the image is short enough. -/
theorem keeping_ok (M : CodeModel) {t : String} {h : Hw} {c : Bool}
    (hrow : ∀ i ∈ M.rowsOfS t, (catalogue i).holds (paged h c)) (hp : h.PlatformOk)
    (hin : ∀ i, ((M.simage t).code i).isSome → i < 2 ^ 32) : M.hwOkS t (keeping (paged h c) (M.rowsOfS t)) := by
  have hmono : ∀ i j, ((M.simage t).code i).isSome → ((M.simage t).code j).isSome → i < j →
      (keeping (paged h c) (M.rowsOfS t)).retAddr i < (keeping (paged h c) (M.rowsOfS t)).retAddr j := by
    intro i j hi hj hij
    rw [keeping_ret, keeping_ret, Nat.mod_eq_of_lt (hin i hi), Nat.mod_eq_of_lt (hin j hj)]
    exact hij
  generalize hR : M.rowsOfS t = rows at *
  rw [CodeModel.hwOkS, hR]
  exact ⟨paged h c, hrow, paged_ok hp, rfl, rfl, rfl, rfl, paged_words, (contractOf_page _).symm, id, nofun, nofun,
      keeping_ret_lt, hmono,
    fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ⟨0, rfl⟩, keeping_confined, rfl, fun _ _ => rfl⟩

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules)

include ha hr

/-- For every accepted text there is hardware of S and of A as the second part of `SRealises` asks, one that crashes
    and one that does not. -/
theorem realises_forth_erfuellbar {t : String} (ht : M.accepts t) (c : Bool) : ∃ (h : Hw) (hw : S.SHw),
    M.rowsHold t h ∧ h.cpuFaults = false ∧ M.hwOkS t hw ∧ hw.keyOf = h.keyOf ∧ hw.hash = h.hash ∧ hw.mac = h.mac ∧
    hw.crashes = h.crashes ∧ hw.faults = h.faults ∧ hw.cpuFaults = h.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
    h.crashes = c := by
  have hlen := (image_conjuncts M ha hr t ht).1
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  obtain ⟨h, h1, h2⟩ := Selected_erfuellbar hp.toOk
  have hin : ∀ i, ((M.simage p.text).code i).isSome → i < 2 ^ 32 := fun i hi => by
    refine Nat.lt_of_lt_of_le (Nat.lt_of_not_le fun hn => ?_) hlen
    replace hi : (((M.srules.code p.text)[i]?).map Prod.fst).isSome = true := hi
    rw [List.getElem?_eq_none hn] at hi
    cases hi
  have hh : M.hwOkS p.text (keeping (paged h c) (M.rowsOfS p.text)) :=
    keeping_ok M (fun i hi => paged_row hp hi (h1 i hi)) h2 hin
  have hc : (keeping (paged h c) (M.rowsOfS p.text)).crashes = c ∧
      (keeping (paged h c) (M.rowsOfS p.text)).faults = false ∧
      (keeping (paged h c) (M.rowsOfS p.text)).cpuFaults = false := ⟨rfl, rfl, rfl⟩
  generalize keeping (paged h c) (M.rowsOfS p.text) = hw at hh hc
  obtain ⟨g, g1, g2, g3, g4, g5, g6, g7, g8, _⟩ := hardware M hp hh hc.2.1 hc.2.2
  exact ⟨g, hw, g1, g7.trans hc.2.2, hh, g4.symm, g2.symm, g3.symm, g5.symm, g6.symm, g7.symm, g8, g5.trans hc.1⟩

end Gabbro.Core.Lang.M0a.OnS
