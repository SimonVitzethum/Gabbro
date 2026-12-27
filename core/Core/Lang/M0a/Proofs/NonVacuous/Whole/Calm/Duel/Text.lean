module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Pair
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Base
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Test

/-
  A text of two contexts on store buffering. The first context starts the second one; each stores the address of its own
  word at that word and once more eight bytes further, and then reads the word of the other. Its image breaks the legs
  on one order of all steps (`order_calm`), on portable runs (`port_calm`) and on whole units (`unit_calm`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The word the first context stores, and the word the second one stores. -/
def duelX : Nat := 8589934592
def duelY : Nat := 8589934600

/-- Store the address of the own word at it, and read the word of the other. -/
def crossTree : KCode := .atom (.store 2 0 2) <| .set 5 (.lit 0) <| .atom (.load 1 3 0) .done

def duelMain : KCode := .set 2 (.lit duelX) <| .set 3 (.lit duelY) <| .set 4 (.lit 1) <|
  .atom (.more (.spawn 1 4 0) rfl) crossTree

def duelKid : KCode := .set 2 (.lit duelY) <| .set 3 (.lit duelX) crossTree

def duelDecls : List DeclLine := fullHead [.deterministic, .budget 2 1, .entry 1 36 1]

theorem duel_two : twoOk duelDecls duelMain duelKid 1 = true := rfl

abbrev duelText : String := twoText duelDecls duelMain duelKid 1 duel_two

/-- The way of the first context: its stores stand at `43` and `45`, its load at `51`, its last call at `58`. -/
def duelA : Lane where
  code := duelMain.whole.mainImage.map Prod.fst
  lore := ⟨[], none⟩
  base := 0
  own := duelX + 4
  aim := duelY
  hot := 43
  dry := 45
  look := 51
  last := 58

/-- The way of the second context. -/
def duelB : Lane where
  code := duelKid.whole.workerCode.map fun x => x.1.reloc 60
  lore := ⟨[(.rsp, some (S.word 4294971392))], none⟩
  base := 60
  own := duelY + 4
  aim := duelX
  hot := 28
  dry := 30
  look := 36
  last := 43

theorem duelA_test : duelA.test = true := rfl

theorem duelB_test : duelB.test = true := rfl

theorem duel_code :
    (∀ (a : Nat) (x : S.SInstr × Option S.SOp), duelMain.whole.mainImage[a]? = some x →
      (srules.code duelText)[a]? = some x) ∧ (srules.code duelText).length = 60 + workerRoom ∧
    ∀ a, (stage.simage duelText).decl.ctxOf (a, 0) = if a = 60 then some 1 else if a = 0 then some 0 else none :=
  two_code duel_two rfl (Nat.le_of_ble_eq_true rfl)

theorem duelA_at (a : Nat) (x : S.SInstr × Option S.SOp) (h : duelMain.whole.mainImage[a]? = some x) :
    (stage.simage duelText).code a = some x.1 ∧ (stage.simage duelText).ann a = x.2 := by
  obtain ⟨h1, h2⟩ := image_of (rfl : srules.code duelText = _) a
  rw [duel_code.1 a x h] at h1 h2
  exact ⟨h1, h2⟩

theorem duelB_at (a : Nat) (x : S.SInstr × Option S.SOp) (h : duelKid.whole.workerCode[a]? = some x) :
    (stage.simage duelText).code (60 + a) = some (x.1.reloc 60) ∧ (stage.simage duelText).ann (60 + a) = x.2 := by
  obtain ⟨h1, h2⟩ := image_of (rfl : srules.code duelText = _) (60 + a)
  have h3 : (srules.code duelText)[60 + a]? = some (x.1.reloc 60, x.2) := two_kid duel_two rfl a x h
  rw [h3] at h1 h2
  exact ⟨h1, h2⟩

theorem duel_duo : Duo duelA duelB 29 (stage.simage duelText) where
  fitA := .of_test duelA_test fun a i h => by
    obtain ⟨x, h1, rfl⟩ := List.getElem?_map .. ▸ h |> Option.map_eq_some_iff.mp
    exact (congrArg _ (Nat.zero_add a)).trans (duelA_at a x h1).1
  fitB := .of_test duelB_test fun a i h => by
    obtain ⟨x, h1, rfl⟩ := List.getElem?_map .. ▸ h |> Option.map_eq_some_iff.mp
    exact (duelB_at a x h1).1
  zero := rfl
  farA := rfl
  farB := rfl
  call := rfl
  calls := fun a ha h => (Option.some.inj (Lane.calls_of (L := duelA) (c := some 29) rfl ha h)).symm
  mute := fun a ha h => nomatch Lane.calls_of (L := duelB) (c := none) rfl ha h
  start := Nat.le_of_ble_eq_true rfl
  leads := ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
  blank := rfl
  ctxA := duel_code.2.2 0
  ctxB := duel_code.2.2 60

theorem duel_rides : Duo.Rides duelA duelB 29 where
  lead := rfl
  first := ⟨_, rfl, Nat.le_of_ble_eq_true rfl⟩
  second := ⟨_, rfl, Nat.le_of_ble_eq_true rfl⟩
  brief := rfl
  early := Nat.le_of_ble_eq_true rfl

/-- Whether the mark at a place of a code is atomic. -/
def atomicAt (c : SCode) (a : Nat) : Bool := match c[a]? with
  | some (_, some .atomic) => true
  | _ => false

theorem plain_of {c : SCode} {n y : Nat} {i : S.SInstr} {m : Option S.SOp}
    (h : ((List.range n).all fun a => !atomicAt c a) = true) (hy : y < n) (hc : c[y]? = some (i, m)) :
    m ≠ some .atomic := by
  rintro rfl
  have h1 := List.all_eq_true.mp h y (List.mem_range.mpr hy)
  unfold atomicAt at h1
  rw [hc] at h1
  cases h1

theorem duelA_looks : duelA.Looks (stage.simage duelText) where
  load := ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  bare := (duelA_at 51 _ rfl).2
  plain := fun y o r hy h => by
    obtain ⟨x, h1, -⟩ := List.getElem?_map .. ▸ h |> Option.map_eq_some_iff.mp
    rw [show duelA.base + y = y from Nat.zero_add y, (duelA_at y x h1).2]
    exact plain_of (c := duelMain.whole.mainImage) (n := 58) rfl hy h1

theorem duelB_looks : duelB.Looks (stage.simage duelText) where
  load := ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  bare := (duelB_at 36 _ rfl).2
  plain := fun y o r hy h => by
    obtain ⟨x, h1, -⟩ := List.getElem?_map .. ▸ h |> Option.map_eq_some_iff.mp
    rw [show duelB.base + y = 60 + y from rfl, (duelB_at y x h1).2]
    exact plain_of (c := duelKid.whole.workerCode) (n := 43) rfl hy h1

theorem duel_rows : rowsOk duelDecls = true := rfl

theorem duel_broken {j : Nat} (hn : ¬ (sImageList (stage.simage duelText) (textHost duelText)
    (calmHw duelText false)).getD j True) : Broken j := by
  refine .of_not (f := false) (two_well duel_two) (head_is (two_reads duel_two).declLines rfl) duel_rows ?_ nofun hn
  rw [show (stage.srules.code duelText).length = _ from duel_code.2.1]
  exact Nat.le_of_ble_eq_true rfl

/-- **No one order of all steps explains what the two contexts read.** -/
theorem order_calm : Broken 5 :=
  duel_broken (duel_duo.no_order (calm_quiet _) rfl rfl duel_rides duelA_looks duelB_looks)

theorem port_calm : Broken 6 :=
  duel_broken (duel_duo.no_port (calm_quiet _) rfl rfl duel_rides duelA_looks duelB_looks)

theorem unit_calm : Broken 10 := duel_broken (duel_duo.no_units (calm_quiet _) rfl rfl duel_rides duelA_looks)

end Gabbro.Core.Lang.M0a
