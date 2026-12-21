module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Goal.StatementNonVacuous

/- Broken-leg refuters on B for rows 29, 30 and 31 (the A refuters are in
   `Proofs.Ref.Satisfiable.AllB`, the S refuter for row 29 in `Proofs.Platform.S.SatisfiableSteps`):
   without the row, the attacker step occurs and a following use breaks the leg the row protects —
   a glitch then an access with no allocation (`Typed`), a partial reset then a share of the
   forgotten handle (`SharesConfined`), a warm restart then a device write through a pre-crash
   handle (`CrashScoped`), and an unzeroed fresh allocation read at top label then stored
   (`StoresWithinLabel`). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A register glitch, then an access through a handle no allocation created. -/
def glitchAccessEx : Execution where
  size := 2
  event := fun i => match i with
    | 0 => some (.glitch 0 0 0 0 ⟨0, 0, true⟩)
    | 1 => some (.access ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } none 0)
    | _ + 2 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem glitchAccessEx_cases {i : Nat} {e : Ev} (h : glitchAccessEx.event i = some e) :
    (i = 0 ∧ e = .glitch 0 0 0 0 ⟨0, 0, true⟩) ∨
    (i = 1 ∧ e = .access ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } none 0) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr ⟨rfl, by cases h; rfl⟩
      | succ i => cases h

/-- Without row 29 a glitch can set the handle register, and the following access is untyped:
    no allocation precedes it. -/
theorem not_typed_glitchAccess : ¬ Typed glitchAccessEx := by
  intro hT
  have hex := hT.1 1 _ _ _ _ rfl
  obtain ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, halloc, hn, -⟩ := hex
  have hn0 : n = 0 := by omega
  cases hn0
  have h0 : glitchAccessEx.event 0 = some (.glitch 0 0 0 0 ⟨0, 0, true⟩) := rfl
  rcases halloc with h | ⟨content, h⟩
  · rw [h0] at h
    simp only [Option.some.injEq, reduceCtorEq] at h
  · rw [h0] at h
    simp only [Option.some.injEq, reduceCtorEq] at h

/-- An allocation, a partial reset of its context, then a share of the forgotten handle, in
    program order. -/
def resetShareEx : Execution where
  size := 3
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0)
    | 1 => some (.resetDev 0)
    | 2 => some (.share 0 1 ⟨0, 0, true⟩ 0)
    | _ + 3 => none
  po := fun i j => i < j
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem resetShareEx_cases {i : Nat} {e : Ev} (h : resetShareEx.event i = some e) :
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0) ∨
    (i = 1 ∧ e = .resetDev 0) ∨
    (i = 2 ∧ e = .share 0 1 ⟨0, 0, true⟩ 0) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr (Or.inl ⟨rfl, by cases h; rfl⟩)
      | succ i =>
          cases i with
          | zero => exact Or.inr (Or.inr ⟨rfl, by cases h; rfl⟩)
          | succ i => cases h

/-- Without row 30 a partial reset forgets the handle, so sharing it afterwards breaks
    `SharesConfined`: the share's context no longer holds it (`Loses` at the reset). -/
theorem not_sharesConfined_resetShare : ¬ SharesConfined resetShareEx := by
  intro hS
  obtain ⟨hholds, -⟩ := hS 2 0 1 _ _ rfl
  obtain ⟨s, -, hsGives, hsLoses⟩ := hholds
  have hs0 : s = 0 := by
    rcases hsGives with h | h | h | h | h | h
    · obtain ⟨sz, ow, lb, kd, pu, du, ly, shp, heq, -⟩ := h
      rcases resetShareEx_cases heq with ⟨hs, -⟩ | ⟨-, he⟩ | ⟨-, he⟩
      · exact hs
      · simp only [Option.some.injEq, reduceCtorEq] at he
      · simp only [Option.some.injEq, reduceCtorEq] at he
    · obtain ⟨sz, ow, lb, kd, pu, du, ly, shp, ct, heq, -⟩ := h
      rcases resetShareEx_cases heq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩
        <;> simp only [Option.some.injEq, reduceCtorEq] at he
    · obtain ⟨d, a, shp, heq⟩ := h
      rcases resetShareEx_cases heq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩
        <;> simp only [Option.some.injEq, reduceCtorEq] at he
    · obtain ⟨d, shp, heq⟩ := h
      rcases resetShareEx_cases heq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩
      · simp only [reduceCtorEq] at he
      · simp only [reduceCtorEq] at he
      · simp only [Ev.share.injEq] at he
        obtain ⟨-, h01, -⟩ := he
        exact absurd h01 (by decide)
    · obtain ⟨h0, shp, heq, hb, hg, hw⟩ := h
      rcases resetShareEx_cases heq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩
        <;> simp only [Option.some.injEq, reduceCtorEq] at he
    · obtain ⟨c', hs, shp, heq, hne, hmem⟩ := h
      rcases resetShareEx_cases heq with ⟨-, he⟩ | ⟨-, he⟩ | ⟨-, he⟩
        <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst hs0
  exact hsLoses 1 (Hb.po (show (0 : Nat) < 1 by omega)) (Hb.po (show (1 : Nat) < 2 by omega))
    (by
      show resetShareEx.Loses 0 ⟨0, 0, true⟩ 1
      unfold Execution.Loses
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))

/-- An allocation, a warm restart, then a device write through the pre-crash handle, in
    program order. -/
def warmCrashEx : Execution where
  size := 3
  event := fun i => match i with
    | 0 => some (.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0)
    | 1 => some .crashWarm
    | 2 => some (.devWrite ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 })
    | _ + 3 => none
  po := fun i j => i < j
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- Without row 30 a warm restart leaves the handle usable in the execution, but the crash lies
    between its creation and its use: `CrashScoped` breaks. -/
theorem not_crashScoped_warm : ¬ CrashScoped warmCrashEx (fun _ => false) none := by
  intro hCS
  have hnot := hCS.1 2 _ 0 _ rfl (Or.inl ⟨rfl, rfl⟩) rfl 0 1 0 0 .data 0
    (Or.inl ⟨0, 0, fun _ => none, 0, rfl⟩)
  exact hnot ⟨1, Or.inr rfl, Hb.po (show (0 : Nat) < 1 by omega), Hb.po (show (1 : Nat) < 2 by omega)⟩

/-- An unzeroed fresh allocation, then a write access at the top label into its cell. -/
def freshWriteEx : Execution where
  size := 2
  event := fun i => match i with
    | 0 => some (.allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0))
    | 1 => some (.access ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0, label := 1 <<< 64 } none 0)
    | _ + 2 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

/-- Without row 31 the fresh word carries the free contents at top label; storing it into the
    cell (label `0`) breaks `StoresWithinLabel`. -/
theorem not_storesWithinLabel_fresh : ¬ StoresWithinLabel freshWriteEx := by
  intro hS
  have hcell : freshWriteEx.CellLabel 1 ⟨0, 0, true⟩ 0 :=
    Or.inl ⟨0, 1, 0, .data, 0, .live, by omega,
      Or.inr ⟨0, 0, fun _ => none, 0, fun _ => 0, rfl⟩, rfl, by decide⟩
  have h1 := hS.1 1 _ _ _ _ rfl rfl 0 hcell
  change (1 <<< 64) &&& 0 = 1 <<< 64 at h1
  have hz : (1 <<< 64) &&& 0 = 0 := rfl
  rw [hz] at h1
  change (0 : Nat) = 2 ^ 64 at h1
  omega

/-- Order-bound form of `not_typed_glitchAccess`: the access breaking `Typed` is after the glitch. -/
theorem glitchAccess_refuter :
    ∃ i j, glitchAccessEx.event i = some (.glitch 0 0 0 0 ⟨0, 0, true⟩) ∧ i < j ∧
      (∃ h e a d, glitchAccessEx.event j = some (.access h e a d)) ∧ ¬ Typed glitchAccessEx :=
  ⟨0, 1, rfl, by omega, ⟨_, _, _, _, rfl⟩, not_typed_glitchAccess⟩

/-- Order-bound form of `not_sharesConfined_resetShare`. -/
theorem resetShare_refuter :
    ∃ i j, resetShareEx.event i = some (.resetDev 0) ∧ i < j ∧
      (∃ c' d' hh shp, resetShareEx.event j = some (.share c' d' hh shp)) ∧
      ¬ SharesConfined resetShareEx :=
  ⟨1, 2, rfl, by omega, ⟨_, _, _, _, rfl⟩, not_sharesConfined_resetShare⟩

/-- Order-bound form of `not_crashScoped_warm`. -/
theorem warmCrash_refuter :
    ∃ i j, warmCrashEx.event i = some .crashWarm ∧ i < j ∧
      (∃ hh e, warmCrashEx.event j = some (.devWrite hh e)) ∧
      ¬ CrashScoped warmCrashEx (fun _ => false) none :=
  ⟨1, 2, rfl, by omega, ⟨_, _, rfl⟩, not_crashScoped_warm⟩

/-- Order-bound form of `not_storesWithinLabel_fresh`. -/
theorem freshWrite_refuter :
    ∃ i j, freshWriteEx.event i =
        some (.allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0)) ∧ i < j ∧
      (∃ hh e a d, freshWriteEx.event j = some (.access hh e a d) ∧ e.kind.writes = true) ∧
      ¬ StoresWithinLabel freshWriteEx :=
  ⟨0, 1, rfl, by omega, ⟨_, _, _, _, rfl, rfl⟩, not_storesWithinLabel_fresh⟩

end Gabbro.Core.Goal
