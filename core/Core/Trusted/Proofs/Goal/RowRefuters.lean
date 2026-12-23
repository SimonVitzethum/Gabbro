module

public import Core.Trusted.Axiomatic.Bounds
public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Ref.Satisfiable.AllB
import Mathlib.Tactic.IntervalCases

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

/-- The empty run keeps every guarantee (vacuous prefix of the order-bound refuters). -/
theorem memorySafe_nil {dom : Ctx → Domain} {dur : Option (Nat × Nat)} :
    MemorySafe (State.empty dom dur) [] := by
  intro k st hk
  cases k <;> cases hk

/-- Order-bound form of `not_memorySafe_glitchAccess` (machine A): the run split at the glitch, the prefix
    (empty) still memory-safe, the whole run not. -/
theorem glitchAccessA_refuter {dom : Ctx → Domain} {c pc r v : Nat} {cap via : Cap}
    {ev : Event} :
    ∃ pre post : Run,
      [.glitch c pc r v cap, .access c via ev none 0] = pre ++ [.glitch c pc r v cap] ++ post ∧
      MemorySafe (State.empty dom dR) pre ∧
      ¬ MemorySafe (State.empty dom dR) (pre ++ [.glitch c pc r v cap] ++ post) :=
  ⟨[], [.access c via ev none 0], rfl, memorySafe_nil, not_memorySafe_glitchAccess⟩

/-- Order-bound form of `not_memorySafe_resetAccess`. -/
theorem resetAccess_refuter {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ∃ pre post : Run,
      [.resetDev 0, .access 0 via ev none 0] = pre ++ [.resetDev 0] ++ post ∧
      MemorySafe (State.empty dom dR) pre ∧
      ¬ MemorySafe (State.empty dom dR) (pre ++ [.resetDev 0] ++ post) :=
  ⟨[], [.access 0 via ev none 0], rfl, memorySafe_nil, not_memorySafe_resetAccess⟩

/-- Order-bound form of `not_noDownFlow_freshSend` (split at the fresh allocation). -/
theorem freshSend_refuter {dom : Ctx → Domain} {via : Cap} {ev : Event} :
    ∃ pre post : Run,
      [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0),
       .access 0 via ev none 0,
       .send 0 ⟨0, 1 <<< 64, 0⟩ 0 false none] =
        pre ++ [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0)] ++ post ∧
      NoDownFlow (fun ch => ch) (State.empty dom dR) pre ∧
      ¬ NoDownFlow (fun ch => ch) (State.empty dom dR)
        (pre ++ [.allocFresh 0 0 1 0 .data 0 0 (fun _ => none) false 0 (fun _ => 0)] ++ post) := by
  refine ⟨[], [.access 0 via ev none 0, .send 0 ⟨0, 1 <<< 64, 0⟩ 0 false none], rfl, ?_,
    not_noDownFlow_freshSend⟩
  intro k st hk
  cases k <;> cases hk

/-- The cell the warm prefix's allocation creates at `0`. -/
def warmCell (dom : Ctx → Domain) : Cell where
  size := 1
  owner := dom 0
  gen := 0
  label := 0
  kind := .data
  purpose := 0
  state := .live
  layout := fun _ => some (0, 1)
  exec := false

/-- The warm prefix is memory-safe: an allocation of one word at `0`, then a device write of
    that word through the allocated handle. -/
theorem memorySafe_allocDevWrite {dom : Ctx → Domain} :
    MemorySafe (State.empty dom none)
      [.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
       .devWrite 0 ⟨0, 0, true⟩
         { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
           ty := 0 }] := by
  intro k st hk
  have hk2 : k < 2 := (List.getElem?_eq_some_iff.mp hk).1
  interval_cases k
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_⟩
    · intro b cell hb
      cases hb
    · intro cell hcell
      cases hcell
    · intro hcon
      cases hcon
    · intro off ty w hoff hlay
      simp only [Option.some.injEq, Prod.mk.injEq] at hlay
      obtain ⟨rfl, rfl⟩ := hlay
      omega
    · intro b n hd
      cases hd
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨rfl, ⟨?_, ⟨warmCell dom, rfl, rfl,
      rfl⟩⟩, by change (0 : Nat) < 2 ^ 64; omega,
      ⟨warmCell dom, rfl, Nat.le_refl _,
        Nat.zero_lt_one, rfl, rfl, rfl, Nat.le_refl _, fun vp ps sz hm => by cases hm⟩⟩
    exact List.mem_cons_self

/-- The full warm run (allocation, queued device write, warm restart, drain) is not
    memory-safe at the drain. -/
theorem not_memorySafe_warmDrain2 {dom : Ctx → Domain} :
    ¬ MemorySafe (State.empty dom none)
      [.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
       .devWrite 0 ⟨0, 0, true⟩
         { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
           ty := 0 },
       .crashWarm, .drainDev 0] := by
  intro h
  have h3 := h 3 _ rfl
  obtain ⟨_, via', _, _, _, hu, -⟩ := h3
  obtain ⟨hheld, -⟩ := hu
  change via' ∈ ([] : List Cap) at hheld
  simp only [List.not_mem_nil] at hheld

/-- Order-bound warm refuter: split at the warm restart, the allocation-plus-queued-write
    prefix still memory-safe, the whole run not (at the drain after it). -/
theorem warmDrain_refuter {dom : Ctx → Domain} :
    ∃ pre post : Run,
      [.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
       .devWrite 0 ⟨0, 0, true⟩
         { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
           ty := 0 },
       .crashWarm, .drainDev 0] = pre ++ [.crashWarm] ++ post ∧
      MemorySafe (State.empty dom none) pre ∧
      ¬ MemorySafe (State.empty dom none) (pre ++ [.crashWarm] ++ post) :=
  ⟨[.alloc 0 0 1 0 .data 0 0 (fun _ => some (0, 1)) false 0,
    .devWrite 0 ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 }],
   [.drainDev 0], rfl, memorySafe_allocDevWrite, not_memorySafe_warmDrain2⟩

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

/-- A run whose only step is a firmware flip of a row field (row 29) is not memory-safe. -/
theorem not_memorySafe_hwFlip {dom : Ctx → Domain} {k v : Nat} :
    ¬ MemorySafe (State.empty dom dR) [.hwFlip k v] :=
  fun h => (h 0 _ rfl : False).elim

/-- Order-bound form of `not_memorySafe_hwFlip` (machine A). -/
theorem hwFlipA_refuter {dom : Ctx → Domain} {k v : Nat} :
    ∃ pre post : Run,
      [.hwFlip k v] = pre ++ [.hwFlip k v] ++ post ∧
      MemorySafe (State.empty dom dR) pre ∧
      ¬ MemorySafe (State.empty dom dR) (pre ++ [.hwFlip k v] ++ post) :=
  ⟨[], [], rfl, memorySafe_nil, not_memorySafe_hwFlip⟩

/-- The empty run is cryptographically hygienic. -/
theorem cryptoHygienic_nil {dom : Ctx → Domain} {dur : Option (Nat × Nat)} :
    CryptoHygienic (State.empty dom dur) [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k st hk
    cases k <;> cases hk
  · intro i j _ _ _ _ _ _ _ _ hi
    cases hi
  · intro i j _ _ _ _ _ _ _ _ hi
    cases hi
  · intro i j _ _ _ _ _ _ hi
    cases hi

/-- A run whose only step is a fork (clone) of a snapshot (row 27) is not cryptographically
    hygienic, as a restore is not. -/
theorem not_cryptoHygienic_fork {dom : Ctx → Domain} {snap : Snap} :
    ¬ CryptoHygienic (State.empty dom dR) [.fork snap] :=
  fun h => (h.1 0 _ rfl : False).elim

/-- Order-bound form of `not_cryptoHygienic_fork` (machine A). -/
theorem forkA_refuter {dom : Ctx → Domain} {snap : Snap} :
    ∃ pre post : Run,
      [.fork snap] = pre ++ [.fork snap] ++ post ∧
      CryptoHygienic (State.empty dom dR) pre ∧
      ¬ CryptoHygienic (State.empty dom dR) (pre ++ [.fork snap] ++ post) :=
  ⟨[], [], rfl, cryptoHygienic_nil, not_cryptoHygienic_fork⟩

/-- A glitch that also sets the address, then an access through a handle naming no live cell, is
    not memory-safe: the reference state does not change at the glitch, as for a plain glitch. -/
theorem not_memorySafe_glitchPcAccess {dom : Ctx → Domain} {c pc r v : Nat} {cap via : Cap}
    {ev : Event} {npc : Nat} :
    ¬ MemorySafe (State.empty dom dR) [.glitchPc c pc r v cap npc, .access c via ev none 0] := by
  intro h
  have h1 := h 1 _ rfl
  simp only [memorySafeAt] at h1
  exact h1.2.2.elim (fun cl hcl => by
    have hcell' : (none : Option Cell) = some cl := hcl.1
    cases hcell')

/-- Order-bound form of `not_memorySafe_glitchPcAccess` (machine A). -/
theorem glitchPcAccessA_refuter {dom : Ctx → Domain} {c pc r v : Nat} {cap via : Cap}
    {ev : Event} {npc : Nat} :
    ∃ pre post : Run,
      [.glitchPc c pc r v cap npc, .access c via ev none 0] =
        pre ++ [.glitchPc c pc r v cap npc] ++ post ∧
      MemorySafe (State.empty dom dR) pre ∧
      ¬ MemorySafe (State.empty dom dR) (pre ++ [.glitchPc c pc r v cap npc] ++ post) :=
  ⟨[], [.access c via ev none 0], rfl, memorySafe_nil, not_memorySafe_glitchPcAccess⟩

/-- A firmware flip of a row field (row 29) is never typed. -/
def hwFlipEx : Execution := Execution.ofList [.hwFlip 0 0] (fun _ => 0)

theorem not_typed_hwFlip : ¬ Typed hwFlipEx := by
  intro hT
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hh⟩ := hT
  exact hh.2 0 0 0 rfl

/-- Order-bound form of `not_typed_hwFlip` (machine B). -/
theorem hwFlip_refuter :
    ∃ i, hwFlipEx.event i = some (.hwFlip 0 0) ∧ ¬ Typed hwFlipEx :=
  ⟨0, rfl, not_typed_hwFlip⟩

/-- A fork (clone) of a snapshot (row 27) is never cryptographically hygienic. -/
def forkEx : Execution := Execution.ofList [.fork] (fun _ => 0)

theorem not_cryptoHygiene_fork : ¬ CryptoHygiene forkEx :=
  fun h => h.2.2.2.2.2.2.2 0 rfl

/-- Order-bound form of `not_cryptoHygiene_fork` (machine B). -/
theorem fork_refuter :
    ∃ i, forkEx.event i = some .fork ∧ ¬ CryptoHygiene forkEx :=
  ⟨0, rfl, not_cryptoHygiene_fork⟩

/-- A glitch that also sets the address, then an access through a handle no allocation created. -/
def glitchPcAccessEx : Execution where
  size := 2
  event := fun i => match i with
    | 0 => some (.glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0)
    | 1 => some (.access ⟨0, 0, true⟩
        { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
          ty := 0 } none 0)
    | _ + 2 => none
  po := fun _ _ => False
  handoff := fun _ _ => False
  domain0 := fun _ => 0

theorem glitchPcAccessEx_cases {i : Nat} {e : Ev} (h : glitchPcAccessEx.event i = some e) :
    (i = 0 ∧ e = .glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0) ∨
    (i = 1 ∧ e = .access ⟨0, 0, true⟩
      { ctx := 0, kind := .write, loc := 0, order := .rlx, value := 1, rf := none, width := 1,
        ty := 0 } none 0) := by
  cases i with
  | zero => exact Or.inl ⟨rfl, by cases h; rfl⟩
  | succ i =>
      cases i with
      | zero => exact Or.inr ⟨rfl, by cases h; rfl⟩
      | succ i => cases h

/-- Without rows 7 and 29 a glitch can set the handle register and the address, and the following
    access is untyped: no allocation precedes it. -/
theorem not_typed_glitchPcAccess : ¬ Typed glitchPcAccessEx := by
  intro hT
  have hex := hT.1 1 _ _ _ _ rfl
  obtain ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, halloc, hn, -⟩ := hex
  have hn0 : n = 0 := by omega
  cases hn0
  have h0 : glitchPcAccessEx.event 0 = some (.glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0) := rfl
  rcases halloc with h | ⟨content, h⟩
  · rw [h0] at h
    simp only [Option.some.injEq, reduceCtorEq] at h
  · rw [h0] at h
    simp only [Option.some.injEq, reduceCtorEq] at h

/-- Order-bound form of `not_typed_glitchPcAccess` (machine B). -/
theorem glitchPcAccess_refuter :
    ∃ i j, glitchPcAccessEx.event i = some (.glitchPc 0 0 0 0 ⟨0, 0, true⟩ 0) ∧ i < j ∧
      (∃ h e a d, glitchPcAccessEx.event j = some (.access h e a d)) ∧ ¬ Typed glitchPcAccessEx :=
  ⟨0, 1, rfl, by omega, ⟨_, _, _, _, rfl⟩, not_typed_glitchPcAccess⟩

end Gabbro.Core.Goal
