module

public import Core.Sicherheit.Crypto.Obligations

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref

/-- The purpose carried by the key cell of the witness, for a form with a written purpose. -/
private def formPurpose : CryptoForm → Nat
  | .keyOfPurpose p => p
  | .cryptoOperation p => p
  | _ => 7

private def witnessKeyCell (purpose : Nat) : Ref.Cell :=
  { size := 1, owner := 0, gen := 0, label := keyLabel, kind := .key, purpose := purpose, state := .live,
    layout := fun off => if off < 1 then some (0, 1) else none, exec := false }

private def witnessNonceCell : Ref.Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .nonce, purpose := 0, state := .live,
    layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
private def witnessMacCell : Ref.Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
    layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
private def witnessDestCell : Ref.Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
    layout := fun off => if off < 1 then some (0, 1) else none, exec := false }

private def witnessCells (purpose : Nat) : Ref.Loc → Option Ref.Cell
  | 1 => some (witnessKeyCell purpose)
  | 2 => some witnessNonceCell
  | 3 => some witnessMacCell
  | 4 => some witnessDestCell
  | _ => none

private def witnessState (purpose : Nat) : Ref.State :=
  { cells := witnessCells purpose
    word := fun _ => 0
    held := fun _ => []
    dom := fun _ => 0
    ended := fun _ => false
    events := []
    answered := []
    elapsed := fun _ => 0
    noncesSeen := []
    locks := fun _ => none
    asked := []
    marked := []
    durable := fun _ => 0
    unpersisted := []
    received := []
    written := [] }

/-- One concrete environment per form: a live key of the written purpose, a fresh nonce, ordinary
    MAC data, a live low destination and a compile-time algorithm. Only the form-dependent fields
    differ; the same state construction serves every form. -/
private def witnessEnv (f : CryptoForm) : CheckEnv :=
  { state := witnessState (formPurpose f)
    ctx := 0
    key := ⟨1, 0, false, 0⟩
    nonce := some 2
    purpose := formPurpose f
    source :=
      match f with
      | .nonceFromRandomRow => .randomRow
      | _ => .counter
    algorithmOrigin :=
      match f with
      | .algorithmFromAllowList => .allowList
      | .algorithmFromOutside => .outside
      | _ => .compileTime
    algorithmAllowed := true
    outsideAlgorithm := none
    compared := 3
    dest := 4
    wrappedLabel := 0
    duration := ctEqCost }

private theorem witnessKey (p : Nat) : keyUsable (witnessEnv (.keyOfPurpose p)) p := by
  simp only [keyUsable, keyCell, witnessEnv, formPurpose, witnessState, witnessCells,
    witnessKeyCell, and_true, true_and]

private theorem witnessOpKey (p : Nat) : keyUsable (witnessEnv (.cryptoOperation p)) p := by
  simp only [keyUsable, keyCell, witnessEnv, formPurpose, witnessState, witnessCells,
    witnessKeyCell, and_true, true_and]

private theorem witnessNonce (p : Nat) : nonceFresh (witnessEnv (.cryptoOperation p)) := by
  simp only [nonceFresh, witnessEnv, formPurpose, witnessState, witnessCells, witnessNonceCell,
    List.not_mem_nil, not_false_eq_true, and_true, true_and]

private theorem dataNotKey : Ref.Kind.data ≠ Ref.Kind.key := by decide

private theorem compileTimeNotOutside : Origin.compileTime ≠ Origin.outside := by decide

private theorem witnessComparable : comparedIsData (witnessEnv .ctEq) := by
  exact dataNotKey

private theorem witnessWrapTarget : wrapTarget (witnessEnv .wrap) := by
  simp only [wrapTarget, witnessEnv, formPurpose, witnessState, witnessCells, witnessDestCell,
    and_true]

private theorem witnessKeyAny : keyUsableAny (witnessEnv .wrap) := by
  simp only [keyUsableAny, keyCell, witnessEnv, formPurpose, witnessState, witnessCells,
    witnessKeyCell, and_true, true_and]

/-- The `key<purpose>` form has an instance. -/
theorem keyOfPurpose_satisfiable (p : Nat) : ∃ e : CheckEnv, checks (.keyOfPurpose p) e := by
  exact ⟨witnessEnv (.keyOfPurpose p), witnessKey p⟩

/-- The counter nonce form has an instance. -/
theorem nonceFromCounter_satisfiable : ∃ e : CheckEnv, checks .nonceFromCounter e := by
  refine ⟨witnessEnv .nonceFromCounter, ?_⟩
  simp only [checks, witnessEnv]

/-- The random-row nonce form has an instance. -/
theorem nonceFromRandomRow_satisfiable : ∃ e : CheckEnv, checks .nonceFromRandomRow e := by
  refine ⟨witnessEnv .nonceFromRandomRow, ?_⟩
  simp only [checks, witnessEnv]

/-- A crypto operation of the key's purpose has an instance with a fresh nonce. -/
theorem cryptoOperation_satisfiable (p : Nat) : ∃ e : CheckEnv, checks (.cryptoOperation p) e := by
  refine ⟨witnessEnv (.cryptoOperation p), ?_⟩
  simp only [checks]
  refine ⟨witnessOpKey p, ?_, ?_⟩
  · exact witnessNonce p
  · exact ⟨compileTimeNotOutside, by intro h; cases h⟩

/-- A purpose mix has a concrete refusal witness. -/
theorem purposeMismatch_satisfiable : ∃ e : CheckEnv, ¬ checks (.purposeMismatch 7 9) e := by
  exact ⟨witnessEnv (.purposeMismatch 7 9), fun h => h⟩

/-- The constant-time comparison has an instance on ordinary data. -/
theorem ctEq_satisfiable : ∃ e : CheckEnv, checks .ctEq e := by
  exact ⟨witnessEnv .ctEq, witnessComparable⟩

/-- A plain MAC equality has a concrete refusal witness. -/
theorem macEquality_satisfiable : ∃ e : CheckEnv, ¬ checks .macEquality e := by
  exact ⟨witnessEnv .macEquality, fun h => h⟩

/-- Wrapping a key under a key-encryption key has an instance with a low release. -/
theorem wrap_satisfiable : ∃ e : CheckEnv, checks .wrap e := by
  exact ⟨witnessEnv .wrap, ⟨witnessKeyAny, witnessWrapTarget⟩⟩

/-- A compile-time algorithm choice has an instance. -/
theorem algorithmFromCompileTime_satisfiable : ∃ e : CheckEnv, checks .algorithmFromCompileTime e := by
  refine ⟨witnessEnv .algorithmFromCompileTime, ?_⟩
  simp only [checks, witnessEnv]

/-- An allow-listed algorithm choice has an instance. -/
theorem algorithmFromAllowList_satisfiable : ∃ e : CheckEnv, checks .algorithmFromAllowList e := by
  refine ⟨witnessEnv .algorithmFromAllowList, ?_⟩
  simp only [checks, witnessEnv, reduceCtorEq, and_true]

/-- An outside-chosen algorithm has a concrete refusal witness. -/
theorem algorithmFromOutside_satisfiable : ∃ e : CheckEnv, ¬ checks .algorithmFromOutside e := by
  exact ⟨witnessEnv .algorithmFromOutside, fun h => h⟩

/-- The premises of every form hold together: admitted forms have an accepting environment and
    refused forms have a refusal witness, all built from one concrete state construction. -/
theorem crypto_forms_satisfiable : CryptoSatisfiableAussage := by
  constructor
  · intro f hf
    cases f with
    | keyOfPurpose p => exact keyOfPurpose_satisfiable p
    | nonceFromCounter => exact nonceFromCounter_satisfiable
    | nonceFromRandomRow => exact nonceFromRandomRow_satisfiable
    | cryptoOperation p => exact cryptoOperation_satisfiable p
    | purposeMismatch k o => simp only [admittedForm] at hf; cases hf
    | ctEq => exact ctEq_satisfiable
    | macEquality => simp only [admittedForm] at hf; cases hf
    | wrap => exact wrap_satisfiable
    | algorithmFromCompileTime => exact algorithmFromCompileTime_satisfiable
    | algorithmFromAllowList => exact algorithmFromAllowList_satisfiable
    | algorithmFromOutside => simp only [admittedForm] at hf; cases hf
  · intro f hf
    cases f with
    | keyOfPurpose p => simp only [admittedForm] at hf; cases hf
    | nonceFromCounter => simp only [admittedForm] at hf; cases hf
    | nonceFromRandomRow => simp only [admittedForm] at hf; cases hf
    | cryptoOperation p => simp only [admittedForm] at hf; cases hf
    | purposeMismatch k o => exact purposeMismatch_satisfiable
    | ctEq => simp only [admittedForm] at hf; cases hf
    | macEquality => exact macEquality_satisfiable
    | wrap => simp only [admittedForm] at hf; cases hf
    | algorithmFromCompileTime => simp only [admittedForm] at hf; cases hf
    | algorithmFromAllowList => simp only [admittedForm] at hf; cases hf
    | algorithmFromOutside => exact algorithmFromOutside_satisfiable

end Gabbro.Core.Crypto
