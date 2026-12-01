module

public import Core.Sicherheit.Crypto.Proofs.Sat

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref Gabbro.Core.Waechter

theorem cryptoSyntax : CryptoSyntaxAussage := by
  intro f
  exact ⟨cryptoFormCode f, rfl⟩

theorem cryptoOrigin : CryptoOriginAussage := by
  intro f
  cases f <;> simp only [cryptoInventoryKey, or_true, true_or]

theorem cryptoChecker : CryptoCheckerAussage := by
  exact ⟨cryptoDecision, macEquality_refused, outsideAlgorithm_refused,
    purposeMismatch_refused, cryptoPurpose, cryptoAlgorithm, cryptoFlow⟩

theorem cryptoPurity : CryptoPurityAussage := by
  intro f e st hmem
  cases f with
  | keyOfPurpose p =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      simp only [sendsOrReceives]
  | nonceFromCounter =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      simp only [sendsOrReceives]
  | nonceFromRandomRow =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      simp only [sendsOrReceives]
  | cryptoOperation p =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      simp only [sendsOrReceives]
  | purposeMismatch k o =>
      simp only [meaning, List.not_mem_nil] at hmem
  | ctEq =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      simp only [sendsOrReceives]
  | macEquality =>
      simp only [meaning, List.not_mem_nil] at hmem
  | wrap =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      simp only [sendsOrReceives]
  | algorithmFromCompileTime =>
      simp only [meaning, List.not_mem_nil] at hmem
  | algorithmFromAllowList =>
      simp only [meaning, List.not_mem_nil] at hmem
  | algorithmFromOutside =>
      simp only [meaning, List.not_mem_nil] at hmem

/-- Every form use has at most one reference step: each arm of `meaning` is `[]` or `[_]`. -/
theorem cryptoTotal : CryptoTotalAussage := by
  intro f e
  cases f <;> simp only [meaning, List.length_singleton, List.length_nil,
    Nat.zero_le, Nat.le_refl]

theorem cryptoRefinement : CryptoRefinementAussage := by
  intro f e h
  cases f with
  | keyOfPurpose p => rfl
  | nonceFromCounter => rfl
  | nonceFromRandomRow => rfl
  | cryptoOperation p => rfl
  | purposeMismatch k o => exact False.elim h
  | ctEq => rfl
  | macEquality => exact False.elim h
  | wrap => rfl
  | algorithmFromCompileTime => rfl
  | algorithmFromAllowList => rfl
  | algorithmFromOutside => exact False.elim h

theorem cryptoElse : CryptoElseAussage := by
  intro f e hf
  cases f with
  | keyOfPurpose p => cases hf
  | nonceFromCounter => cases hf
  | nonceFromRandomRow => cases hf
  | cryptoOperation p => cases hf
  | purposeMismatch k o => rfl
  | ctEq => cases hf
  | macEquality => rfl
  | wrap => cases hf
  | algorithmFromCompileTime => cases hf
  | algorithmFromAllowList => cases hf
  | algorithmFromOutside => rfl

/-- The meaning of every accepted crypto form produces reference steps satisfying
    `cryptoHygienicAt`; the three misspellings are refused and have no meaning. -/
theorem crypto_forms_hygienic : CryptoFormsHygienicAussage := by
  intro f e h
  cases f with
  | keyOfPurpose p =>
      apply hygienicSingle
      simp only [meaning, cryptoHygienicAt]
  | nonceFromCounter =>
      apply hygienicSingle
      simp only [meaning, cryptoHygienicAt]
  | nonceFromRandomRow =>
      apply hygienicSingle
      simp only [meaning, cryptoHygienicAt]
  | cryptoOperation p =>
      apply hygienicSingle
      simp only [checks] at h
      exact cryptoStepHygienic p e h.1 h.2.1 h.2.2
  | purposeMismatch k o => exact False.elim h
  | ctEq =>
      apply hygienicSingle
      exact ctEqStepHygienic e h
  | macEquality => exact False.elim h
  | wrap =>
      apply hygienicSingle
      simp only [checks] at h
      exact wrapStepHygienic e h.1
  | algorithmFromCompileTime => exact hygienicEmpty e.state
  | algorithmFromAllowList => exact hygienicEmpty e.state
  | algorithmFromOutside => exact False.elim h

/-- The common typed registry packet, instantiated for every constructor. -/
def cryptoEntry (constructor : Lean.Name) : RegistryEntry constructor (cryptoSchema constructor) :=
  ⟨OriginProofs.surface cryptoSyntax cryptoOrigin cryptoOrigin,
    ⟨cryptoChecker, crypto_forms_hygienic⟩,
    cryptoMeaning, cryptoPurity, cryptoRefinement,
    ⟨cryptoElse, cryptoFlow⟩, crypto_forms_satisfiable⟩

def keyOfPurposeEntry : RegistryEntry ``CryptoForm.keyOfPurpose
    (cryptoSchema ``CryptoForm.keyOfPurpose) := cryptoEntry ``CryptoForm.keyOfPurpose

def nonceFromCounterEntry : RegistryEntry ``CryptoForm.nonceFromCounter
    (cryptoSchema ``CryptoForm.nonceFromCounter) := cryptoEntry ``CryptoForm.nonceFromCounter

def nonceFromRandomRowEntry : RegistryEntry ``CryptoForm.nonceFromRandomRow
    (cryptoSchema ``CryptoForm.nonceFromRandomRow) := cryptoEntry ``CryptoForm.nonceFromRandomRow

def cryptoOperationEntry : RegistryEntry ``CryptoForm.cryptoOperation
    (cryptoSchema ``CryptoForm.cryptoOperation) := cryptoEntry ``CryptoForm.cryptoOperation

def ctEqEntry : RegistryEntry ``CryptoForm.ctEq
    (cryptoSchema ``CryptoForm.ctEq) := cryptoEntry ``CryptoForm.ctEq

def wrapEntry : RegistryEntry ``CryptoForm.wrap
    (cryptoSchema ``CryptoForm.wrap) := cryptoEntry ``CryptoForm.wrap

def algorithmFromCompileTimeEntry : RegistryEntry ``CryptoForm.algorithmFromCompileTime
    (cryptoSchema ``CryptoForm.algorithmFromCompileTime) :=
  cryptoEntry ``CryptoForm.algorithmFromCompileTime

def algorithmFromAllowListEntry : RegistryEntry ``CryptoForm.algorithmFromAllowList
    (cryptoSchema ``CryptoForm.algorithmFromAllowList) :=
  cryptoEntry ``CryptoForm.algorithmFromAllowList

end Gabbro.Core.Crypto
