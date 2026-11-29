module

public import Core.Sicherheit.Crypto.Proofs.Sat

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref Gabbro.Core.Waechter

private theorem cryptoSyntax : CryptoSyntaxAussage := by
  intro f
  exact ⟨cryptoFormCode f, rfl⟩

private theorem cryptoOrigin : CryptoOriginAussage := by
  intro f
  cases f <;> simp only [cryptoInventoryKey, or_true, true_or]

private theorem cryptoChecker : CryptoCheckerAussage := by
  exact ⟨cryptoDecision, macEquality_refused, outsideAlgorithm_refused,
    purposeMismatch_refused, cryptoPurpose, cryptoAlgorithm, cryptoFlow⟩

private theorem cryptoPurity : CryptoPurityAussage := by
  intro f e st hmem
  cases f with
  | keyOfPurpose p =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      rfl
  | nonceFromCounter =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      rfl
  | nonceFromRandomRow =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      rfl
  | cryptoOperation p =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      rfl
  | purposeMismatch k o =>
      simp only [meaning, List.not_mem_nil] at hmem
  | ctEq =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      rfl
  | macEquality =>
      simp only [meaning, List.not_mem_nil] at hmem
  | wrap =>
      simp only [meaning, List.mem_singleton] at hmem
      subst st
      rfl
  | algorithmFromCompileTime =>
      simp only [meaning, List.not_mem_nil] at hmem
  | algorithmFromAllowList =>
      simp only [meaning, List.not_mem_nil] at hmem
  | algorithmFromOutside =>
      simp only [meaning, List.not_mem_nil] at hmem

private theorem cryptoRefinement : CryptoRefinementAussage := by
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

private theorem cryptoElse : CryptoElseAussage := by
  intro f e hf
  cases f with
  | keyOfPurpose p =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | nonceFromCounter =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | nonceFromRandomRow =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | cryptoOperation p =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | purposeMismatch k o => rfl
  | ctEq =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | macEquality => rfl
  | wrap =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | algorithmFromCompileTime =>
      simp only [admittedForm] at hf
      exact False.elim hf
  | algorithmFromAllowList =>
      simp only [admittedForm] at hf
      exact False.elim hf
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
      simp only [cryptoHygienicAt]
      cases hkey : e.state.cells e.key.loc with
      | none =>
          simp only [checks, keyUsable, keyCell, hkey] at h
          exact False.elim h.1
      | some kc =>
          simp only [checks, keyUsable, keyCell, hkey] at h
          have hkeyOk := h.1
          have hnonceChk := h.2.1
          have halg := h.2.2
          refine ⟨⟨kc, hkey, hkeyOk.1, hkeyOk.2.1⟩, ?_, ?_⟩
          · exact cryptoAlgorithm e halg
          · intro n hn
            cases hnloc : e.nonce with
            | none =>
                simp only [hnloc, reduceCtorEq] at hn
                exact False.elim hn
            | some n' =>
                simp only [hnloc] at hn
                cases hn
                simp only [nonceFresh, hnloc] at hnonceChk
                cases hncell : e.state.cells n' with
                | none =>
                    simp only [hncell] at hnonceChk
                    exact False.elim hnonceChk
                | some nc =>
                    simp only [hncell] at hnonceChk
                    exact ⟨⟨nc, hncell, hnonceChk.1⟩, hnonceChk.2⟩
  | purposeMismatch k o => exact False.elim h
  | ctEq =>
      apply hygienicSingle
      simp only [meaning, cryptoHygienicAt, macCap]
      intro cell hcell
      exact ctEqData e h cell hcell
  | macEquality => exact False.elim h
  | wrap =>
      apply hygienicSingle
      simp only [cryptoHygienicAt]
      cases hkey : e.state.cells e.key.loc with
      | none =>
          simp only [checks, keyUsableAny, keyCell, hkey] at h
          exact False.elim h.1
      | some kc =>
          simp only [checks, keyUsableAny, keyCell, hkey] at h
          exact ⟨kc, hkey, h.1⟩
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
