module

public import Core.Sicherheit.Crypto.Meaning
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref Gabbro.Core.Waechter

/-- The main statement: when the checker accepts a use, the steps its meaning produces satisfy the
    reference property `cryptoHygienicAt` at every step. The reference files are not changed. -/
def CryptoFormsHygienicAussage : Prop :=
  ∀ (f : CryptoForm) (e : CheckEnv), checks f e → CryptoHygienic e.state (meaning f e)

/-- Every form has a stable registry number. -/
def CryptoSyntaxAussage : Prop := ∀ f : CryptoForm, ∃ n : Nat, cryptoFormCode f = n

/-- Every form names one of the inventoried B36 source forms. -/
def CryptoOriginAussage : Prop :=
  ∀ f : CryptoForm,
    cryptoInventoryKey f = "further.crypto.key" ∨
    cryptoInventoryKey f = "further.crypto.nonce" ∨
    cryptoInventoryKey f = "further.crypto.operation" ∨
    cryptoInventoryKey f = "further.crypto.ctEq" ∨
    cryptoInventoryKey f = "further.crypto.wrap" ∨
    cryptoInventoryKey f = "further.crypto.algorithm"

/-- A use has at most one reference step. -/
def CryptoTotalAussage : Prop := ∀ f e, (meaning f e).length ≤ 1

/-- Whether a reference step is an outside question or answer. -/
def sendsOrReceives : Ref.Step → Bool
  | .send .. | .recv .. => true
  | _ => false

/-- No form produces an outside question, answer or output in the reference trace. -/
def CryptoPurityAussage : Prop :=
  ∀ f e st, st ∈ meaning f e → sendsOrReceives st = false

/-- An accepted use produces exactly the steps of its form; compile-time choices are invisible. -/
def CryptoRefinementAussage : Prop :=
  ∀ f e, checks f e →
    (meaning f e).length =
      match f with
      | .algorithmFromCompileTime | .algorithmFromAllowList => 0
      | _ => 1

/-- A refused spelling has no meaning at all. -/
def CryptoElseAussage : Prop :=
  ∀ f e, admittedForm f = false → meaning f e = []

/-- The premises of every form's theorem can hold together, and a refused form has a witness that
    the checker refuses. No compiler run and no witness evaluation is involved. -/
def CryptoSatisfiableAussage : Prop :=
  (∀ f : CryptoForm, admittedForm f = true → ∃ e : CheckEnv, checks f e) ∧
  ∀ f : CryptoForm, admittedForm f = false → ∃ e : CheckEnv, ¬ checks f e

/-- The typed registry packet of the family. Each admitted form carries the same proved packet;
    a refused form is registered as an open decision with a pinned refusal proposition. -/
def cryptoSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, {
    realization := .surface CryptoSyntaxAussage CryptoOriginAussage CryptoOriginAussage
    acceptanceRule := CryptoCheckerAussage ∧ CryptoFormsHygienicAussage
    idealRule := CryptoMeaningAussage
    unitsAndCommutation := CryptoPurityAussage
    implementationRule := CryptoRefinementAussage
    preservation := CryptoElseAussage ∧ CryptoFlowAussage
    jointlySatisfiable := CryptoSatisfiableAussage }⟩

end Gabbro.Core.Crypto
