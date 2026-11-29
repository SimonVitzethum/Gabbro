module

public import Core.Sicherheit.Crypto.Syntax

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref

/-- The checker's decision for one use of a form. It is a Prop with a synthesized decision
    procedure; `accepts` is the Bool the checker returns. A false clause is a refusal with the
    violated rule as its reason, never a warning and never a duty of the program's author. -/
def checks : CryptoForm → CheckEnv → Prop
  | .keyOfPurpose p, e => keyUsable e p
  | .nonceFromCounter, e => e.source = .counter
  | .nonceFromRandomRow, e => e.source = .randomRow
  | .cryptoOperation p, e =>
      keyUsable e p ∧
        (match e.nonce with
          | none => True
          | some _ => nonceFresh e) ∧
        algorithmAdmissible e
  | .purposeMismatch .., _ => False
  | .ctEq, e => comparedIsData e
  | .macEquality, _ => False
  | .wrap, e => keyUsableAny e ∧ wrapTarget e
  | .algorithmFromCompileTime, e => e.algorithmOrigin = .compileTime
  | .algorithmFromAllowList, e => e.algorithmOrigin = .allowList ∧ e.algorithmAllowed = true
  | .algorithmFromOutside, _ => False

local instance keyUsableDec (e : CheckEnv) (p : Purpose) : Decidable (keyUsable e p) := by
  cases hk : keyCell e with
  | none => simp only [keyUsable, hk]; infer_instance
  | some cell => simp only [keyUsable, hk]; infer_instance

local instance keyUsableAnyDec (e : CheckEnv) : Decidable (keyUsableAny e) := by
  cases hk : keyCell e with
  | none => simp only [keyUsableAny, hk]; infer_instance
  | some cell => simp only [keyUsableAny, hk]; infer_instance

local instance nonceFreshDec (e : CheckEnv) : Decidable (nonceFresh e) := by
  cases hn : e.nonce with
  | none => simp only [nonceFresh, hn]; infer_instance
  | some n =>
      cases hc : e.state.cells n with
      | none => simp only [nonceFresh, hn, hc]; infer_instance
      | some cell => simp only [nonceFresh, hn, hc]; infer_instance

local instance wrapTargetDec (e : CheckEnv) : Decidable (wrapTarget e) := by
  cases hc : e.state.cells e.dest with
  | none => simp only [wrapTarget, hc]; infer_instance
  | some cell => simp only [wrapTarget, hc]; infer_instance

local instance comparedIsDataDec (e : CheckEnv) : Decidable (comparedIsData e) := by
  cases hc : e.state.cells e.compared with
  | none => simp only [comparedIsData, hc]; infer_instance
  | some cell => simp only [comparedIsData, hc]; infer_instance

local instance algorithmAdmissibleDec (e : CheckEnv) : Decidable (algorithmAdmissible e) := by
  cases ho : e.algorithmOrigin <;> simp only [algorithmAdmissible, ho] <;> infer_instance

local instance cryptoNonceDec (e : CheckEnv) :
    Decidable (match e.nonce with | none => True | some _ => nonceFresh e) := by
  cases hn : e.nonce <;> simp only [hn] <;> infer_instance

instance (f : CryptoForm) (e : CheckEnv) : Decidable (checks f e) := by
  cases f <;> simp only [checks] <;> infer_instance

/-- The checker's answer. Decided completely from the written form and the reference facts. -/
def accepts (f : CryptoForm) (e : CheckEnv) : Bool := decide (checks f e)

/-- A plain equality on a MAC or signature value is always refused; the only admitted comparison
    is `ct_eq`, whose meaning has a value-independent fixed cost. -/
def MacEqualityRefusedAussage : Prop := ∀ e : CheckEnv, ¬ checks .macEquality e

theorem macEquality_refused : MacEqualityRefusedAussage := by
  intro e h
  exact h

/-- An outside answer never chooses an algorithm. -/
def OutsideAlgorithmRefusedAussage : Prop := ∀ e : CheckEnv, ¬ checks .algorithmFromOutside e

theorem outsideAlgorithm_refused : OutsideAlgorithmRefusedAussage := by
  intro e h
  exact h

/-- Purposes never mix: a key of one purpose is never used by an operation of another. -/
def PurposeMismatchRefusedAussage : Prop :=
  ∀ (keyPurpose operationPurpose : Purpose) (e : CheckEnv), ¬ checks (.purposeMismatch keyPurpose operationPurpose) e

theorem purposeMismatch_refused : PurposeMismatchRefusedAussage := by
  intro kp op e h
  exact h

/-- A crypto operation uses a live key of the purpose named by its type. -/
def CryptoPurposeAussage : Prop :=
  ∀ (p : Purpose) (e : CheckEnv), checks (.cryptoOperation p) e → keyUsable e p

theorem cryptoPurpose : CryptoPurposeAussage := by
  intro p e h
  exact h.1

/-- The checker's Bool and its decision agree. -/
def CryptoDecisionAussage : Prop :=
  ∀ (f : CryptoForm) (e : CheckEnv), accepts f e = true ↔ checks f e

theorem cryptoDecision : CryptoDecisionAussage := by
  intro f e
  simp only [accepts, decide_eq_true_eq]

/-- Every admitted algorithm source has no outside answer in the meaning. -/
def CryptoAlgorithmAussage : Prop :=
  ∀ (e : CheckEnv), algorithmAdmissible e → algorithmFrom e = none

theorem cryptoAlgorithm : CryptoAlgorithmAussage := by
  intro e h
  cases horigin : e.algorithmOrigin with
  | compileTime => simp only [algorithmFrom, horigin]
  | allowList => simp only [algorithmFrom, horigin]
  | outside =>
      simp only [algorithmAdmissible, horigin] at h
      exact False.elim (h.1 rfl)

/-- A key reaches low storage only through `wrap`, and the wrapped value is released at the low
    label. No other form writes a key cell as data. -/
def CryptoFlowAussage : Prop :=
  ∀ e : CheckEnv, checks .wrap e → keyUsableAny e ∧ wrapTarget e ∧ e.wrappedLabel = 0

theorem cryptoFlow : CryptoFlowAussage := by
  intro e h
  cases hc : e.state.cells e.dest with
  | none =>
      simp only [checks, wrapTarget, hc] at h
      exact False.elim h.2
  | some cell =>
      simp only [checks, wrapTarget, hc] at h
      refine ⟨h.1, ?_, h.2.2⟩
      simp only [wrapTarget, hc]
      exact h.2

/-- The complete decision packet of the checker: the Bool agrees with the decided rule, the three
    misspellings are refused, a crypto use keeps its key purpose, and the algorithm never comes
    from an outside answer. -/
def CryptoCheckerAussage : Prop :=
  CryptoDecisionAussage ∧ MacEqualityRefusedAussage ∧ OutsideAlgorithmRefusedAussage ∧
  PurposeMismatchRefusedAussage ∧ CryptoPurposeAussage ∧ CryptoAlgorithmAussage ∧ CryptoFlowAussage

end Gabbro.Core.Crypto
