module

public import Core.Sicherheit.Crypto.Checker

@[expose] public section

namespace Gabbro.Core.Crypto

open Gabbro.Core.Ref

/-- The handle used for a constant-time comparison. It names only ordinary data; a key cell is
    never compared this way. -/
def macCap (e : CheckEnv) : Ref.Cap := ⟨e.compared, 0, false, 0⟩

def macEvent (e : CheckEnv) : Ref.Event :=
  ⟨e.ctx, .read, e.compared, .sc, 0, none, 1, 0⟩

/-- The address of a freshly created nonce. -/
def nonceAddr (e : CheckEnv) : Ref.Loc :=
  match e.nonce with
  | some n => n
  | none => 0

/-- The meaning of one form use as a trace of reference steps. A compile-time or allow-list
    choice has no reference step; every other admitted form produces exactly the `.alloc`,
    `.crypto`, `.access` or `.wrap` step that the reference vocabulary provides. A refused form
    has no meaning, so a refusal cannot be hidden by a trace. -/
def meaning : CryptoForm → CheckEnv → List Ref.Step
  | .keyOfPurpose p, e => [.alloc e.ctx e.key.loc 1 keyLabel .key p 0 (fun off => if off < 1 then some (0, 1) else none) false]
  | .nonceFromCounter, e => [.alloc e.ctx (nonceAddr e) 1 0 .nonce 0 0 (fun off => if off < 1 then some (0, 1) else none) false]
  | .nonceFromRandomRow, e => [.alloc e.ctx (nonceAddr e) 1 0 .nonce 0 0 (fun off => if off < 1 then some (0, 1) else none) false]
  | .cryptoOperation p, e => [.crypto e.ctx e.key e.nonce p (algorithmFrom e) 0]
  | .purposeMismatch .., _ => []
  | .ctEq, e => [.access e.ctx (macCap e) (macEvent e) none ctEqCost]
  | .macEquality, _ => []
  | .wrap, e => [.wrap e.ctx e.key e.dest]
  | .algorithmFromCompileTime, _ => []
  | .algorithmFromAllowList, _ => []
  | .algorithmFromOutside, _ => []

/-- The cost of the comparison form is a constant of the form; no value of a MAC or signature
    enters it. -/
def CtEqCostAussage : Prop := ∀ e : CheckEnv, (meaning .ctEq e).map Step.dur = [ctEqCost]

theorem ctEqCostFixed : CtEqCostAussage := by
  intro e
  rfl

/-- The comparison reads only ordinary data, never a key. -/
def CtEqDataAussage : Prop :=
  ∀ e : CheckEnv, checks .ctEq e →
    ∀ cell, e.state.cells e.compared = some cell → cell.kind ≠ .key

theorem ctEqData : CtEqDataAussage := by
  intro e h cell hcell
  cases hc : e.state.cells e.compared with
  | none =>
      simp only [hc, reduceCtorEq] at hcell
  | some c =>
      simp only [hc] at hcell
      cases hcell
      simp only [checks, comparedIsData, hc] at h
      exact h

/-- A crypto step of an admitted use records no outside answer as the algorithm. -/
def CryptoNoOutsideAlgorithmAussage : Prop :=
  ∀ (e : CheckEnv), algorithmAdmissible e →
    match meaning (.cryptoOperation e.purpose) e with
    | [.crypto _ _ _ _ none _] => True
    | _ => False

theorem cryptoNoOutsideAlgorithm : CryptoNoOutsideAlgorithmAussage := by
  intro e h
  have hnone : algorithmFrom e = none := cryptoAlgorithm e h
  simp only [meaning, hnone]

/-- The meaning of an accepted use is one reference step, except for the two compile-time
    algorithm choices, which are invisible in the reference trace. -/
def CryptoMeaningAussage : Prop :=
  ∀ (f : CryptoForm) (e : CheckEnv), checks f e →
    match meaning f e with
    | [] => f = .algorithmFromCompileTime ∨ f = .algorithmFromAllowList
    | [_] => True
    | _ => False

theorem cryptoMeaning : CryptoMeaningAussage := by
  intro f e h
  cases f with
  | keyOfPurpose p => simp only [meaning]
  | nonceFromCounter => simp only [meaning]
  | nonceFromRandomRow => simp only [meaning]
  | cryptoOperation p => simp only [meaning]
  | purposeMismatch k o => exact False.elim h
  | ctEq => simp only [meaning]
  | macEquality => exact False.elim h
  | wrap => simp only [meaning]
  | algorithmFromCompileTime => exact Or.inl rfl
  | algorithmFromAllowList => exact Or.inr rfl
  | algorithmFromOutside => exact False.elim h


/-- A crypto step of an accepted use satisfies the reference hygiene predicate. -/
theorem cryptoStepHygienic (p : Purpose) (e : CheckEnv)
    (hkey : keyUsable e p)
    (hnonce : match e.nonce with | none => True | some _ => nonceFresh e)
    (halg : algorithmAdmissible e) :
    cryptoHygienicAt e.state (.crypto e.ctx e.key e.nonce p (algorithmFrom e) 0) := by
  simp only [cryptoHygienicAt]
  cases hk : e.state.cells e.key.loc with
  | none =>
      simp only [keyUsable, keyCell, hk] at hkey
  | some kc =>
      simp only [keyUsable, keyCell, hk] at hkey
      refine ⟨⟨kc, rfl, hkey.1, hkey.2.1⟩, ?_, ?_⟩
      · exact cryptoAlgorithm e halg
      · intro n hn
        cases hnloc : e.nonce with
        | none =>
            simp only [hnloc, reduceCtorEq] at hn
        | some n0 =>
            simp only [hnloc] at hn
            injection hn with hneq
            subst n
            cases hnc : e.state.cells n0 with
            | none =>
                simp only [nonceFresh, hnloc, hnc] at hnonce
            | some nc =>
                simp only [nonceFresh, hnloc, hnc] at hnonce
                exact ⟨⟨nc, rfl, hnonce.1⟩, hnonce.2⟩

/-- A wrap step of an accepted use satisfies the reference hygiene predicate. -/
theorem wrapStepHygienic (e : CheckEnv) (hkey : keyUsableAny e) :
    cryptoHygienicAt e.state (.wrap e.ctx e.key e.dest) := by
  simp only [cryptoHygienicAt]
  cases hk : e.state.cells e.key.loc with
  | none =>
      simp only [keyUsableAny, keyCell, hk] at hkey
  | some kc =>
      simp only [keyUsableAny, keyCell, hk] at hkey
      exact ⟨kc, rfl, hkey.1⟩

/-- A constant-time comparison step of an accepted use satisfies the reference hygiene predicate. -/
theorem ctEqStepHygienic (e : CheckEnv) (h : checks .ctEq e) :
    cryptoHygienicAt e.state (.access e.ctx (macCap e) (macEvent e) none ctEqCost) := by
  simp only [cryptoHygienicAt, macCap]
  intro cell hcell
  exact ctEqData e h cell hcell

/-- One reference step whose own hygiene predicate holds makes a one-step run hygienic. -/
theorem hygienicSingle (init : Ref.State) (st : Ref.Step)
    (h : cryptoHygienicAt init st) : CryptoHygienic init [st] := by
  intro k t hk
  cases k with
  | zero =>
      simp only [List.getElem?_cons_zero] at hk
      cases hk
      simpa only [State.after, List.take, List.foldl] using h
  | succ k =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hk
      cases hk

/-- An empty meaning cannot violate a trace property. -/
theorem hygienicEmpty (init : Ref.State) : CryptoHygienic init [] := by
  intro k t hk
  simp only [List.getElem?_nil] at hk
  cases hk

end Gabbro.Core.Crypto
