module

public import Core.Lang.M0a.Proofs.Refuted.Text
public import Core.Trusted.Decl.WellFormed

/-
  A computed test of the header of a text whose declarations are given as a list.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The device is one of those that keep a secure and a normal domain apart. -/
def guards : Gabbro.Core.LibAB.Device → Bool
  | .monitor | .rme | .worldGuard | .tdx => true
  | _ => false

/-- The numbers of a recovery atom are words. -/
def atomOk : RecoverAtom → Bool
  | .eq l n | .ne l n | .le l n => decide (l < 2 ^ 64 ∧ n < 2 ^ 64)

/-- The words of a recovery atom lie in the region of `n` words from `b` on. -/
def atomIn (b n : Nat) : RecoverAtom → Bool
  | .eq l _ | .ne l _ => decide (b ≤ l ∧ l < b + n)
  | .le l l' => decide (b ≤ l ∧ l < b + n ∧ b ≤ l' ∧ l' < b + n)

/-- What one declaration has to keep by itself; the header has `h` lines and the text `n`. -/
def lineOk (h n : Nat) : DeclLine → Bool
  | .constTime k => decide (0 < k ∧ k < 2 ^ 64)
  | .budget a b | .memLimit a b | .holdLimit a b | .domain a b | .release a b | .reveal a b | .level a b | .label a b
    | .switch a b | .expected a b => decide (a < 2 ^ 64 ∧ b < 2 ^ 64)
  | .outside c k => decide (c ≠ 0 ∧ c < 2 ^ 64 ∧ k < 2 ^ 64)
  | .row i => decide (i < 2 ^ 64 ∧ ((i % 32 = 4 ∨ i % 32 = 6) → 0 < i / 32) ∧ (i % 32 = 16 → 9 ≤ i / 32) ∧
      (i % 32 = 0 ∨ i % 32 = 1 ∨ i % 32 = 2 ∨ i % 32 = 4 ∨ i % 32 = 6 ∨ i % 32 = 16 ∨ i / 32 = 0 ∨ i = 37 ∨
        i = 45 ∨ i = 54 ∨ i = 56))
  | .recover as => !as.isEmpty && as.all atomOk
  | .deterministic | .opens _ => true
  | .random q ws => decide (0 < ws.sum ∧ ws.length ≤ 2 ^ 64 ∧ q < 2 ^ 64) && ws.all fun w => decide (w < 2 ^ 64)
  | .ends c k p r => decide (0 < k ∧ 0 < r ∧ 0 < p ∧ p ≤ r ∧ c < 2 ^ 64 ∧ k < 2 ^ 64 ∧ r < 2 ^ 64)
  | .terminates k | .endless k | .items k | .os k | .isolated k => decide (k < 2 ^ 64)
  | .privacy q p r => decide (0 < r ∧ r ≤ p ∧ q < 2 ^ 64 ∧ p < 2 ^ 64 ∧ r < 2 ^ 64)
  | .guess q p r k => decide (0 < r ∧ p < r ∧ 0 < k ∧ q < 2 ^ 64 ∧ r < 2 ^ 64 ∧ k < 2 ^ 64)
  | .protocol ch ts => decide (ch < 2 ^ 64) && ts.all fun t => decide (t.1 < 2 ^ 64 ∧ t.2.1 < 2 ^ 64 ∧ t.2.2 < 2 ^ 64)
  | .share d k => decide (0 < k ∧ d < 2 ^ 64 ∧ k < 2 ^ 64)
  | .device dv c ps => decide (c ≠ 0 ∧ c < 2 ^ 64 ∧ (deviceAsks dv = true → ps ≠ []) ∧
      (guards dv = true → (paramsOf ps).secureDom ≠ (paramsOf ps).normalDom) ∧
      ps[1]? ≠ some 0 ∧ ps[6]? ≠ some 0 ∧ ps[7]? ≠ some 0 ∧ ps[10]? ≠ some 0 ∧ ps.length ≤ 12) &&
      ps.all fun x => decide (x < 2 ^ 64)
  | .deviceBase b => decide (b ≠ 0 ∧ b < 2 ^ 64)
  | .session ch q _ ts => decide (ch < 2 ^ 64 ∧ q < 2 ^ 64) &&
      ts.all fun t => decide (t.1 < 2 ^ 64 ∧ t.2.2.1 < 2 ^ 64 ∧ t.2.2.2 < 2 ^ 64)
  | .sends c ns | .asks c ns => decide (c < 2 ^ 64) && ns.all fun x => decide (x < 2 ^ 64)
  | .faults k pt => decide (k < 2 ^ 64 ∧ ∀ o ∈ pt, o < 2 ^ 64)
  | .durable b k => decide (b < 2 ^ 64 ∧ k < 2 ^ 64 ∧ b + k ≤ 2 ^ 64)
  | .entry c l k => decide (0 < k ∧ c + k ≤ 2 ^ 64 ∧ (c = 0 → k = 1) ∧ h ≤ l ∧ l < n ∧ c < 2 ^ 64 ∧ l < 2 ^ 64)
  | .channel k p l => decide (k < 2 ^ 64 ∧ p < 2 ^ 64 ∧ l < 2 ^ 64)

/-- The label of the answers to question `q`, from the declarations. -/
def labelIn (ds : List DeclLine) (q : Nat) : Nat :=
  ds.foldl (fun n d => match d with | .label q' m => if q' = q then m else n | _ => n) 0 |||
    (ds.foldl (fun o d => match d with | .channel n' p l => if n' = q then some (p, l) else o | _ => o)
      (none : Option (Ctx × Nat))).elim 0 Prod.snd

/-- What two declarations have to keep together. -/
def pairOk (ds : List DeclLine) (d e : DeclLine) : Bool :=
  (match d with
    | .entry c _ k => e.names.all fun q => decide (c ≤ q.1 → q.1 < c + k → q.1 = c ∧ (1 < k → q.2 = true))
    | _ => true) &&
  match d, e with
  | .device _ c _, .outside c' _ | .device _ c _, .entry c' _ _ | .entry c _ _, .outside c' _ => decide (c ≠ c')
  | .device a c ps, .device b c' qs =>
    decide (a.ctorIdx ≠ b.ctorIdx ∨ c ≠ c' → deviceAsks a = true → deviceAsks b = true →
      (paramsOf ps).qbase % Nat.gcd (max 1 (paramsOf ps).stride) (max 1 (paramsOf qs).stride) ≠
        (paramsOf qs).qbase % Nat.gcd (max 1 (paramsOf ps).stride) (max 1 (paramsOf qs).stride))
  | .entry c l _, .entry c' l' _ => decide (l = l' → c = c')
  | .constTime k, .row i => decide ((i % 32 = 6 → i / 32 = k) ∧ (i % 32 = 4 → k ≤ i / 32))
  | .row i, .row j => decide ((i % 32 = 6 → j % 32 = 6 → i / 32 = j / 32) ∧ (i % 32 = 6 → j % 32 = 4 → i / 32 ≤ j / 32))
  | .privacy q _ _, .random q' _ => decide (q ≠ q')
  | .privacy q _ _, .outside _ k | .guess q _ _ _, .outside _ k => decide (¬ Flows (labelIn ds q) k)
  | _, _ => true

/-- What a declaration needs of the others. -/
def needOk (ds : List DeclLine) : DeclLine → Bool
  | .row i => decide (i % 32 = 6) == false || ds.any fun | .constTime _ => true | _ => false
  | .guess q _ _ _ => decide (¬ Flows (labelIn ds q) 0) && ds.any fun | .random q' _ => q' == q | _ => false
  | .privacy q _ _ => decide (¬ Flows (labelIn ds q) 0)
  | .channel _ p l => ds.any fun | .outside c k => c == p && decide (Flows l k) | _ => false
  | .sends c _ => ds.any fun | .asks c' _ => c' == c | _ => false
  | .asks c _ => ds.any fun | .sends c' _ => c' == c | _ => false
  | .recover as => ds.any fun | .durable b n => decide (0 < n) && as.all (atomIn b n) | _ => false
  | _ => true

/-- Pairs that differ. -/
def differ : List (Nat × Nat) → Bool
  | [] => true
  | a :: l => l.all (fun b => decide (a ≠ b)) && differ l

/-- The test of a header `ds` of a text with `n` lines. -/
def headOk (ds : List DeclLine) (n : Nat) : Bool :=
  !ds.isEmpty && ds.all (lineOk ds.length n) && ds.all (fun d => ds.all (pairOk ds d)) && ds.all (needOk ds) &&
    differ (ds.filterMap DeclLine.key)

/-- The test of the instructions `ss` behind a header of `h` lines: registers are numbers, no allocation without a
    status, and what follows an instruction stands in the text. -/
def codeOk (h : Nat) (ss : List Stmt) : Bool :=
  (List.range ss.length).all fun i => match ss[i]? with
    | some s => (stmtOperands s).all isNumber && (match s with | .alloc .. => false | _ => true) &&
        ((elaborateStmt [] s).succs (h + i)).all fun q => decide (h ≤ q ∧ q < h + ss.length)
    | none => true

end Gabbro.Core.Lang.M0a
