module

public import Core.Ast.Program.Comparison.Common

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

namespace StatementComparison

  local macro "deny_statement" equality:ident : tactic =>
    `(tactic|
      (exfalso
       first
       | (cases (List.cons.inj $equality).1; done)
       | (cases (List.cons.inj (List.cons.inj $equality).2).1; done)
       | (cases (List.cons.inj (List.cons.inj (List.cons.inj $equality).2).2).1; done)
       | cases (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj $equality).2).2).2).1))

theorem emit (channel : Nat) (value : Local scope (.int lo hi)) (visible : value.visible)
    (other : StmtReads result scope
      (keyword "emit" :: .natural channel :: comma :: .word value.binding.name.val :: semicolon :: rest) b suffix) :
    (⟨scope, .emit channel value visible⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "emit" :: Token.natural channel :: comma ::
    .word value.binding.name.val :: semicolon :: rest) = tokens at other
  cases other with
  | emit otherChannel otherValue otherVisible =>
    have channelEq := Token.natural.inj (List.cons.inj (List.cons.inj eq).2).1
    have tail := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).2
    have sameValue := Local.visible_unique value otherValue visible otherVisible
      (Token.word.inj (List.cons.inj tail).1)
    cases channelEq
    cases sameValue
    exact ⟨rfl, (List.cons.inj (List.cons.inj tail).2).2⟩
  | directCall callRead => cases callRead; deny_statement eq
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

theorem release (channel : Nat) (value : Local scope (.int lo hi)) (visible : value.visible)
    (projection : ReleaseProjektion) (domain : projection.eingang = (lo, hi))
    (read : ReleaseProjektionReads lo hi input projection (semicolon :: rest))
    (other : StmtReads result scope
      (keyword "release" :: .natural channel :: comma :: .word value.binding.name.val :: comma :: input) b suffix) :
    (⟨scope, .release channel value visible projection domain⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "release" :: Token.natural channel :: comma ::
    .word value.binding.name.val :: comma :: input) = tokens at other
  cases other with
  | release otherChannel otherValue otherVisible otherProjection otherDomain otherRead =>
    have channelEq := Token.natural.inj (List.cons.inj (List.cons.inj eq).2).1
    have tail := (List.cons.inj (List.cons.inj (List.cons.inj eq).2).2).2
    have sameValue := Local.visible_unique value otherValue visible otherVisible
      (Token.word.inj (List.cons.inj tail).1)
    cases channelEq
    cases sameValue
    cases (List.cons.inj (List.cons.inj tail).2).2
    obtain ⟨rfl, sameRest⟩ := read.deterministic otherRead
    exact ⟨rfl, (List.cons.inj sameRest).2⟩
  | directCall callRead => cases callRead; cases (List.cons.inj (List.cons.inj eq).2).1
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> cases (List.cons.inj eq).1
  | assignVar | assignField => cases (List.cons.inj (List.cons.inj eq).2).1
  | _ =>
    exfalso
    exact (of_decide_eq_false rfl) (List.cons.inj eq).1

theorem access (accessRead : AccessReads scope input ⟨after, form⟩ rest)
    (accessDet : ∀ {b suffix}, AccessReads scope input b suffix →
      (⟨after, form⟩ : AccessStatement scope) = b ∧ rest = suffix)
    (other : StmtReads result scope (keyword "mem" :: input) b suffix) :
    (⟨after, .access form⟩ : Statement result scope) = b ∧ rest = suffix := by
  generalize eq : (keyword "mem" :: input) = tokens at other
  cases other with
  | access otherRead =>
    cases (List.cons.inj eq).2
    obtain ⟨sameForm, sameRest⟩ := accessDet otherRead
    cases sameForm
    exact ⟨rfl, sameRest⟩
  | assignVar _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at accessRead
    cases accessRead
  | assignField _ _ _ _ _ _ _ _ =>
    rw [(List.cons.inj eq).2] at accessRead
    cases accessRead
  | directCall callRead =>
    cases callRead
    rename_i call _ _
    exact (callNotReserved call "mem" memReserved eq.symm).elim
  | letOption mutable _ _ _ _ _ _ => cases mutable <;> deny_statement eq
  | _ => deny_statement eq

end StatementComparison

end Gabbro.Core.Ast
