import GrammarOfStatements
import Framed
/-! # The names in what was read are tokens -/
open Spec Prog Source Grammar

namespace Same

def Small (ts : List Tree) : Prop := ∀ x ∈ variablesOf ts, x < desk.TOKENS

theorem name_small {D : Prog.desk.Desk} {i : Int} (h : kind D.t i = Prog.desk.NAME) : i < desk.TOKENS := by
  apply Classical.byContradiction; intro h1
  unfold kind Prog.«parse.read».kind at h
  rw [ite_eq_left (by omega : i ≥ D.t.tokens ∨ i ≥ desk.TOKENS)] at h
  exact absurd (show desk.END = desk.NAME from h) (by decide)

theorem same_tokens {T : Prog.desk.Tables} {a b : Int} (h : Prog.desk.same T a b = true) : a < desk.TOKENS ∧ b < desk.TOKENS := by
  apply Classical.byContradiction; intro h1
  have h2 : a ≥ desk.TOKENS ∨ b ≥ desk.TOKENS := by omega
  unfold Prog.desk.same at h
  dsimp only at h
  rw [ite_eq_left h2] at h
  exact nomatch h
theorem known_token {D : Prog.desk.Desk} {L : Env} {i : Int} (h : known D L i = true) : i < desk.TOKENS := by
  unfold known at h
  obtain ⟨x, -, hx⟩ := List.any_eq_true.mp h
  exact (same_tokens hx).2
theorem own_small {D : Prog.desk.Desk} {L : Env} {i : Int} (h : lent D L i = true) : i < desk.TOKENS := by
  unfold lent at h
  split at h
  case h_1 x e => exact (same_tokens (List.find?_some (p := fun x : Int × Bool => Prog.desk.same D.t x.1 i) e)).2
  case h_2 => exact nomatch h
theorem sign_row (s : Fin 18) : source.PLUS + (s.val : Int) ≠ source.VARIABLE := by revert s; decide
theorem codes_small : ∀ cs : List Int, Small (cs.map (leaf source.CODE))
  | [] => fun _ h => nomatch h
  | c :: cs => by
    intro x hx
    refine codes_small cs x ?_
    unfold variablesOf at hx ⊢
    rw [show nodesOf ((c :: cs).map (leaf source.CODE)) = .node source.CODE c [] :: nodesOf (cs.map (leaf source.CODE)) from rfl, List.filterMap_cons] at hx
    exact hx

theorem small_nil : Small [] := fun _ h => nomatch h
theorem small_cons {t : Tree} {ts : List Tree} (h : Small [t]) (g : Small ts) : Small (t :: ts) := by
  intro x hx
  unfold variablesOf at hx
  rw [show nodesOf (t :: ts) = nodes t ++ nodesOf ts by rw [nodesOf], List.filterMap_append] at hx
  rcases List.mem_append.mp hx with hx | hx
  · refine h x ?_
    unfold variablesOf
    rw [show nodesOf [t] = nodes t from List.append_nil _]; exact hx
  · exact g x hx
theorem small_node {r v : Int} {ks : List Tree} (hr : r ≠ source.VARIABLE) (h : Small ks) : Small [.node r v ks] := by
  intro x hx
  unfold variablesOf at hx
  rw [show nodesOf [.node r v ks] = .node r v ks :: nodesOf ks from List.append_nil _, List.filterMap_cons] at hx
  split at hx
  case h_1 => exact h x hx
  case h_2 e => exact nomatch (ite_eq_right hr).symm.trans e
theorem small_variable {i : Int} (h : i < desk.TOKENS) : Small [leaf source.VARIABLE i] := by
  intro x hx
  obtain rfl : x = i := by
    unfold leaf variablesOf at hx
    rw [show nodesOf [.node source.VARIABLE i []] = [.node source.VARIABLE i []] from List.append_nil _] at hx
    exact List.mem_singleton.mp hx
  exact h

theorem exprTrees_values : ∀ es : List Expr, (es.map Arg.value).map Arg.tree = exprTrees es
  | [] => rfl
  | e :: es => by rw [List.map_cons, List.map_cons, exprTrees_values es]; rfl

variable {D : Prog.desk.Desk} {L : Env}

theorem variable_small {i : Int} (h : i < desk.TOKENS) : Small [(variable_ i).tree] :=
  small_node (by decide) (small_cons (small_node (by decide) (small_cons (small_variable h) small_nil)) small_nil)

mutual
theorem _root_.Grammar.ExprAt.small : ∀ {i e j}, ExprAt D L i e j → Small [e.tree]
  | _, _, _, .of a b => by unfold Expr.tree partTrees; exact small_node (by decide) (small_cons a.small b.small)
termination_by structural _ _ _ h => h
theorem _root_.Grammar.RestAt.small : ∀ {b i ps j}, RestAt D L b i ps j → Small (partTrees ps)
  | _, _, _, _, .stop _ _ => small_nil
  | _, _, _, _, .cast _ _ c => c.small
  | _, _, _, _, .claim _ _ c d => by
    unfold partTrees partTrees
    exact small_cons (by unfold Part.tree; exact small_node (sign_row _) small_nil) (small_cons c.small d.small)
  | _, _, _, _, .sign _ _ _ c d => by
    unfold partTrees partTrees
    exact small_cons (by unfold Part.tree; exact small_node (sign_row _) small_nil) (small_cons c.small d.small)
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.PartAt.small : ∀ {i p j}, PartAt D L i p j → Small [p.tree]
  | _, _, _, .not _ a => by unfold Part.tree; exact small_node (by decide) a.small
  | _, _, _, .borrow _ _ a => a.small
  | _, _, _, .borrowed _ _ a => by unfold Part.tree; exact a.small
  | _, _, _, .number _ _ => by unfold Part.tree; exact small_node (by decide) small_nil
  | _, _, _, .letter _ _ => by unfold Part.tree; exact small_node (by decide) small_nil
  | _, _, _, .text (cs := cs) _ _ => by unfold Part.tree; exact small_node (by decide) (codes_small cs)
  | _, _, _, .group _ a _ => by unfold Part.tree; exact small_node (by decide) a.small
  | _, _, _, .one _ a _ => by unfold Part.tree exprTrees exprTrees; exact small_node (by decide) a.small
  | _, _, _, .array _ a _ b => by unfold Part.tree exprTrees; exact small_node (by decide) (small_cons a.small b.small)
  | _, _, _, .repeated _ a _ b _ => by unfold Part.tree; exact small_node (by decide) (small_cons a.small b.small)
  | _, _, _, .case _ _ _ => by unfold Part.tree exprTrees; exact small_node (by decide) small_nil
  | _, _, _, .cases _ _ _ a => by unfold Part.tree; exact small_node (by decide) a.small
  | _, _, _, .yes _ _ => by unfold Part.tree; exact small_node (by decide) small_nil
  | _, _, _, .no _ _ _ => by unfold Part.tree; exact small_node (by decide) small_nil
  | _, _, _, .place _ _ _ _ _ a => by unfold Part.tree; exact a.small
  | _, _, _, .made _ _ _ _ _ a => by unfold Part.tree; exact small_node (by decide) a.small
  | _, _, _, .call _ _ _ _ _ _ a => by
    unfold Part.tree; have := a.small; rw [exprTrees_values] at this; exact small_node (by decide) this
termination_by structural _ _ _ h => h
theorem _root_.Grammar.ListAt.small : ∀ {t i es j}, ListAt D L t i es j → Small (exprTrees es)
  | _, _, _, _, .done _ => small_nil
  | _, _, _, _, .more _ a _ b => by unfold exprTrees; exact small_cons a.small b.small
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.FieldsAt.small : ∀ {i fs j}, FieldsAt D L i fs j → Small (fieldTrees fs)
  | _, _, _, .done _ => small_nil
  | _, _, _, .named _ _ a _ b => by unfold fieldTrees; exact small_cons (small_node (by decide) a.small) b.small
  | _, _, _, .short a _ _ _ _ b => by
    unfold fieldTrees; exact small_cons (small_node (by decide) (variable_small (name_small a))) b.small
termination_by structural _ _ _ h => h
theorem _root_.Grammar.PlaceAt.small : ∀ {i p j}, PlaceAt D L i p j → Small [p.tree]
  | _, _, _, .constant _ _ a => by
    unfold Place.tree; exact small_node (by decide) (small_cons (small_node (by decide) small_nil) a.small)
  | _, _, _, .name _ _ a b => by
    unfold Place.tree; exact small_node (by decide) (small_cons (small_variable (name_small a)) b.small)
termination_by structural _ _ _ h => h
theorem _root_.Grammar.StepsAt.small : ∀ {i ss j}, StepsAt D L i ss j → Small (stepTrees ss)
  | _, _, _, .stop _ _ => small_nil
  | _, _, _, .field _ _ _ a => by
    unfold stepTrees; exact small_cons (by unfold Step.tree; exact small_node (by decide) small_nil) a.small
  | _, _, _, .index _ a _ b => by
    unfold stepTrees; exact small_cons (by unfold Step.tree; exact small_node (by decide) a.small) b.small
  | _, _, _, .range _ a _ b _ c => by
    unfold stepTrees; exact small_cons (by unfold Step.tree; exact small_node (by decide) (small_cons a.small b.small)) c.small
termination_by structural _ _ _ h => h
theorem _root_.Grammar.CallAt.small : ∀ {i f as j}, CallAt D L i f as j → Small (as.map Arg.tree)
  | _, _, _, _, .of _ a => a.small
termination_by structural _ _ _ _ h => h
theorem _root_.Grammar.ArgsAt.small : ∀ {p b i as j}, ArgsAt D L p b i as j → Small (as.map Arg.tree)
  | _, _, _, _, _, .done _ => small_nil
  | _, _, _, _, _, .value _ _ _ a _ b => by rw [List.map_cons]; exact small_cons a.small b.small
  | _, _, _, _, _, .lent _ _ _ _ _ a _ b => by
    rw [List.map_cons]; exact small_cons (small_node (by decide) a.small) b.small
termination_by structural _ _ _ _ _ h => h
theorem _root_.Grammar.ValueAt.small : ∀ {i e j}, ValueAt D L i e j → Small [e.tree]
  | i, _, _, .own a b => variable_small (own_small b)
  | _, _, _, .of _ a => a.small
termination_by structural _ _ _ h => h
theorem _root_.Grammar.ChangedAt.small : ∀ {i s j}, ChangedAt D L i s j → Small [s.tree]
  | _, _, _, .of _ _ a => a.small
termination_by structural _ _ _ h => h
end
end Same
