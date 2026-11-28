module

public import Core.Ast.LowLevel.Mem.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog

private theorem virtClause_head {a b : VirtInterceptClause} {as bs : List Token}
    (eq : (virtClausePrint a).map PrintedToken.value ++ as =
      (virtClausePrint b).map PrintedToken.value ++ bs) : a = b := by
  cases a <;> cases b <;> try rfl
  case ports.ports first limit first' limit' =>
    have rest := (List.cons.inj eq).2
    have lo : Token.natural first = .natural first' := (List.cons.inj rest).1
    have hi : Token.natural limit = .natural limit' :=
      (List.cons.inj (List.cons.inj (List.cons.inj rest).2).2).1
    cases lo
    cases hi
    rfl
  all_goals
    have head := congrArg List.head? eq
    simp only [virtClausePrint, List.map_cons, List.cons_append, List.head?_cons, lowWord,
      word, Identifier.print, PrintedToken.unquoted, Option.some.injEq, Token.word.injEq,
      List.cons.injEq, String.reduceToList, Char.reduceEq, false_and, and_false] at head

private theorem virtClauseTokens_ne_nil (clause : VirtInterceptClause) (rest : List Token) :
    (virtClausePrint clause).map PrintedToken.value ++ rest ≠ [] := by
  cases clause <;> intro eq <;> cases eq

private theorem virtClausesPrint_inj {a b : List VirtInterceptClause}
    (eq : (virtClausesPrint a).map PrintedToken.value =
      (virtClausesPrint b).map PrintedToken.value) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases ys with
      | nil => exact (virtClauseTokens_ne_nil y [] (List.append_nil _ ▸ eq.symm)).elim
      | cons z zs =>
        simp only [virtClausesPrint, List.map_append, List.map_cons] at eq
        exact (virtClauseTokens_ne_nil y _ eq.symm).elim
  | cons x xs ih =>
    cases b with
    | nil =>
      cases xs with
      | nil => exact (virtClauseTokens_ne_nil x [] (List.append_nil _ ▸ eq)).elim
      | cons z zs =>
        simp only [virtClausesPrint, List.map_append, List.map_cons] at eq
        exact (virtClauseTokens_ne_nil x _ eq).elim
    | cons y ys =>
      cases xs with
      | nil =>
        cases ys with
        | nil =>
          exact congrArg (fun clause => [clause]) (virtClause_head (as := []) (bs := [])
            (by simpa only [virtClausesPrint, List.append_nil] using eq))
        | cons z zs =>
          have aligned : (virtClausePrint x).map PrintedToken.value ++ [] =
              (virtClausePrint y).map PrintedToken.value ++
                printComma.value :: (virtClausesPrint (z :: zs)).map PrintedToken.value := by
            simpa only [virtClausesPrint, List.map_append, List.map_cons, List.append_nil] using eq
          cases virtClause_head aligned
          cases List.append_cancel_left aligned
      | cons z zs =>
        cases ys with
        | nil =>
          have aligned : (virtClausePrint x).map PrintedToken.value ++
                printComma.value :: (virtClausesPrint (z :: zs)).map PrintedToken.value =
              (virtClausePrint y).map PrintedToken.value ++ [] := by
            simpa only [virtClausesPrint, List.map_append, List.map_cons, List.append_nil] using eq
          cases virtClause_head aligned
          cases List.append_cancel_left aligned
        | cons w ws =>
          simp only [virtClausesPrint, List.map_append, List.map_cons] at eq
          cases virtClause_head eq
          rw [ih (List.cons.inj (List.append_cancel_left eq)).2]

theorem vmNewPrint_injective {space other : Identifier} {clauses more : List VirtInterceptClause}
    (eq : (vmNewPrint space clauses).map PrintedToken.value =
      (vmNewPrint other more).map PrintedToken.value) : space = other ∧ clauses = more := by
  simp only [vmNewPrint, List.map_append, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.cons.injEq, Identifier.print] at eq
  refine ⟨Subtype.ext ?_, virtClausesPrint_inj (List.append_cancel_right eq.2.2.2.2.2.2.2.2)⟩
  exact Token.word.inj eq.2.2.2.2.1

theorem vmVcpuPrint_injective {vm other : Identifier} {id pc width id' pc' width' : Nat}
    (eq : (vmVcpuPrint vm id pc width).map PrintedToken.value =
      (vmVcpuPrint other id' pc' width').map PrintedToken.value) :
    vm = other ∧ id = id' ∧ pc = pc' ∧ width = width' := by
  have receiver : some (Token.word vm.val) = some (.word other.val) :=
    congrArg (fun tokens : List Token => tokens[0]?) eq
  have cpuId : some (Token.natural id) = some (.natural id') :=
    congrArg (fun tokens : List Token => tokens[4]?) eq
  have programCounter : some (Token.natural pc) = some (.natural pc') :=
    congrArg (fun tokens : List Token => tokens[8]?) eq
  have bits : some (Token.natural width) = some (.natural width') :=
    congrArg (fun tokens : List Token => tokens[12]?) eq
  exact ⟨Subtype.ext (Token.word.inj (Option.some.inj receiver)),
    Token.natural.inj (Option.some.inj cpuId), Token.natural.inj (Option.some.inj programCounter),
    Token.natural.inj (Option.some.inj bits)⟩

end Gabbro.Core.Ast.LowLevel
