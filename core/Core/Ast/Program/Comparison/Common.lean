module

public import Core.Ast.Program.StatementPrefixes
public import Core.Ast.Program.Access.Comparison
public import Core.Ast.Aggregate.InternalState.NarrowGrammar
public import Core.Ast.Program.Comparison.Narrow

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

namespace StatementComparison

theorem callNotReserved (call : DirectCall scope) (spelling : String)
    (reserved : spelling ∈ ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"])
    (same : Token.word call.name.val :: first = keyword spelling :: second) : False :=
  call.ordinary.2 (List.mem_map.mpr ⟨spelling, reserved, (Token.word.inj (List.cons.inj same).1).symm⟩)

theorem foreverReserved :
    "forever" ∈ ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"] :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))

theorem memReserved :
    "mem" ∈ ["let", "if", "return", "while", "for", "leave", "next", "match", "forever", "mem"] :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))

local macro "deny_statement" equality:ident : tactic =>
  `(tactic|
    (exfalso
     first
     | (cases (List.cons.inj $equality).1; done)
     | (cases (List.cons.inj (List.cons.inj $equality).2).1; done)
     | (cases (List.cons.inj (List.cons.inj (List.cons.inj $equality).2).2).1; done)
     | cases (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj $equality).2).2).2).1))

end StatementComparison

end Gabbro.Core.Ast
