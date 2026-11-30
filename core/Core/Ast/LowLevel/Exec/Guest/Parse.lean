module

public import Core.Ast.LowLevel.Exec.Guest.Spelling

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

private theorem derivesSymbols {form : GuestRightForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : GuestRightTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

theorem guestRightParse : GuestRightParseAussage := by
  intro form text tree
  constructor
  · intro parsed
    rcases parsed with ⟨root, pieces, lex, derives⟩
    refine ⟨pieces, lex, ?_⟩
    cases derives with
    | production production children =>
        obtain ⟨expected, rfl, reads⟩ := production
        simpa only [canonicalTokens, children.terminalTokens] using reads
  · rintro ⟨pieces, lex, prod⟩
    refine ⟨True.intro, pieces, lex, ?_⟩
    refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
      (derivesSymbols (semanticTokens pieces))
    simpa only [canonicalTokens] using prod

theorem guestRightPrint : GuestRightPrintAussage := by
  intro form tree
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
    (derivesSymbols (semanticTokens pieces))
  change tree.production (canonicalTokens pieces)
  rw [align]
  exact guestRightPrintProduces tree

end Gabbro.Core.Ast.LowLevel
