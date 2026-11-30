module

public import Core.Sicherheit.Ref.Policy.Vocab
public import Core.Text.Token

@[expose] public section

-- The trusted, small reader of statement inputs. It scans a flat token stream and knows only
-- six token constructors and the eight policy keywords; it imports neither the full grammar
-- nor `Impl`, `Base` or `Den`.

namespace Gabbro.Core.Policy

open Gabbro.Core.Text

/-- Secret classifications: `@ secret ( … )` and `@ public ( … )`. -/
def labelDecls : List Token → List LabelDecl
| .punctuation ['@'] :: .word level :: .punctuation ['('] :: rest =>
    (if level == "secret".toList then [⟨true⟩]
     else if level == "public".toList then [⟨false⟩]
     else []) ++ labelDecls rest
| _ :: rest => labelDecls rest
| [] => []

/-- The operand shape of a release after its keyword. -/
def releaseRest : List Token → Option ReleaseDecl
| .natural ch :: .punctuation [','] :: .word v :: _ => some ⟨ch, v⟩
| _ => none

/-- One release read at the head of a token stream. -/
def releaseAt : List Token → Option ReleaseDecl
| .word kw :: rest => if kw == "release".toList then releaseRest rest else none
| _ => none

/-- One secret classification read at the head of a token stream. -/
def labelAt : List Token → Option LabelDecl
| .punctuation ['@'] :: .word ['s', 'e', 'c', 'r', 'e', 't'] ::
    .punctuation ['('] :: _ => some ⟨true⟩
| .punctuation ['@'] :: .word ['p', 'u', 'b', 'l', 'i', 'c'] ::
    .punctuation ['('] :: _ => some ⟨false⟩
| _ => none

/-- One module interface read at the head of a token stream. -/
def interfaceAt : List Token → Option InterfaceDecl
| .word ['l', 'e', 't'] :: .word _ :: .punctuation ['='] ::
    .word ['l', 'o', 'a', 'd'] :: .word ['m', 'o', 'd', 'u', 'l', 'e'] ::
    .word bytes :: .word ['a', 's'] :: .word iface :: _ => some ⟨bytes, iface⟩
| _ => none

/-- One declared clause read at the head of a token stream. -/
def clauseAt : List Token → Option ClauseDecl
| .word ['c', 'l', 'a', 'u', 's', 'e'] :: .word sort :: .word body :: _ => some ⟨sort, body⟩
| _ => none

/-- One isolation domain read at the head of a token stream. -/
def domainAt : List Token → Option DomainDecl
| .word ['d', 'o', 'm', 'a', 'i', 'n'] :: .natural id :: _ => some ⟨id⟩
| _ => none

/-- One named budget read at the head of a token stream. -/
def budgetAt : List Token → Option BudgetDecl
| .word ['b', 'u', 'd', 'g', 'e', 't'] :: .word name :: .natural amount :: _ => some ⟨name, amount⟩
| _ => none

/-- One `protected` part read at the head of a token stream. -/
def protectedAt : List Token → Option ProtectedDecl
| .word ['p', 'r', 'o', 't', 'e', 'c', 't', 'e', 'd'] :: .word name :: _ => some ⟨name⟩
| _ => none

/-- One `Genuine` interface descriptor read at the head of a token stream. -/
def genuineAt : List Token → Option GenuineDecl
| .word ['g', 'e', 'n', 'u', 'i', 'n', 'e'] :: .word descriptor :: _ => some ⟨descriptor⟩
| _ => none

/-- Releases: `release ch, v, …`. -/
def releaseDecls : List Token → List ReleaseDecl
| .word kw :: .natural ch :: .punctuation [','] :: .word v :: .punctuation [','] :: rest =>
    (if kw == "release".toList then [⟨ch, v⟩] else []) ++ releaseDecls rest
| _ :: rest => releaseDecls rest
| [] => []

/-- Declared clauses: `clause <sort> <body>`. -/
def clauseDecls : List Token → List ClauseDecl
| .word kw :: .word sort :: .word body :: rest =>
    (if kw == "clause".toList then [⟨sort, body⟩] else []) ++ clauseDecls rest
| _ :: rest => clauseDecls rest
| [] => []

/-- Isolation domains: `domain <id>`. -/
def domainDecls : List Token → List DomainDecl
| .word kw :: .natural id :: rest =>
    (if kw == "domain".toList then [⟨id⟩] else []) ++ domainDecls rest
| _ :: rest => domainDecls rest
| [] => []

/-- Budgets: `budget <name> <amount>`. -/
def budgetDecls : List Token → List BudgetDecl
| .word kw :: .word name :: .natural amount :: rest =>
    (if kw == "budget".toList then [⟨name, amount⟩] else []) ++ budgetDecls rest
| _ :: rest => budgetDecls rest
| [] => []

/-- Protected parts: `protected <name>`. -/
def protectedDecls : List Token → List ProtectedDecl
| .word kw :: .word name :: rest =>
    (if kw == "protected".toList then [⟨name⟩] else []) ++ protectedDecls rest
| _ :: rest => protectedDecls rest
| [] => []

/-- Module interfaces: `load module <bytes> as <iface>`. -/
def interfaceDecls : List Token → List InterfaceDecl
| .word letWord :: .word _ :: .punctuation ['='] :: .word loadWord :: .word moduleWord ::
    .word bytes :: .word asWord :: .word iface :: rest =>
    (if letWord == "let".toList && loadWord == "load".toList &&
       moduleWord == "module".toList && asWord == "as".toList
     then [⟨bytes, iface⟩] else []) ++ interfaceDecls rest
| _ :: rest => interfaceDecls rest
| [] => []

/-- `Genuine` interface descriptors: `genuine <descriptor>`. -/
def genuineDecls : List Token → List GenuineDecl
| .word kw :: .word descriptor :: rest =>
    (if kw == "genuine".toList then [⟨descriptor⟩] else []) ++ genuineDecls rest
| _ :: rest => genuineDecls rest
| [] => []

/-- The whole policy projection of a token stream. -/
def PolicyParse (tokens : List Token) : PolicyData :=
  { labels := labelDecls tokens
    releases := releaseDecls tokens
    clauses := clauseDecls tokens
    domains := domainDecls tokens
    budgets := budgetDecls tokens
    protectedParts := protectedDecls tokens
    interfaces := interfaceDecls tokens
    genuine := genuineDecls tokens }

end Gabbro.Core.Policy
