module

public import Core.Sicherheit.Ref.Policy.Scan
public import Core.Text.Syntax

@[expose] public section

-- Agreement of the trusted policy reader with a source reader for the five parts that the
-- full grammar does not yet carry as a token production. Each part gets a minimal source tree
-- whose `production` is the token sequence the trusted reader scans, an extraction into the
-- vocabulary, and the two agreement theorems: one at the production boundary and one lifted
-- to whole text through `Syntax.parse_iff` (the `tokenGrammar` adapter).
--
-- Gap, stated precisely: the full grammar AST has no field that parses clauses, isolation
-- domains, budgets, `protected` parts or `Genuine` descriptors from text. Today these parts
-- enter as elaborated data (`Core/Ast/Semantik/Elaborierung.lean:286` `UnitMitInvarianten`,
-- `Core/Maschine/Quelltabellen.lean:118` `Quellklauseln`, `Core/Maschine/Quelltabellen.lean:15`
-- `DomaenenTabelle`, `Core/Maschine/Messdaten.lean:42` `Schrankendaten`, the base
-- `protectedRead` rule, and no definition of `Genuine` at all). The source trees below are the
-- minimal readers added for the trusted reader to agree with; they are not a new full-grammar
-- production. Closing the gap means carrying these readers in `Core.Ast` and deriving them in
-- the unit grammar, which is a model change outside this step.

namespace Gabbro.Core.Policy

open Gabbro.Core.Text

/-- A written clause: the sort keyword and the body spelling. -/
structure ClauseSource where
  sort : List Char
  body : List Char
  deriving DecidableEq

/-- A written isolation-domain declaration. -/
structure DomainSource where
  id : Nat
  deriving DecidableEq

/-- A written named budget. -/
structure BudgetSource where
  name : List Char
  amount : Nat
  deriving DecidableEq

/-- A written `protected` part. -/
structure ProtectedSource where
  name : List Char
  deriving DecidableEq

/-- A written `Genuine` interface descriptor. -/
structure GenuineSource where
  descriptor : List Char
  deriving DecidableEq

def ClauseSource.tokens (c : ClauseSource) : List Token :=
  [.word ['c', 'l', 'a', 'u', 's', 'e'], .word c.sort, .word c.body]

def DomainSource.tokens (d : DomainSource) : List Token :=
  [.word ['d', 'o', 'm', 'a', 'i', 'n'], .natural d.id]

def BudgetSource.tokens (b : BudgetSource) : List Token :=
  [.word ['b', 'u', 'd', 'g', 'e', 't'], .word b.name, .natural b.amount]

def ProtectedSource.tokens (p : ProtectedSource) : List Token :=
  [.word ['p', 'r', 'o', 't', 'e', 'c', 't', 'e', 'd'], .word p.name]

def GenuineSource.tokens (g : GenuineSource) : List Token :=
  [.word ['g', 'e', 'n', 'u', 'i', 'n', 'e'], .word g.descriptor]

/-- The token production of a source tree: exactly its canonical tokens. -/
def ClauseSource.production (c : ClauseSource) (tokens : List Token) : Prop := tokens = c.tokens
def DomainSource.production (d : DomainSource) (tokens : List Token) : Prop := tokens = d.tokens
def BudgetSource.production (b : BudgetSource) (tokens : List Token) : Prop := tokens = b.tokens
def ProtectedSource.production (p : ProtectedSource) (tokens : List Token) : Prop := tokens = p.tokens
def GenuineSource.production (g : GenuineSource) (tokens : List Token) : Prop := tokens = g.tokens

theorem ClauseSource.production_print (c : ClauseSource) : c.production c.tokens := rfl
theorem DomainSource.production_print (d : DomainSource) : d.production d.tokens := rfl
theorem BudgetSource.production_print (b : BudgetSource) : b.production b.tokens := rfl
theorem ProtectedSource.production_print (p : ProtectedSource) : p.production p.tokens := rfl
theorem GenuineSource.production_print (g : GenuineSource) : g.production g.tokens := rfl

/-- The information a source tree carries into the vocabulary. -/
def clauseOf : ClauseSource → ClauseDecl
| ⟨sort, body⟩ => ⟨sort, body⟩

def domainOf : DomainSource → DomainDecl
| ⟨id⟩ => ⟨id⟩

def budgetOf : BudgetSource → BudgetDecl
| ⟨name, amount⟩ => ⟨name, amount⟩

def protectedOf : ProtectedSource → ProtectedDecl
| ⟨name⟩ => ⟨name⟩

def genuineOf : GenuineSource → GenuineDecl
| ⟨descriptor⟩ => ⟨descriptor⟩

/-- The whole-source parse of a policy source tree. -/
def ClauseParse (text : RawText) (tree : ClauseSource) : Prop :=
  Text.Parse (tokenGrammar (fun tokens tree => ClauseSource.production tree tokens)) text tree

def DomainParse (text : RawText) (tree : DomainSource) : Prop :=
  Text.Parse (tokenGrammar (fun tokens tree => DomainSource.production tree tokens)) text tree

def BudgetParse (text : RawText) (tree : BudgetSource) : Prop :=
  Text.Parse (tokenGrammar (fun tokens tree => BudgetSource.production tree tokens)) text tree

def ProtectedParse (text : RawText) (tree : ProtectedSource) : Prop :=
  Text.Parse (tokenGrammar (fun tokens tree => ProtectedSource.production tree tokens)) text tree

def GenuineParse (text : RawText) (tree : GenuineSource) : Prop :=
  Text.Parse (tokenGrammar (fun tokens tree => GenuineSource.production tree tokens)) text tree

theorem PolicyClauseParseAgreementAussage (tree : ClauseSource) (tokens : List Token)
    (prod : tree.production tokens) : clauseAt tokens = some (clauseOf tree) := by
  cases tree with
  | mk sort body =>
    simp only [ClauseSource.production, ClauseSource.tokens] at prod
    subst tokens
    rfl

theorem PolicyDomainParseAgreementAussage (tree : DomainSource) (tokens : List Token)
    (prod : tree.production tokens) : domainAt tokens = some (domainOf tree) := by
  cases tree with
  | mk id =>
    simp only [DomainSource.production, DomainSource.tokens] at prod
    subst tokens
    rfl

theorem PolicyBudgetParseAgreementAussage (tree : BudgetSource) (tokens : List Token)
    (prod : tree.production tokens) : budgetAt tokens = some (budgetOf tree) := by
  cases tree with
  | mk name amount =>
    simp only [BudgetSource.production, BudgetSource.tokens] at prod
    subst tokens
    rfl

theorem PolicyProtectedParseAgreementAussage (tree : ProtectedSource) (tokens : List Token)
    (prod : tree.production tokens) : protectedAt tokens = some (protectedOf tree) := by
  cases tree with
  | mk name =>
    simp only [ProtectedSource.production, ProtectedSource.tokens] at prod
    subst tokens
    rfl

theorem PolicyGenuineParseAgreementAussage (tree : GenuineSource) (tokens : List Token)
    (prod : tree.production tokens) : genuineAt tokens = some (genuineOf tree) := by
  cases tree with
  | mk descriptor =>
    simp only [GenuineSource.production, GenuineSource.tokens] at prod
    subst tokens
    rfl

theorem PolicyClauseTextAgreementAussage {text : RawText} {tree : ClauseSource}
    (parsed : ClauseParse text tree) : ∃ tokens, clauseAt tokens = some (clauseOf tree) := by
  obtain ⟨_, pieces, lex, derives⟩ := parsed
  rcases derives with ⟨production, _⟩
  rcases production with ⟨located, symbols, prod⟩
  exact ⟨located.map LocatedToken.value, PolicyClauseParseAgreementAussage tree _ prod⟩

theorem PolicyDomainTextAgreementAussage {text : RawText} {tree : DomainSource}
    (parsed : DomainParse text tree) : ∃ tokens, domainAt tokens = some (domainOf tree) := by
  obtain ⟨_, pieces, lex, derives⟩ := parsed
  rcases derives with ⟨production, _⟩
  rcases production with ⟨located, symbols, prod⟩
  exact ⟨located.map LocatedToken.value, PolicyDomainParseAgreementAussage tree _ prod⟩

theorem PolicyBudgetTextAgreementAussage {text : RawText} {tree : BudgetSource}
    (parsed : BudgetParse text tree) : ∃ tokens, budgetAt tokens = some (budgetOf tree) := by
  obtain ⟨_, pieces, lex, derives⟩ := parsed
  rcases derives with ⟨production, _⟩
  rcases production with ⟨located, symbols, prod⟩
  exact ⟨located.map LocatedToken.value, PolicyBudgetParseAgreementAussage tree _ prod⟩

theorem PolicyProtectedTextAgreementAussage {text : RawText} {tree : ProtectedSource}
    (parsed : ProtectedParse text tree) : ∃ tokens, protectedAt tokens = some (protectedOf tree) := by
  obtain ⟨_, pieces, lex, derives⟩ := parsed
  rcases derives with ⟨production, _⟩
  rcases production with ⟨located, symbols, prod⟩
  exact ⟨located.map LocatedToken.value, PolicyProtectedParseAgreementAussage tree _ prod⟩

theorem PolicyGenuineTextAgreementAussage {text : RawText} {tree : GenuineSource}
    (parsed : GenuineParse text tree) : ∃ tokens, genuineAt tokens = some (genuineOf tree) := by
  obtain ⟨_, pieces, lex, derives⟩ := parsed
  rcases derives with ⟨production, _⟩
  rcases production with ⟨located, symbols, prod⟩
  exact ⟨located.map LocatedToken.value, PolicyGenuineParseAgreementAussage tree _ prod⟩

end Gabbro.Core.Policy
