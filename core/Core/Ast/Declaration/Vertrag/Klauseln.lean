module

public import Core.Ast.Declaration.Types
public import Core.Ast.Expression.Grammar
public import Core.Ast.Expression.PrintReads
public import Core.Ast.ProgramHeader
public import Core.Ast.Program.HeaderTokens

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

/-- The written contract keywords are unquoted words. -/
def printNeeds : PrintedToken :=
  printProgramWord 'n' ['e', 'e', 'd', 's'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide)
def printGives : PrintedToken :=
  printProgramWord 'g' ['i', 'v', 'e', 's'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide)
def printKeeps : PrintedToken :=
  printProgramWord 'k' ['e', 'e', 'p', 's'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide)
def printInduc : PrintedToken :=
  printProgramWord 'i' ['n', 'd', 'u', 'c'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide)
def printNat : PrintedToken :=
  printProgramWord 'n' ['a', 't'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide)
def printLex : PrintedToken :=
  printProgramWord 'l' ['e', 'x'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide)
def printStrukturell : PrintedToken :=
  printProgramWord 's' ['t', 'r', 'u', 'k', 't', 'u', 'r', 'e', 'l', 'l'] (by decide) (by
    intro c member; simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem printNeeds_value : printNeeds.value = keyword "needs" := rfl
theorem printGives_value : printGives.value = keyword "gives" := rfl
theorem printKeeps_value : printKeeps.value = keyword "keeps" := rfl
theorem printInduc_value : printInduc.value = keyword "induc" := rfl
theorem printNat_value : printNat.value = keyword "nat" := rfl
theorem printLex_value : printLex.value = keyword "lex" := rfl
theorem printStrukturell_value : printStrukturell.value = keyword "strukturell" := rfl

/-- The word spelling of an induction principle. -/
def inducWort : InduktionsPrinzip → List Char
  | .nat => "nat".toList
  | .lex => "lex".toList
  | .strukturell => "strukturell".toList

theorem inducWort_inj {p p' : InduktionsPrinzip} (same : inducWort p = inducWort p') :
    p = p' := by
  cases p <;> cases p' <;> first | rfl | exact absurd same (by decide)

/-- A bare word never continues an expression: contract keywords and kept names
    terminate the preceding condition or measure expression. -/
theorem noOperatorAtClauseWord : ¬ Continues minimum (.word word :: rest) := by
  rintro ⟨op, tail, equality, _⟩
  have head := (List.cons.inj equality).1
  cases op with
  | arith a => cases a <;> cases head
  | div => cases head
  | compare c => cases c <;> cases head
  | logic l => cases l <;> cases head
  | index => cases head
  | projection => cases head

/-- A bare comma never continues an expression either. -/
theorem noOperatorAtClauseComma : ¬ Continues minimum (comma :: rest) :=
  noOperatorAtComma

/-- The `needs` precondition of a function contract (surface `SKlausel.needs`). -/
inductive NeedsReads (scope : Scope) : List Token → Option (Expr scope .bool) → List Token → Prop where
  | absent (closed : ∀ tail, rest ≠ keyword "needs" :: tail) : NeedsReads scope rest none rest
  | present (e : Expr scope .bool) : ExprReads scope 0 input e rest →
      NeedsReads scope (keyword "needs" :: input) (some e) rest

/-- The `gives` postcondition of a function contract (surface `SKlausel.gives`). -/
inductive GivesReads (scope : Scope) : List Token → Option (Expr scope .bool) → List Token → Prop where
  | absent (closed : ∀ tail, rest ≠ keyword "gives" :: tail) : GivesReads scope rest none rest
  | present (e : Expr scope .bool) : ExprReads scope 0 input e rest →
      GivesReads scope (keyword "gives" :: input) (some e) rest

/-- One or more retained names after `keeps`, comma-separated and terminated
    by a semicolon. The word is read as data with a side condition. -/
inductive KeepsNameList : List Token → List {name : Identifier // keepsName name} → List Token → Prop where
  | single (name : Identifier) (wort : List Char) (ok : keepsName name) (eq : wort = name.val) :
      KeepsNameList (.word wort :: semicolon :: rest) [⟨name, ok⟩] rest
  | cons (name : Identifier) (wort : List Char) (ok : keepsName name) (eq : wort = name.val) :
      KeepsNameList tailInput tail rest →
      KeepsNameList (.word wort :: comma :: tailInput) (⟨name, ok⟩ :: tail) rest

/-- The `keeps` frame of a function contract (surface `SKlausel.keeps`). -/
inductive KeepsReads : List Token → List {name : Identifier // keepsName name} → List Token → Prop where
  | absent (closed : ∀ tail, rest ≠ keyword "keeps" :: tail) : KeepsReads rest [] rest
  | present (names : List {name : Identifier // keepsName name}) :
      KeepsNameList input names rest → KeepsReads (keyword "keeps" :: input) names rest

/-- The `induc` induction principle (surface `SKlausel.induc`). A missing
    principle defaults to `nat`, so earlier programs keep their spelling. The word
    is read as data with a side condition, keeping the reader deterministic. -/
inductive InducReads : List Token → InduktionsPrinzip → List Token → Prop where
  | absent (closed : ∀ tail, rest ≠ keyword "induc" :: tail) : InducReads rest .nat rest
  | present (p : InduktionsPrinzip) (wort : List Char) (ok : wort = inducWort p) :
      InducReads (keyword "induc" :: .word wort :: rest) p rest

/-- The four contract clauses in fixed order after `decreases`. -/
inductive vertragReads (scope : Scope) (parameters : List (Parameter scope)) :
    List Token → FnVertrag scope parameters → List Token → Prop where
  | vertrag (braucht : Option (Expr (functionScope scope parameters) .bool))
      (gibt : Option (Expr (functionScope scope parameters) .bool))
      (haelt : List {name : Identifier // keepsName name}) (folge : InduktionsPrinzip) :
      NeedsReads (functionScope scope parameters) input braucht afterNeeds →
      GivesReads (functionScope scope parameters) afterNeeds gibt afterGives →
      KeepsReads afterGives haelt afterKeeps →
      InducReads afterKeeps folge rest →
      vertragReads scope parameters input ⟨braucht, gibt, haelt, folge⟩ rest

def needsPieces : Option (Expr scope .bool) → List PrintedToken
  | none => []
  | some e => [printNeeds] ++ e.printPieces

def givesPieces : Option (Expr scope .bool) → List PrintedToken
  | none => []
  | some e => [printGives] ++ e.printPieces

/-- Print a nonempty retained-name list in source order. -/
def keepsPrint : List {name : Identifier // keepsName name} → List PrintedToken
  | [] => []
  | [n] => [n.val.print]
  | n :: m :: ms => n.val.print :: printComma :: keepsPrint (m :: ms)

def keepsPieces : List {name : Identifier // keepsName name} → List PrintedToken
  | [] => []
  | names => [printKeeps] ++ keepsPrint names

def inducPieces : InduktionsPrinzip → List PrintedToken
  | .nat => []
  | .lex => [printInduc, printLex]
  | .strukturell => [printInduc, printStrukturell]

def vertragPieces (v : FnVertrag scope parameters) : List PrintedToken :=
  needsPieces v.braucht ++ givesPieces v.gibt ++ keepsPieces v.haelt ++ inducPieces v.folge

/-- A contract without clauses prints to nothing. -/
theorem vertragPieces_leer (parameters : List (Parameter scope)) :
    vertragPieces (FnVertrag.leer parameters) = [] := rfl

theorem NeedsReads.deterministic (read : NeedsReads scope input selected rest) :
    ∀ {selected' rest'}, NeedsReads scope input selected' rest' → selected = selected' ∧ rest = rest' := by
  cases read with
  | absent closed =>
      intro selected' rest' read'
      cases read' with
      | absent _ => exact ⟨rfl, rfl⟩
      | present _ _ => exact (closed _ rfl).elim
  | present e exprRead =>
      intro selected' rest' read'
      cases read' with
      | absent closed => exact (closed _ rfl).elim
      | present e' exprRead' =>
          obtain ⟨typedEq, oeq⟩ := ExprReads.deterministic exprRead exprRead'
          cases typedEq
          exact ⟨rfl, oeq⟩

theorem GivesReads.deterministic (read : GivesReads scope input selected rest) :
    ∀ {selected' rest'}, GivesReads scope input selected' rest' → selected = selected' ∧ rest = rest' := by
  cases read with
  | absent closed =>
      intro selected' rest' read'
      cases read' with
      | absent _ => exact ⟨rfl, rfl⟩
      | present _ _ => exact (closed _ rfl).elim
  | present e exprRead =>
      intro selected' rest' read'
      cases read' with
      | absent closed => exact (closed _ rfl).elim
      | present e' exprRead' =>
          obtain ⟨typedEq, oeq⟩ := ExprReads.deterministic exprRead exprRead'
          cases typedEq
          exact ⟨rfl, oeq⟩

theorem KeepsNameList.deterministic (read : KeepsNameList input names rest) :
    ∀ {names' rest'}, KeepsNameList input names' rest' → names = names' ∧ rest = rest' := by
  induction read with
  | single name wort ok eq =>
      intro names' rest' read'
      cases read' with
      | single name' wort' ok' eq' =>
          have hword : wort = wort' := by cases rfl
          have hname : name = name' := Subtype.ext (eq.symm.trans (hword.trans eq'))
          subst hname
          rfl
      | cons _ _ _ _ _ => cases (List.cons.inj rfl).1
  | cons name wort ok eq _ tail ih =>
      intro names' rest' read'
      cases read' with
      | single _ _ _ _ => cases (List.cons.inj rfl).1
      | cons _ _ _ _ tail' _ =>
          obtain ⟨heq, oeq⟩ := ih tail'
          cases heq
          exact ⟨rfl, oeq⟩

theorem KeepsReads.deterministic (read : KeepsReads input names rest) :
    ∀ {names' rest'}, KeepsReads input names' rest' → names = names' ∧ rest = rest' := by
  cases read with
  | absent closed =>
      intro names' rest' read'
      cases read' with
      | absent _ => exact ⟨rfl, rfl⟩
      | present _ _ => exact (closed _ rfl).elim
  | present names list =>
      intro names' rest' read'
      cases read' with
      | absent closed => exact (closed _ rfl).elim
      | present _ list' =>
          obtain ⟨heq, oeq⟩ := list.deterministic list'
          cases heq
          exact ⟨rfl, oeq⟩

theorem InducReads.deterministic (read : InducReads input principle rest) :
    ∀ {principle' rest'}, InducReads input principle' rest' → principle = principle' ∧ rest = rest' := by
  cases read with
  | absent closed =>
      intro principle' rest' read'
      cases read' with
      | absent _ => exact ⟨rfl, rfl⟩
      | present _ => exact (closed _ rfl).elim
  | present p wort ok =>
      intro principle' rest' read'
      cases read' with
      | absent closed => exact (closed _ rfl).elim
      | present p' wort' ok' =>
          have tail : (.word wort :: rest) = (.word wort' :: rest') :=
            (List.cons.inj rfl).2
          have words : wort = wort' := Token.word.inj (List.cons.inj tail).1
          have hp : p = p' := inducWort_inj (ok.symm.trans (words.trans ok'))
          subst hp
          exact ⟨rfl, (List.cons.inj tail).2⟩

theorem vertragReads.deterministic (read : vertragReads scope parameters input v rest) :
    ∀ {v' rest'}, vertragReads scope parameters input v' rest' → v = v' ∧ rest = rest' := by
  cases read with
  | vertrag braucht gibt haelt folge needsRead givesRead keepsRead inducRead =>
      intro v' rest' read'
      cases read' with
      | vertrag _ _ _ _ needsRead' givesRead' keepsRead' inducRead' =>
          obtain ⟨needsEq, afterNeedsEq⟩ := needsRead.deterministic needsRead'
          cases needsEq
          subst afterNeedsEq
          obtain ⟨givesEq, afterGivesEq⟩ := givesRead.deterministic givesRead'
          cases givesEq
          subst afterGivesEq
          obtain ⟨keepsEq, afterKeepsEq⟩ := keepsRead.deterministic keepsRead'
          cases keepsEq
          subst afterKeepsEq
          obtain ⟨inducEq, restEq⟩ := inducRead.deterministic inducRead'
          cases inducEq
          exact ⟨rfl, restEq⟩

theorem NeedsReads.consumes (read : NeedsReads scope input selected rest) : rest <:+ input := by
  cases read with
  | absent _ => exact List.suffix_refl _
  | present e exprRead => exact exprRead.consumes.trans (List.suffix_cons _ _)

theorem GivesReads.consumes (read : GivesReads scope input selected rest) : rest <:+ input := by
  cases read with
  | absent _ => exact List.suffix_refl _
  | present e exprRead => exact exprRead.consumes.trans (List.suffix_cons _ _)

theorem KeepsNameList.consumes (read : KeepsNameList input names rest) : rest <:+ input := by
  induction read with
  | single _ _ _ => exact (List.suffix_cons _ _).trans (List.suffix_refl _)
  | cons _ _ _ ih => exact ih.trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _))

theorem KeepsReads.consumes (read : KeepsReads input names rest) : rest <:+ input := by
  cases read with
  | absent _ => exact List.suffix_refl _
  | present _ list => exact list.consumes.trans (List.suffix_cons _ _)

theorem InducReads.consumes (read : InducReads input principle rest) : rest <:+ input := by
  cases read with
  | absent _ => exact List.suffix_refl _
  | present _ _ _ => exact ((List.suffix_refl _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)

theorem vertragReads.consumes (read : vertragReads scope parameters input v rest) : rest <:+ input := by
  cases read with
  | vertrag _ _ _ _ needsRead givesRead keepsRead inducRead =>
      exact inducRead.consumes.trans (keepsRead.consumes.trans
        (givesRead.consumes.trans needsRead.consumes))

/-- The index of a named parameter in the function scope, counting from the front. -/
def paramIndex (parameters : List (Parameter scope)) (name : Identifier) : Option Nat :=
  match parameters.findIdx? (fun p => p.name.val == name.val) with
  | none => none
  | some k => some (parameters.length - 1 - k)

/-- A contract entry of a source unit: the function name with its parameter list
    and contract, kept heterogeneous over scopes. -/
structure VertragEintrag where
  scope : Scope
  parameters : List (Parameter scope)
  name : Identifier
  vertrag : FnVertrag scope parameters

/-- The contracts written in a unit, in declaration order. -/
def UnitBody.vertraege : UnitBody before after → List VertragEintrag
  | .done => []
  | .step (.function name _ parameters _ _ _ _ _ _ _ vertrag) rest =>
      (match vertrag.braucht, vertrag.gibt, vertrag.haelt with
        | none, none, [] => []
        | _, _, _ => [⟨_, parameters, name, vertrag⟩]) ++ rest.vertraege
  | .step (.asyncFunction args) rest =>
      (match args.1.vertrag.braucht, args.1.vertrag.gibt, args.1.vertrag.haelt with
        | none, none, [] => []
        | _, _, _ => [⟨_, args.1.parameters, args.1.name, args.1.vertrag⟩]) ++ rest.vertraege
  | .step (.constant ..) rest | .step (.record ..) rest | .step (.tagged ..) rest
  | .step (.table ..) rest | .step (.effectGroup ..) rest | .step (.environment ..) rest =>
      rest.vertraege

end Gabbro.Core.Ast
