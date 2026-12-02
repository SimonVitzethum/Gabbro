module

public import Core.Ast.Declaration.Vertrag.Klauseln

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

theorem NeedsReads.printReads (e : Expr scope .bool) (blocked : ¬ Continues 0 rest) :
    NeedsReads scope (([printNeeds] ++ e.printPieces).map PrintedToken.value ++ rest) (some e) rest := by
  have hp : printNeeds.value = keyword "needs" := rfl
  simp only [List.map_append, List.map_cons, List.map_nil, hp, List.cons_append, List.nil_append]
  exact .present e (e.printReads (minimum := 0) blocked)

theorem GivesReads.printReads (e : Expr scope .bool) (blocked : ¬ Continues 0 rest) :
    GivesReads scope (([printGives] ++ e.printPieces).map PrintedToken.value ++ rest) (some e) rest := by
  have hp : printGives.value = keyword "gives" := rfl
  simp only [List.map_append, List.map_cons, List.map_nil, hp, List.cons_append, List.nil_append]
  exact .present e (e.printReads (minimum := 0) blocked)

theorem KeepsNameList.printReads (names : List {name : Identifier // keepsName name})
    (ne : names ≠ []) (noComma : ∀ tail, rest ≠ comma :: tail) :
    KeepsNameList ((keepsPrint names).map PrintedToken.value ++ rest)
      (names.map Subtype.val) rest := by
  match names, ne with
  | [⟨x, okx⟩], _ =>
      have hx : (⟨x, okx⟩ : {name : Identifier // keepsName name}).val.print.value = .word x.val := rfl
      simp only [keepsPrint, List.map_cons, List.map_nil, hx, List.cons_append, List.nil_append]
      exact .single x okx noComma
  | ⟨x, okx⟩ :: (⟨y, oky⟩ :: ys), _ =>
      have hx : (⟨x, okx⟩ : {name : Identifier // keepsName name}).val.print.value = .word x.val := rfl
      have hcomma : printComma.value = comma := rfl
      have tail := KeepsNameList.printReads (⟨y, oky⟩ :: ys) (by intro h; cases h) noComma
      simp only [keepsPrint, List.map_cons, hx, hcomma, List.cons_append, List.append_assoc]
      exact .cons x okx tail

theorem KeepsReads.printReads (names : List {name : Identifier // keepsName name})
    (ne : names ≠ []) (noComma : ∀ tail, rest ≠ comma :: tail) :
    KeepsReads (([printKeeps] ++ keepsPrint names).map PrintedToken.value ++ rest)
      (names.map Subtype.val) rest := by
  have hp : printKeeps.value = keyword "keeps" := rfl
  simp only [List.map_append, List.map_cons, List.map_nil, hp, List.cons_append, List.append_assoc]
  exact .present _ (KeepsNameList.printReads names ne noComma)

theorem InducReads.printReads (p : InduktionsPrinzip)
    (noInduc : ∀ tail, rest ≠ keyword "induc" :: tail) :
    InducReads ((inducPieces p).map PrintedToken.value ++ rest) p rest := by
  cases p with
  | nat =>
      exact .absent (fun tail h => noInduc tail (by simpa only [inducPieces, List.map_nil, List.nil_append] using h))
  | lex =>
      have hp : printInduc.value = keyword "induc" := rfl
      have hw : printLex.value = .word (inducWort .lex) := rfl
      simp only [inducPieces, List.map_cons, List.map_nil, hp, hw, List.cons_append, List.nil_append]
      exact .present .lex _ rfl
  | strukturell =>
      have hp : printInduc.value = keyword "induc" := rfl
      have hw : printStrukturell.value = .word (inducWort .strukturell) := rfl
      simp only [inducPieces, List.map_cons, List.map_nil, hp, hw, List.cons_append, List.nil_append]
      exact .present .strukturell _ rfl

theorem vertragHead (v : FnVertrag scope parameters) (bodyRest : List Token)
    (bodyHead : ∃ tail, bodyRest = openBrace :: tail) :
    ∃ head tail, ((vertragPieces v).map PrintedToken.value ++ bodyRest) = head :: tail ∧
      (head = keyword "needs" ∨ head = keyword "gives" ∨ head = keyword "keeps" ∨
        head = keyword "induc" ∨ head = openBrace) := by
  rcases v with ⟨braucht, gibt, haelt, folge⟩
  cases braucht with
  | some e =>
      exact ⟨_, _, by simp only [vertragPieces, needsPieces, List.map_append, List.map_cons,
        List.map_nil, printNeeds_value, List.cons_append]; rfl, Or.inl rfl⟩
  | none =>
      cases gibt with
      | some e =>
          exact ⟨_, _, by simp only [vertragPieces, needsPieces, givesPieces, List.map_append,
            List.map_nil, List.map_cons, printGives_value, List.cons_append, List.nil_append]; rfl,
            Or.inr (Or.inl rfl)⟩
      | none =>
          cases haelt with
          | nil =>
              cases folge with
              | nat =>
                  obtain ⟨t, h⟩ := bodyHead
                  exact ⟨_, _, by simp only [vertragPieces, needsPieces, givesPieces, keepsPieces,
                    inducPieces, List.map_append, List.map_nil, List.nil_append, h]; rfl,
                    Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
              | lex =>
                  exact ⟨_, _, by simp only [vertragPieces, needsPieces, givesPieces, keepsPieces,
                    inducPieces, List.map_append, List.map_nil, List.map_cons, printInduc_value,
                    List.cons_append, List.nil_append]; rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
              | strukturell =>
                  exact ⟨_, _, by simp only [vertragPieces, needsPieces, givesPieces, keepsPieces,
                    inducPieces, List.map_append, List.map_nil, List.map_cons, printInduc_value,
                    List.cons_append, List.nil_append]; rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
          | cons n ns =>
              exact ⟨_, _, by simp only [vertragPieces, needsPieces, givesPieces, keepsPieces,
                keepsPrint, List.map_append, List.map_nil, List.map_cons, printKeeps_value,
                List.cons_append, List.nil_append, List.append_assoc]; rfl, Or.inr (Or.inr (Or.inl rfl))⟩

theorem vertragReads.printReads (v : FnVertrag scope parameters) (bodyRest : List Token)
    (bodyHead : ∃ tail, bodyRest = openBrace :: tail) :
    vertragReads scope parameters ((vertragPieces v).map PrintedToken.value ++ bodyRest) v bodyRest := by
  rcases v with ⟨braucht, gibt, haelt, folge⟩
  simp only [vertragPieces, List.map_append]
  -- Head of the trailing rests: always a clause keyword or the body brace.
  have headAfter : ∃ head tail, ((givesPieces gibt).map PrintedToken.value ++
      (keepsPieces haelt).map PrintedToken.value ++ (inducPieces folge).map PrintedToken.value ++
      bodyRest) = head :: tail ∧
      (head = keyword "gives" ∨ head = keyword "keeps" ∨ head = keyword "induc" ∨ head = openBrace) := by
    cases gibt with
    | some e =>
        exact ⟨_, _, by simp only [givesPieces, List.map_cons, List.map_nil, printGives_value,
          List.cons_append]; rfl, Or.inl rfl⟩
    | none =>
        cases haelt with
        | nil =>
            cases folge with
            | nat =>
                obtain ⟨t, h⟩ := bodyHead
                exact ⟨_, _, by simp only [givesPieces, keepsPieces, inducPieces, List.map_nil,
                  List.nil_append, h]; rfl, Or.inr (Or.inr (Or.inr rfl))⟩
            | lex =>
                exact ⟨_, _, by simp only [givesPieces, keepsPieces, inducPieces, List.map_cons,
                  List.map_nil, printInduc_value, List.cons_append, List.nil_append]; rfl, Or.inr (Or.inr (Or.inl rfl))⟩
            | strukturell =>
                exact ⟨_, _, by simp only [givesPieces, keepsPieces, inducPieces, List.map_cons,
                  List.map_nil, printInduc_value, List.cons_append, List.nil_append]; rfl, Or.inr (Or.inr (Or.inl rfl))⟩
        | cons n ns =>
            exact ⟨_, _, by simp only [givesPieces, keepsPieces, keepsPrint, List.map_cons, List.map_nil,
              printKeeps_value, List.cons_append, List.nil_append, List.append_assoc]; rfl, Or.inr (Or.inl rfl)⟩
  have headAfterGives : ∃ head tail, ((keepsPieces haelt).map PrintedToken.value ++
      (inducPieces folge).map PrintedToken.value ++ bodyRest) = head :: tail ∧
      (head = keyword "keeps" ∨ head = keyword "induc" ∨ head = openBrace) := by
    cases haelt with
    | nil =>
        cases folge with
        | nat =>
            obtain ⟨t, h⟩ := bodyHead
            exact ⟨_, _, by simp only [keepsPieces, inducPieces, List.map_nil, List.nil_append, h]; rfl,
              Or.inr (Or.inr rfl)⟩
        | lex =>
            exact ⟨_, _, by simp only [keepsPieces, inducPieces, List.map_cons, List.map_nil,
              printInduc_value, List.cons_append, List.nil_append]; rfl, Or.inr (Or.inl rfl)⟩
        | strukturell =>
            exact ⟨_, _, by simp only [keepsPieces, inducPieces, List.map_cons, List.map_nil,
              printInduc_value, List.cons_append, List.nil_append]; rfl, Or.inr (Or.inl rfl)⟩
    | cons n ns =>
        exact ⟨_, _, by simp only [keepsPieces, keepsPrint, List.map_cons, List.map_nil,
          printKeeps_value, List.cons_append, List.nil_append, List.append_assoc]; rfl, Or.inl rfl⟩
  have headAfterKeeps : ∃ head tail, ((inducPieces folge).map PrintedToken.value ++ bodyRest) =
      head :: tail ∧ (head = keyword "induc" ∨ head = openBrace) := by
    cases folge with
    | nat =>
        obtain ⟨t, h⟩ := bodyHead
        exact ⟨_, _, by simp only [inducPieces, List.map_nil, List.nil_append, h]; rfl, Or.inr rfl⟩
    | lex =>
        exact ⟨_, _, by simp only [inducPieces, List.map_cons, List.map_nil, printInduc_value,
          List.cons_append, List.nil_append]; rfl, Or.inl rfl⟩
    | strukturell =>
        exact ⟨_, _, by simp only [inducPieces, List.map_cons, List.map_nil, printInduc_value,
          List.cons_append, List.nil_append]; rfl, Or.inl rfl⟩
  refine .vertrag (afterNeeds := List.map PrintedToken.value (givesPieces gibt) ++
        List.map PrintedToken.value (keepsPieces haelt) ++
        List.map PrintedToken.value (inducPieces folge) ++ bodyRest)
      (afterGives := List.map PrintedToken.value (keepsPieces haelt) ++
        List.map PrintedToken.value (inducPieces folge) ++ bodyRest)
      (afterKeeps := List.map PrintedToken.value (inducPieces folge) ++ bodyRest)
      _ _ _ _ ?needsRead ?givesRead ?keepsRead ?inducRead
  · cases braucht with
    | none =>
        refine NeedsReads.absent (rest := List.map PrintedToken.value (givesPieces gibt) ++
          List.map PrintedToken.value (keepsPieces haelt) ++
          List.map PrintedToken.value (inducPieces folge) ++ bodyRest) fun tail h => ?_
        obtain ⟨head, t, heq, hor⟩ := headAfter
        rw [heq] at h
        have hhead := (List.cons.inj h).1
        rcases hor with rfl | rfl | rfl | rfl <;> exact absurd hhead (by intro h
          simp only [keyword, openBrace, comma, Token.word.injEq, Token.punctuation.injEq,
            String.reduceToList, List.cons.injEq, Char.reduceEq, reduceCtorEq, false_and,
            and_false] at h)
    | some e =>
        simp only [List.append_assoc]
        refine NeedsReads.printReads (rest := List.map PrintedToken.value (givesPieces gibt) ++
          (List.map PrintedToken.value (keepsPieces haelt) ++
          (List.map PrintedToken.value (inducPieces folge) ++ bodyRest))) e ?_
        obtain ⟨head, t, heq, hor⟩ := headAfter
        simp only [List.append_assoc] at heq
        rw [heq]
        rcases hor with rfl | rfl | rfl | rfl
        · have hw : keyword "gives" = .word "gives".toList := rfl
          rw [hw]
          exact noOperatorAtClauseWord
        · have hw : keyword "keeps" = .word "keeps".toList := rfl
          rw [hw]
          exact noOperatorAtClauseWord
        · have hw : keyword "induc" = .word "induc".toList := rfl
          rw [hw]
          exact noOperatorAtClauseWord
        · exact noOperatorAtOpenBrace
  · cases gibt with
    | none =>
        refine GivesReads.absent (rest := List.map PrintedToken.value (keepsPieces haelt) ++
          List.map PrintedToken.value (inducPieces folge) ++ bodyRest) fun tail h => ?_
        obtain ⟨head, t, heq, hor⟩ := headAfterGives
        rw [heq] at h
        have hhead := (List.cons.inj h).1
        rcases hor with rfl | rfl | rfl <;> exact absurd hhead (by intro h
          simp only [keyword, openBrace, comma, Token.word.injEq, Token.punctuation.injEq,
            String.reduceToList, List.cons.injEq, Char.reduceEq, reduceCtorEq, false_and,
            and_false] at h)
    | some e =>
        simp only [List.append_assoc]
        refine GivesReads.printReads (rest := List.map PrintedToken.value (keepsPieces haelt) ++
          (List.map PrintedToken.value (inducPieces folge) ++ bodyRest)) e ?_
        obtain ⟨head, t, heq, hor⟩ := headAfterGives
        simp only [List.append_assoc] at heq
        rw [heq]
        rcases hor with rfl | rfl | rfl
        · have hw : keyword "keeps" = .word "keeps".toList := rfl
          rw [hw]
          exact noOperatorAtClauseWord
        · have hw : keyword "induc" = .word "induc".toList := rfl
          rw [hw]
          exact noOperatorAtClauseWord
        · exact noOperatorAtOpenBrace
  · cases haelt with
    | nil =>
        refine KeepsReads.absent (rest := List.map PrintedToken.value (inducPieces folge) ++
          bodyRest) fun tail h => ?_
        obtain ⟨head, t, heq, hor⟩ := headAfterKeeps
        rw [heq] at h
        have hhead := (List.cons.inj h).1
        rcases hor with rfl | rfl <;> exact absurd hhead (by intro h
          simp only [keyword, openBrace, comma, Token.word.injEq, Token.punctuation.injEq,
            String.reduceToList, List.cons.injEq, Char.reduceEq, reduceCtorEq, false_and,
            and_false] at h)
    | cons n ns =>
        simp only [List.append_assoc]
        refine KeepsReads.printReads (rest := List.map PrintedToken.value (inducPieces folge) ++
          bodyRest) (n :: ns) (by intro h; cases h) ?_
        obtain ⟨head, t, heq, hor⟩ := headAfterKeeps
        intro tail h
        rw [heq] at h
        have hhead := (List.cons.inj h).1
        rcases hor with rfl | rfl <;> exact absurd hhead (by intro h
          simp only [keyword, openBrace, comma, Token.word.injEq, Token.punctuation.injEq,
            String.reduceToList, List.cons.injEq, Char.reduceEq, reduceCtorEq, false_and,
            and_false] at h)
  · cases folge with
    | nat =>
        refine .absent fun tail h => ?_
        obtain ⟨t, hbody⟩ := bodyHead
        rw [hbody] at h
        exact absurd (List.cons.inj h).1 (by intro h
          simp only [keyword, openBrace, comma, Token.word.injEq, Token.punctuation.injEq,
            String.reduceToList, List.cons.injEq, Char.reduceEq, reduceCtorEq, false_and,
            and_false] at h)
    | lex =>
        simp only [inducPieces, List.map_cons, List.map_nil, printInduc_value, printLex_value,
          List.cons_append, List.nil_append]
        exact .present .lex _ rfl
    | strukturell =>
        simp only [inducPieces, List.map_cons, List.map_nil, printInduc_value, printStrukturell_value,
          List.cons_append, List.nil_append]
        exact .present .strukturell _ rfl

end Gabbro.Core.Ast
