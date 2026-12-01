module

public import Core.Ast.Program.WrittenTypeGrammar

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

private theorem intSpelling_not_text : ∀ (s : Bool) (w : Nat), keyword "string" ≠ .word (intSpelling s w) := by
  intro s w same
  cases s <;> cases same
private theorem intSpelling_not_option : ∀ (s : Bool) (w : Nat), keyword "option" ≠ .word (intSpelling s w) := by
  intro s w same
  cases s <;> cases same
private theorem intSpelling_not_index : ∀ (s : Bool) (w : Nat), intSpelling s w ≠ "index".toList := by
  intro s w h
  cases s with
  | false => cases h
  | true =>
    have tail : (toString w).toList = ['n', 'd', 'e', 'x'] := (List.cons.inj h).2
    have digits : (toString w).toList = Nat.toDigits 10 w := by
      rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
    have member : 'n' ∈ Nat.toDigits 10 w := by
      rw [← digits, tail]
      exact List.mem_cons_self
    have digit := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) member
    contradiction

local macro "different_type_head" equal:ident : tactic =>
  `(tactic|
    (have head := (List.cons.inj $equal).1
     first
     | (simp only [keyword, openBracket, openParen, String.reduceToList, Token.word.injEq,
         List.cons.injEq, Char.reduceEq, false_and, reduceCtorEq] at head; done)
     | (cases head; done)))

local macro "different_integer_head" equal:ident : tactic =>
  `(tactic|
    (have head := Token.word.inj (List.cons.inj $equal).1
     unfold intSpelling at head
     split at head <;> cases head))

private theorem textType_det
    (other : TypeReads scope input out rest')
    (equality : keyword "string" :: keyword "max" :: .natural capacity :: rest = input) :
    WrittenType.text capacity = out ∧ rest = rest' := by
  cases other with
  | text =>
    simp only [List.cons.injEq, Token.natural.injEq, true_and] at equality
    obtain ⟨rfl, rfl⟩ := equality
    exact ⟨rfl, rfl⟩
  | integer => exact (intSpelling_not_text _ _ (List.cons.inj equality).1).elim
  | interval => exact (intSpelling_not_text _ _ (List.cons.inj equality).1).elim
  | _ => different_type_head equality

private theorem carrierIndex_det
    (carrier : Identifier) (resolved : scope.carrierCount carrier = some count)
    (other : TypeReads scope input out rest')
    (equality : keyword "index" :: keyword "into" :: .word carrier.val :: rest = input) :
    WrittenType.index carrier count = out ∧ rest = rest' := by
  cases other with
  | index otherCarrier otherResolved =>
    simp only [List.cons.injEq, Token.word.injEq, true_and] at equality
    obtain ⟨spelling, rfl⟩ := equality
    cases Subtype.ext spelling
    cases Option.some.inj (resolved.symm.trans otherResolved)
    exact ⟨rfl, rfl⟩
  | integer =>
    exact (intSpelling_not_index _ _ (Token.word.inj (List.cons.inj equality).1).symm).elim
  | interval =>
    exact (intSpelling_not_index _ _ (Token.word.inj (List.cons.inj equality).1).symm).elim
  | _ => different_type_head equality

private theorem carrierOption_det
    (carrier : Identifier) (resolved : scope.carrierCount carrier = some count)
    (other : TypeReads scope input out rest')
    (equality : keyword "option" :: keyword "index" :: keyword "into" :: .word carrier.val :: rest = input) :
    WrittenType.indexOption carrier count = out ∧ rest = rest' := by
  cases other with
  | indexOption otherCarrier otherResolved =>
    simp only [List.cons.injEq, Token.word.injEq, true_and] at equality
    obtain ⟨spelling, rfl⟩ := equality
    cases Subtype.ext spelling
    cases Option.some.inj (resolved.symm.trans otherResolved)
    exact ⟨rfl, rfl⟩
  | integer => exact (intSpelling_not_option _ _ (List.cons.inj equality).1).elim
  | interval => exact (intSpelling_not_option _ _ (List.cons.inj equality).1).elim
  | _ => different_type_head equality

-- Mirror ExprReads.deterministic, dispatch on the width spelling and then on in.
theorem TypeReads.deterministic (left : TypeReads scope input a rest) (right : TypeReads scope input b more) :
    a = b ∧ rest = more := by
  have not_bool : ∀ (s : Bool) (w : Nat), intSpelling s w ≠ "bool".toList := by
    intro s w h
    cases s <;> cases h
  have spelling_inj : ∀ {s w s' w'}, intSpelling s w = intSpelling s' w' → s = s' ∧ w = w' := by
    intro s w s' w' h
    have hh := congrArg List.head? h; have ht := congrArg List.tail h
    have hc : (if s then 'i' else 'u') = (if s' then 'i' else 'u') := Option.some.inj hh
    have hs : s = s' := by cases s <;> cases s' <;> first | rfl | cases hc
    cases hs
    have ht' : (toString w).toList = (toString w').toList := by simpa only [intSpelling, List.tail_cons] using ht
    have hdigits : Nat.toDigits 10 w = Nat.toDigits 10 w' := by
      simpa only [Nat.toString_eq_ofList_toDigits, String.toList_ofList] using ht'
    have hv : w = w' := by
      have hv' := congrArg (fun l => Nat.ofDigitChars 10 l 0) hdigits
      simpa only [Nat.ofDigitChars_ten_toDigits] using hv'
    exact ⟨rfl, hv⟩
  refine (TypeReads.rec
    (motive_1 := fun input tree rest _deriv => ∀ (input' : List Token) (b' : WrittenType) (more' : List Token),
      TypeReads scope input' b' more' → input = input' → tree = b' ∧ rest = more')
    (motive_2 := fun input tree rest _ =>
      ∀ input' tree' rest', TypeItemsTail scope input' tree' rest' →
        input = input' → tree = tree' ∧ rest = rest')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ left) input b more right rfl
  · intro rest input' b' more' rightDeriv hEq
    cases rightDeriv
    case bool => injection hEq with hword htail; exact ⟨rfl, htail⟩
    case integer valid' closed' =>
        injection hEq with hword htail; injection hword with hspell
        exact (not_bool _ _ hspell.symm).elim
    case interval valid' loRead' hiRead' =>
        injection hEq with hword htail; injection hword with hspell
        exact (not_bool _ _ hspell.symm).elim
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro signed width rest valid closed input' b' more' rightDeriv hEq
    cases rightDeriv
    case bool =>
        injection hEq with hword htail; injection hword with hspell
        exact (not_bool _ _ hspell).elim
    case integer valid' closed' =>
        injection hEq with hword htail; injection hword with hspell
        obtain ⟨hs, hw⟩ := spelling_inj hspell
        cases hs; cases hw; exact ⟨rfl, htail⟩
    case interval valid' loRead' hiRead' =>
        injection hEq with hword htail; injection hword with hspell
        exact (closed _ htail).elim
    case index =>
      exact (intSpelling_not_index _ _ (Token.word.inj (List.cons.inj hEq).1)).elim
    case text =>
      exact (intSpelling_not_text _ _ (List.cons.inj hEq).1.symm).elim
    case indexOption =>
      exact (intSpelling_not_option _ _ (List.cons.inj hEq).1.symm).elim
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro signed width lo hi input more rest valid loRead hiRead input' b' more' rightDeriv hEq
    cases rightDeriv
    case bool =>
        injection hEq with hword htail; injection hword with hspell
        exact (not_bool _ _ hspell).elim
    case integer valid' closed' =>
        injection hEq with hword htail; injection hword with hspell
        exact (closed' _ htail.symm).elim
    case interval valid' loRead' hiRead' =>
        injection hEq with hword htail; injection hword with hspell
        obtain ⟨hs, hw⟩ := spelling_inj hspell
        cases hs; cases hw; cases htail
        obtain ⟨hlo, hmore⟩ := SignedReads.deterministic loRead loRead'
        cases hmore
        obtain ⟨hhi, hrest⟩ := SignedReads.deterministic hiRead hiRead'
        cases hlo; cases hhi; exact ⟨rfl, hrest⟩
    case index =>
      exact (intSpelling_not_index _ _ (Token.word.inj (List.cons.inj hEq).1)).elim
    case text =>
      exact (intSpelling_not_text _ _ (List.cons.inj hEq).1.symm).elim
    case indexOption =>
      exact (intSpelling_not_option _ _ (List.cons.inj hEq).1.symm).elim
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro _ _ _ _ count bound elementRead boundRead ih input' out rest' other equality
    cases other with
    | array otherCount otherBound otherElement otherBoundRead =>
      obtain ⟨rfl, suffix⟩ := ih _ _ _ otherElement (List.cons.inj equality).2
      cases (List.cons.inj suffix).2
      obtain ⟨same, more⟩ := ExprReads.deterministic boundRead otherBoundRead
      have types := congrArg Sigma.fst same
      have counts : count = otherCount := by
        have endpoints : (count : Int) = otherCount := by injection types
        omega
      cases counts
      exact ⟨rfl, (List.cons.inj more).2⟩
    | _ => different_type_head equality
  · intro _ _ _ _ _ _ _ firstRead secondRead tailRead firstDet secondDet tailDet input' out rest' other equality
    cases other with
    | tuple otherFirst otherSecond otherTail =>
      obtain ⟨rfl, firstSuffix⟩ := firstDet _ _ _ otherFirst (List.cons.inj equality).2
      cases (List.cons.inj firstSuffix).2
      obtain ⟨rfl, rfl⟩ := secondDet _ _ _ otherSecond rfl
      obtain ⟨rfl, rfl⟩ := tailDet _ _ _ otherTail rfl
      exact ⟨rfl, rfl⟩
    | _ => different_type_head equality
  · intros
    exact textType_det (by assumption) (by assumption)
  · intros
    exact carrierIndex_det _ (by assumption) (by assumption) (by assumption)
  · intros
    exact carrierOption_det _ (by assumption) (by assumption) (by assumption)
  · intro rest space input' out rest' other equality
    cases other with
    | address otherSpace =>
      have operands := (List.cons.inj (List.cons.inj equality).2).2
      have nameEq := Token.word.inj (List.cons.inj operands).1
      cases LowLevel.AddressSpace.name_injective (String.toList_injective nameEq)
      exact ⟨rfl, (List.cons.inj (List.cons.inj operands).2).2⟩
    | integer => different_integer_head equality
    | interval => different_integer_head equality
    | _ => different_type_head equality
  · intro rest input' out rest' other equality
    cases other with
    | ownedRegion =>
      exact ⟨rfl, List.append_cancel_left (as := LowLevel.ownedRegionTokens) equality⟩
    | integer => different_integer_head equality
    | interval => different_integer_head equality
    | _ => different_type_head equality
  · intro space recht referent input rest valid read ih input' out rest' other equality
    cases other with
    | ptr otherValid otherRead =>
      have step1 := (List.cons.inj (List.cons.inj equality).2).2
      have nameEq := Token.word.inj (List.cons.inj step1).1
      cases LowLevel.AddressSpace.name_injective (String.toList_injective nameEq)
      have step2 := (List.cons.inj (List.cons.inj step1).2).2
      have spellingEq := Token.word.inj (List.cons.inj step2).1
      cases PtrRecht.spelling_injective spellingEq
      have step3 := (List.cons.inj (List.cons.inj step2).2).2
      obtain ⟨rfl, rfl⟩ := ih _ _ _ otherRead step3
      exact ⟨rfl, rfl⟩
    | integer => different_integer_head equality
    | interval => different_integer_head equality
    | _ => different_type_head equality
  · intro _ _ _ secret read ih input' out rest' other equality
    cases other with
    | classified otherSecret otherRead =>
      have suffix := (List.cons.inj equality).2
      cases printTypeLevel_injective (List.cons.inj suffix).1
      obtain ⟨rfl, same⟩ := ih _ _ _ otherRead (List.cons.inj (List.cons.inj suffix).2).2
      exact ⟨rfl, (List.cons.inj same).2⟩
    | _ => different_type_head equality
  · intro inner input rest valid read ih input' b' more' rightDeriv hEq
    cases rightDeriv
    case wrap valid' read' =>
      obtain ⟨rfl, rfl⟩ := ih _ _ _ read' (List.cons.inj hEq).2
      exact ⟨rfl, rfl⟩
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro base field hi lo scale baseInput fieldInput rest valid baseRead fieldRead baseIH fieldIH
      input' b' more' rightDeriv hEq
    cases rightDeriv
    case embed valid' baseRead' fieldRead' =>
      have baseTail := (List.cons.inj hEq).2
      obtain ⟨rfl, fieldEq⟩ := baseIH _ _ _ baseRead' baseTail
      have fieldTail := (List.cons.inj fieldEq).2
      obtain ⟨rfl, suffixEq⟩ := fieldIH _ _ _ fieldRead' fieldTail
      have t1 := (List.cons.inj suffixEq).2
      cases (List.cons.inj t1).1
      have t2 := (List.cons.inj t1).2
      have t3 := (List.cons.inj t2).2
      cases (List.cons.inj t3).1
      have t4 := (List.cons.inj t3).2
      have t5 := (List.cons.inj t4).2
      have t6 := (List.cons.inj t5).2
      cases (List.cons.inj t6).1
      exact ⟨rfl, (List.cons.inj t6).2⟩
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro spelling denotation input rest valid read ih input' b' more' rightDeriv hEq
    cases rightDeriv
    case raw valid' read' =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      cases (List.cons.inj e2).1
      have e3 := (List.cons.inj e2).2
      have e4 := (List.cons.inj e3).2
      obtain ⟨rfl, rfl⟩ := ih _ _ _ read' (List.cons.inj e4).2
      exact ⟨rfl, rfl⟩
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro params rest input' b' more' rightDeriv hEq
    cases rightDeriv
    case entryVoid =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      have e3 := (List.cons.inj e2).2
      cases (List.cons.inj e3).1
      have e4 := (List.cons.inj e3).2
      have e5 := (List.cons.inj e4).2
      have e6 := (List.cons.inj e5).2
      exact ⟨rfl, (List.cons.inj e6).2⟩
    case entryResult valid' read' =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      have e3 := (List.cons.inj e2).2
      have e4 := (List.cons.inj e3).2
      cases (List.cons.inj (List.cons.inj e4).2).1
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro params result input rest valid read ih input' b' more' rightDeriv hEq
    cases rightDeriv
    case entryVoid =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      have e3 := (List.cons.inj e2).2
      have e4 := (List.cons.inj e3).2
      cases (List.cons.inj (List.cons.inj e4).2).1
    case entryResult valid' read' =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      have e3 := (List.cons.inj e2).2
      cases (List.cons.inj e3).1
      have e4 := (List.cons.inj e3).2
      have e5 := (List.cons.inj e4).2
      obtain ⟨rfl, rfl⟩ := ih _ _ _ read' (List.cons.inj e5).2
      exact ⟨rfl, rfl⟩
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro spec closed input rest valid read ih input' b' more' rightDeriv hEq
    cases rightDeriv
    case dynPlain valid' read' =>
      have e1 := (List.cons.inj hEq).2
      cases (List.cons.inj e1).1
      have e2 := (List.cons.inj e1).2
      have e3 := (List.cons.inj e2).2
      have e4 := (List.cons.inj e3).2
      obtain ⟨rfl, rfl⟩ := ih _ _ _ read' (List.cons.inj e4).2
      exact ⟨rfl, rfl⟩
    case dynEffects valid' read' =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      cases (List.cons.inj (List.cons.inj e2).2).1
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro spec effects closed input rest valid read ih input' b' more' rightDeriv hEq
    cases rightDeriv
    case dynPlain valid' read' =>
      have e1 := (List.cons.inj hEq).2
      have e2 := (List.cons.inj e1).2
      cases (List.cons.inj (List.cons.inj e2).2).1
    case dynEffects valid' read' =>
      have e1 := (List.cons.inj hEq).2
      cases (List.cons.inj e1).1
      have e2 := (List.cons.inj e1).2
      have e3 := (List.cons.inj e2).2
      have e4 := (List.cons.inj e3).2
      cases (List.cons.inj e4).1
      have e5 := (List.cons.inj e4).2
      have e6 := (List.cons.inj e5).2
      obtain ⟨rfl, rfl⟩ := ih _ _ _ read' (List.cons.inj e6).2
      exact ⟨rfl, rfl⟩
    all_goals first | different_type_head hEq | different_integer_head hEq
  · intro rest input' out rest' other equality
    cases other with
    | close => exact ⟨rfl, (List.cons.inj equality).2⟩
    | comma _ _ => cases equality
  · intro _ _ _ _ _ headRead tailRead headDet tailDet input' out rest' other equality
    cases other with
    | close => cases equality
    | comma otherHead otherTail =>
      obtain ⟨rfl, rfl⟩ := headDet _ _ _ otherHead (List.cons.inj equality).2
      obtain ⟨rfl, rfl⟩ := tailDet _ _ _ otherTail rfl
      exact ⟨rfl, rfl⟩


-- Mirror ExprReads.consumes for the signed interval endpoints.
theorem TypeReads.consumes (read : TypeReads scope input a rest) : rest <:+ input := by
  have signed_suffix : ∀ {inp n out}, SignedReads inp n out → out <:+ inp := by
    intro inp n out r
    cases r with
    | positive => exact List.suffix_cons _ _
    | negative => exact (List.suffix_cons _ _).trans (List.suffix_cons _ _)
  refine TypeReads.rec
    (motive_1 := fun input _ rest _ => rest <:+ input)
    (motive_2 := fun input _ rest _ => rest <:+ input)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ read
  · intros; exact List.suffix_cons _ _
  · intros; exact List.suffix_cons _ _
  · intros
    rename_i loRead hiRead
    exact ((signed_suffix hiRead).trans
      ((List.suffix_cons _ _).trans (signed_suffix loRead))).trans
      ((List.suffix_cons _ _).trans (List.suffix_cons _ _))
  · intros
    rename_i _ boundRead elementSuffix
    exact ((List.suffix_cons _ _).trans (ExprReads.consumes boundRead)).trans
      (((List.suffix_cons _ _).trans elementSuffix).trans (List.suffix_cons _ _))
  · intros
    rename_i firstSuffix secondSuffix tailSuffix
    exact (tailSuffix.trans (secondSuffix.trans
      ((List.suffix_cons _ _).trans firstSuffix))).trans (List.suffix_cons _ _)
  · intros
    exact ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
  · intros
    exact ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
  · intros
    exact (((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans
      (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
  · intro rest space; exact List.suffix_append space.tokens rest
  · intro rest; exact List.suffix_append LowLevel.ownedRegionTokens rest
  · intro space recht referent input rest valid read ih
    exact ih.trans (List.suffix_append
      [keyword "ptr", .punctuation ['<'], keyword space.name, comma, recht.token, .punctuation ['>']] _)
  · intro _ _ rest secret read ih
    exact ((List.suffix_cons _ _).trans ih).trans
      (List.suffix_append [.punctuation ['@'], (printTypeLevel secret).value, openParen] _)
  · intro inner input rest valid read ih
    exact ih.trans (List.suffix_cons _ _)
  · intro base field hi lo scale baseInput fieldInput rest valid baseRead fieldRead baseIH fieldIH
    have s1 : rest <:+ .natural scale :: rest := List.suffix_cons _ _
    have s2 : .natural scale :: rest <:+ keyword "scale" :: .natural scale :: rest :=
      List.suffix_cons _ _
    have s3 : keyword "scale" :: .natural scale :: rest <:+
        closeBracket :: keyword "scale" :: .natural scale :: rest :=
      List.suffix_cons _ _
    have s4 : closeBracket :: keyword "scale" :: .natural scale :: rest <:+
        .natural lo :: closeBracket :: keyword "scale" :: .natural scale :: rest :=
      List.suffix_cons _ _
    have s5 : .natural lo :: closeBracket :: keyword "scale" :: .natural scale :: rest <:+
        colon :: .natural lo :: closeBracket :: keyword "scale" :: .natural scale :: rest :=
      List.suffix_cons _ _
    have s6 : colon :: .natural lo :: closeBracket :: keyword "scale" :: .natural scale :: rest <:+
        .natural hi :: colon :: .natural lo :: closeBracket :: keyword "scale" ::
          .natural scale :: rest :=
      List.suffix_cons _ _
    have s7 : .natural hi :: colon :: .natural lo :: closeBracket :: keyword "scale" ::
          .natural scale :: rest <:+
        openBracket :: .natural hi :: colon :: .natural lo :: closeBracket :: keyword "scale" ::
          .natural scale :: rest :=
      List.suffix_cons _ _
    exact ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans
      (fieldIH.trans ((List.suffix_cons _ _).trans (baseIH.trans (List.suffix_cons _ _))))
  · intro spelling denotation input rest valid read ih
    exact ih.trans (List.suffix_append
      [keyword "raw", openBrace, .string spelling, closeBrace, keyword "is"] _)
  · intro params rest
    exact List.suffix_append
      [keyword "entry", keyword "fn", openParen, .string params, closeParen,
        keyword "returns", keyword "nothing"] _
  · intro params result input rest valid read ih
    exact ih.trans (List.suffix_append
      [keyword "entry", keyword "fn", openParen, .string params, closeParen, arrow] _)
  · intro spec closed input rest valid read ih
    exact ih.trans (List.suffix_append
      [keyword "dyn", .string spec, keyword "effects", keyword "none", keyword "is"] _)
  · intro spec effects closed input rest valid read ih
    exact ih.trans (List.suffix_append
      [keyword "dyn", .string spec, keyword "effects", openBrace, .string effects,
        closeBrace, keyword "is"] _)
  · intros; exact List.suffix_cons _ _
  · intros
    rename_i headSuffix tailSuffix
    exact (tailSuffix.trans headSuffix).trans (List.suffix_cons _ _)


end Gabbro.Core.Ast
