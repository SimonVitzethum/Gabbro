module

public import Core.Ast.LowLevel.Exec.Registry
public import Core.Ast.LowLevel.Exec.Proofs.ExecKern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- Grammar and acceptance ingredients shared by the low-level execution forms. -/

theorem execIdentVal (i : Identifier) : i.print.value = Token.word i.val := by rfl
theorem execOpenVal : printOpen.value = openParen := by rfl
theorem execCloseVal : printClose.value = closeParen := by rfl
theorem execCommaVal : printComma.value = comma := by rfl
theorem execSemiVal : printSemicolon.value = semicolon := by rfl
theorem execDotVal : printDot.value = dot := by rfl

theorem execPrintArgs (args : List Identifier) :
    ((args.map Identifier.print).intersperse printComma).map PrintedToken.value =
      (args.map (fun a => Token.word a.val)).intersperse comma := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => simp only [List.map_cons, List.map_nil, List.intersperse_singleton, execIdentVal]
      | cons y ys =>
          simp only [List.intersperse_cons_cons, List.map_cons]
          rw [execIdentVal x, execCommaVal]
          exact congrArg (fun l => Token.word x.val :: comma :: l) ih

theorem execDerivesSymbols {form : ExecForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : ExecTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

theorem execParseOfPrint {form : ExecForm} (tree : ExecTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecParse tree.print tree := by
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
    (execDerivesSymbols (semanticTokens pieces))
  change tree.production (canonicalTokens pieces)
  rw [align]
  exact prints

theorem execParseAll (form : ExecForm) : ExecParseAussage form := by
  intro text tree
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
      (execDerivesSymbols (semanticTokens pieces))
    simpa only [canonicalTokens] using prod

theorem execInversionAll (form : ExecForm) (canonical : ∀ tree : ExecTree form, List Token)
    (hcanonical : ∀ tree tokens, tree.production tokens ↔ tokens = canonical tree)
    (prints : ∀ tree : ExecTree form,
      tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecInversionAussage form := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  rw [align]
  have hp : canonical tree = tree.printPieces.map PrintedToken.value :=
    ((hcanonical tree (tree.printPieces.map PrintedToken.value)).1 (prints tree)).symm
  exact hp.symm.trans ((hcanonical tree tokens).1 prod).symm

theorem execDruckAll (form : ExecForm)
    (prints : ∀ tree : ExecTree form,
      tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecDruckAussage form := by
  intro tree
  exact ⟨prints tree, execParseOfPrint tree (prints tree)⟩

/-- A list of identifiers is determined by the word tokens of its comma-separated spelling. -/
theorem execIdentListOfTokens {a b : List Identifier}
    (h : List.intersperse comma (a.map (fun x => Token.word x.val)) =
      List.intersperse comma (b.map (fun x => Token.word x.val))) : a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons y ys =>
          cases ys with
          | nil => simp at h
          | cons z zs => simp at h
  | cons x xs ih =>
      cases b with
      | nil =>
          cases xs with
          | nil => simp at h
          | cons w ws => simp at h
      | cons y ys =>
          cases xs with
          | nil =>
              cases ys with
              | nil =>
                  have hh := congrArg List.head? h
                  change some (Token.word x.val) = some (Token.word y.val) at hh
                  have hval : x.val = y.val := by
                    injection hh with hword
                    simpa only [Token.word.injEq] using hword
                  have hxy : x = y := Subtype.ext hval
                  subst y
                  rfl
              | cons z zs =>
                  have hh := congrArg List.head? h
                  change some (Token.word x.val) = some (Token.word y.val) at hh
                  have hval : x.val = y.val := by
                    injection hh with hword
                    simpa only [Token.word.injEq] using hword
                  have hxy : x = y := Subtype.ext hval
                  subst y
                  simp at h
          | cons w ws =>
              cases ys with
              | nil =>
                  have hh := congrArg List.head? h
                  change some (Token.word x.val) = some (Token.word y.val) at hh
                  have hval : x.val = y.val := by
                    injection hh with hword
                    simpa only [Token.word.injEq] using hword
                  have hxy : x = y := Subtype.ext hval
                  subst y
                  simp at h
              | cons z zs =>
                  injection h with hheadEq htail1
                  injection htail1 with hcomma htail
                  have hval : x.val = y.val := by
                    simpa only [Token.word.injEq] using hheadEq
                  have hxy : x = y := Subtype.ext hval
                  subst y
                  exact congrArg (List.cons x) (ih htail)

theorem execOneBeqOne : (1 == 1) = true := by decide

theorem execCommaNeClose : comma != closeParen := by decide

theorem execIdentWordNeClose (i : Identifier) : Token.word i.val != closeParen := by rfl
theorem execCloseParenStop : (closeParen != closeParen) = false := by decide

theorem execTakeWhileSingle (i : Identifier) (tail : List Token) :
    (Token.word i.val :: closeParen :: tail).takeWhile (fun t => t != closeParen) =
      [Token.word i.val] := by
  rw [List.takeWhile_cons]
  rw [if_pos (execIdentWordNeClose i)]
  rw [List.takeWhile_cons]
  rw [if_neg (by
    intro h
    rw [execCloseParenStop] at h
    cases h)]

theorem execArgsTakeWhile (args : List Identifier) (tail : List Token) :
    ((args.map (fun a => Token.word a.val)).intersperse comma ++ closeParen :: tail).takeWhile
        (fun t => t != closeParen) =
      (args.map (fun a => Token.word a.val)).intersperse comma := by
  induction args with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil =>
          change (Token.word x.val :: closeParen :: tail).takeWhile
              (fun t => t != closeParen) = [Token.word x.val]
          exact execTakeWhileSingle x tail
      | cons y ys =>
          simp only [List.map_cons, List.intersperse_cons_cons, List.cons_append,
            List.takeWhile_cons, execIdentWordNeClose, execCommaNeClose, ↓reduceIte]
          exact congrArg (fun l => Token.word x.val :: comma :: l) ih

def execSecondLast {α : Type} (xs : List α) : Option α :=
  match xs.reverse with
  | [] => none
  | [_] => none
  | _ :: y :: _ => some y

def execFourthLast {α : Type} (xs : List α) : Option α :=
  match xs.reverse with
  | [] => none
  | [_] => none
  | [_, _] => none
  | [_, _, _] => none
  | _ :: _ :: _ :: w :: _ => some w

def execThirdLast {α : Type} (xs : List α) : Option α :=
  match xs.reverse with
  | [] => none
  | [_] => none
  | [_, _] => none
  | _ :: _ :: z :: _ => some z

theorem execSecondLastAppend {α : Type} (xs : List α) (a b : α) :
    execSecondLast (xs ++ [a, b]) = some a := by
  simp only [execSecondLast, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

theorem execFourthLastAppend {α : Type} (xs : List α) (a b c d : α) :
    execFourthLast (xs ++ [a, b, c, d]) = some a := by
  simp only [execFourthLast, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append]

theorem execThirdLastAppend {α : Type} (xs : List α) (a b c : α) :
    execThirdLast (xs ++ [a, b, c]) = some a := by
  simp only [execThirdLast, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]

theorem execSuspendFailureTokens (resume failure : Identifier) (args : List Identifier) :
    execSecondLast ([keyword "suspend", keyword "system", keyword "resume", keyword "at",
      .word resume.val, openParen] ++ (args.map (fun a => .word a.val)).intersperse comma ++
      [closeParen, keyword "else", .word failure.val, semicolon]) = some (.word failure.val) := by
  simp only [execSecondLast, execThirdLast, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]

theorem execMicrocodeFailureTokens (blob failure : Identifier) :
    execSecondLast ([keyword "cpu", dot, keyword "update", keyword "microcode", .word blob.val,
      keyword "else", .word failure.val, semicolon]) = some (.word failure.val) := by
  simp only [execSecondLast, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]

theorem execStartCoreFailureTokens (core target stack failure : Identifier)
    (args : List Identifier) :
    execSecondLast ([keyword "start", keyword "core", .word core.val, keyword "at",
      .word target.val, openParen] ++ (args.map (fun a => .word a.val)).intersperse comma ++
      [closeParen, keyword "stack", .word stack.val, keyword "else", .word failure.val,
        semicolon]) = some (.word failure.val) := by
  simp only [execSecondLast, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]

theorem execStartCoreStackTokens (core target stack failure : Identifier)
    (args : List Identifier) :
    execFourthLast ([keyword "start", keyword "core", .word core.val, keyword "at",
      .word target.val, openParen] ++ (args.map (fun a => .word a.val)).intersperse comma ++
      [closeParen, keyword "stack", .word stack.val, keyword "else", .word failure.val,
        semicolon]) = some (.word stack.val) := by
  simp only [execFourthLast, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append]

theorem execHeadAt (k : Katalog) (code : List ExecInstruction) (s : ExecState)
    (op : ExecInstruction) (i : Nat) (hstatus : s.status entryContext = .laeuft)
    (hpc : (s.lokal entryContext).pc = i) (hget : code[i]? = some op)
    (heval : (op.evaluate s entryContext).isSome = true) :
    (execProgram k code).system.kopf s entryContext = some op := by
  change execHead code s entryContext = some op
  unfold execHead
  rw [if_pos rfl, hstatus, hpc, hget]
  dsimp
  rw [if_pos heval]

theorem execImageGueltigX86 : image.gueltig (Plattform.x86_64).ziel := by
  refine ⟨List.Mem.head _, ?_, ?_⟩
  · intro a byte present
    change (if a = 0 then some 0 else none) = some byte at present
    split at present
    · rename_i atZero
      subst a
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · cases present
  · intro a mem
    have h : a = 0 := List.mem_singleton.mp mem
    subst a
    exact ⟨0, rfl⟩

theorem execZulStartX86 {k : Katalog} {h : Katalog.Umgebung}
    (hw : Hardware k h) (img : image.gueltig k.plattform.ziel) :
    Katalog.ZulStart k h image
      ⟨0, (fun i => if i = 0 then some 0 else none), [], (fun _ => none), h.politik.sicht 0 []⟩ := by
  refine ⟨img, hw.kerne, ?_, ?_, List.Pairwise.nil, ?_, ?_, rfl⟩
  · intro i hi
    refine ⟨0, ?_⟩
    change (if i = 0 then some 0 else none) = some 0
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    rfl
  · intro i c hc
    change (if i = 0 then some 0 else none) = some c at hc
    split at hc
    · rename_i hi
      subst i
      cases hc
      constructor
      · change 0 < 1
        omega
      · simpa using hw.kerne
    · cases hc
  · intro r hr
    cases hr
  · intro a byte hb
    cases hb

theorem execKlauselnWahrX86 (k : Katalog) (code : List ExecInstruction) :
    KlauselnWahr (execProgram k code) := by
  intro ρ lauf
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    cases hp
  · intro t p hp
    cases hp
  · intro t done p hp
    cases hp

theorem execWaechterHaltenX86 (k : Katalog) (code : List ExecInstruction) :
    WaechterHalten (execProgram k code) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ lauf t op args bedarf
    dsimp [kanonischeVerwendung, execProgram, Quelltabellen.leer] at bedarf
    cases bedarf
  · intro ρ lauf t
    rintro ⟨C, nonempty, blocked⟩
    obtain ⟨c, hc⟩ := nonempty
    obtain ⟨b, hblock, _, _, _⟩ := blocked c hc
    exact hblock
  · intro ρ lauf t l h _ hne
    exact (hne rfl).elim

theorem execAkzeptiertX86 (code : List ExecInstruction) :
    Akzeptiert (execProgram Plattform.x86_64.katalog code) := by
  refine ⟨?_, execKlauselnWahrX86 _ code, execWaechterHaltenX86 _ code⟩
  refine ⟨by simpa only [execProgram] using Plattform.katalog_wohlgeformt .x86_64, ?_, ?_, ?_, ?_, ?_, ?_, List.nodup_nil⟩
  · intro i
    exact execRegelLokal Plattform.x86_64.katalog i
  · exact ⟨zulassung_m2 _, by
      apply aussen_gueltig_aus_kontext
      intro run t s c w spur s' step
      cases step with
      | kontext _ _ regel execute =>
          obtain ⟨_, _, frame, _, planEq, rfl⟩ := regel
          cases (List.cons.inj planEq).1
          obtain ⟨rfl, rfl⟩ := execGenauInternal execute
          exact ⟨⟨fun _ mem => (List.not_mem_nil mem).elim, [],
            (List.append_nil _).symm, fun _ mem => (List.not_mem_nil mem).elim⟩, fun h => h⟩⟩
  · exact execProgramFlussLokal _ code
  · exact schrankenLokal_leer rfl rfl rfl
  · exact Gabbro.Core.Annahme.abschnittWartefrei_ohne_blockade _ fun _ _ _ hb => hb
  · exact execDomaenenLokal _ _

end Gabbro.Core.Ast.LowLevel
