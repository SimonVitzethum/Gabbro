module

public import Core.Ast.LowLevel.Exec.Proofs.ExecCpuShared

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem cyclesLetVal : letName.print.value = letKeyword := by rfl
private theorem cyclesLetWordVal : Token.word letName.val = letKeyword := by rfl
private theorem cyclesCpuVal : (lowWord 'c' "pu").value = keyword "cpu" := by rfl
private theorem cyclesWordVal : (lowWord 'c' "ycles").value = keyword "cycles" := by rfl
private theorem cyclesAssignVal : printAssignment.value = assignment := by rfl
private theorem cyclesDotVal : printDot.value = dot := by rfl
private theorem cyclesSemicolonVal : printSemicolon.value = semicolon := by rfl
private theorem cyclesIdentVal (i : Identifier) : i.print.value = Token.word i.val := by rfl

private theorem cyclesPrintValues (dest : Identifier) :
    (ExecTree.cpuCycles dest).printPieces.map PrintedToken.value =
      [letKeyword, .word dest.val, assignment, keyword "cpu", dot, keyword "cycles", semicolon] := by
  simp only [ExecTree.printPieces, List.map_cons, List.map_append, List.map_nil,
    List.append_nil, List.nil_append, List.cons_append, cyclesLetVal, cyclesLetWordVal,
    cyclesIdentVal, cyclesAssignVal, cyclesCpuVal, cyclesDotVal, cyclesWordVal,
    cyclesSemicolonVal]

private theorem cyclesPrints (tree : ExecTree .cpuCycles) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | cpuCycles dest =>
    rw [cyclesPrintValues]
    rfl

private theorem cyclesDerivesSymbols {form : ExecForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : ExecTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

private theorem cyclesParseOfPrint (tree : ExecTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecParse tree.print tree := by
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
    (cyclesDerivesSymbols (semanticTokens pieces))
  change tree.production (canonicalTokens pieces)
  rw [align]
  exact prints

private theorem cyclesParse : ExecParseAussage .cpuCycles := by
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
      (cyclesDerivesSymbols (semanticTokens pieces))
    simpa only [canonicalTokens] using prod

private theorem cyclesInversion : ExecInversionAussage .cpuCycles := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  cases tree with
  | cpuCycles dest =>
    rw [cyclesPrintValues] at align
    exact align.trans prod.symm

private theorem cyclesEindeutig : ExecEindeutigAussage .cpuCycles := by
  intro first second tokens hfirst hsecond
  cases first with
  | cpuCycles d1 =>
    cases second with
    | cpuCycles d2 =>
      have ht : ([letKeyword, .word d1.val, assignment, keyword "cpu", dot,
          keyword "cycles", semicolon] : List Token) =
          [letKeyword, .word d2.val, assignment, keyword "cpu", dot,
            keyword "cycles", semicolon] := hfirst.symm.trans hsecond
      injection ht with _ htail
      injection htail with hw _
      have hd : d1 = d2 := Subtype.ext (by injection hw)
      subst d2
      rfl

private theorem cyclesDruck : ExecDruckAussage .cpuCycles := by
  intro tree
  constructor
  · exact cyclesPrints tree
  · exact cyclesParseOfPrint tree (cyclesPrints tree)

private theorem cyclesMeaning : CyclesMeaningAussage := by
  intro dest s c frame heval
  change (if (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted then
    some { (s.lokal c) with
      werte := Function.update (s.lokal c).werte dest
        (some (cyclesWert (s.lokal c) dest))
      result := some (.cyclesRead dest) } else none) = some frame at heval
  split at heval
  · rename_i hcond
    cases heval
    refine ⟨hcond.1, hcond.2, ⟨cyclesWert (s.lokal c) dest, ?_⟩, rfl⟩
    simp only [Function.update_self]
  · cases heval

private def cyclesC0 : Identifier := keywordName 'c' [] (by decide) (by intro c h; cases h)
private def cyclesC1 : Identifier := keywordName 'd' [] (by decide) (by intro c h; cases h)
private def cyclesC2 : Identifier := keywordName 'e' [] (by decide) (by intro c h; cases h)
private def cyclesC3 : Identifier := keywordName 'g' [] (by decide) (by intro c h; cases h)
private def cyclesScope : ExecScope := ⟨[], [], [], [], [], [cyclesC0, cyclesC1, cyclesC2, cyclesC3], []⟩

private theorem cyclesErfuellbarBei (dest : Nat) (name : Identifier)
    (hslot : cyclesScope.slotWert name = some dest) :
    ExecErfuellbarNach .cpuCycles fun «prefix» op =>
      ∃ decl, «prefix» = [.declareState decl] ∧ op = .readCycles dest := by
  let k : Katalog := Plattform.x86_64.katalog
  let decl : ExecStateDecl := ⟨64, .kernel, .off, []⟩
  let scope : ExecScope := cyclesScope
  let tree : ExecTree .cpuCycles := .cpuCycles name
  let op : ExecInstruction := .readCycles dest
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer
  let env : Katalog.Umgebung := Katalog.Umgebung.referenz k 1 sicht
  let pre : List ExecInstruction := [.declareState decl]
  let E : ExecUnit := execProgram k (pre ++ [op])
  let text : RawText := tree.print
  have hardware : Hardware k env := by
    apply Katalog.Umgebung.referenz_hardware k 1 sicht
    · simpa only [k] using Plattform.katalog_wohlgeformt .x86_64
    · omega
  obtain ⟨start, hstart⟩ :=
    Katalog.zulStart_erfuellbar (k := k) (h := env) (bild := image) hardware (by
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
        exact ⟨0, rfl⟩)
  let s0 : ExecState := (I.startzustand E start).2
  have hs0status : s0.status entryContext = .laeuft := by
    simp only [s0, I.startzustand, E, execProgram, execBoot, Zustand.start, entryContext, ↓reduceIte]
  have hs0pc : (s0.lokal entryContext).pc = 0 := by
    rfl
  have hs0states : (s0.lokal entryContext).states = [] := by
    rfl
  have hdecl : decl.wellformed := by
    decide
  let frame0 : ExecFrame := (s0.lokal entryContext).declare decl
  have heval0 : (.declareState decl : ExecInstruction).evaluate s0 entryContext = some frame0 := by
    change (if decl.wellformed then some ((s0.lokal entryContext).declare decl) else none) = some frame0
    rw [if_pos hdecl]
  let s : ExecState := frame0.advance entryContext s0
  have hsstatus : s.status entryContext = .laeuft := by
    simpa only [s, ExecFrame.advance] using hs0status
  have hspc : (s.lokal entryContext).pc = 1 := by
    simp only [s, ExecFrame.advance, Function.update_self, hs0pc]
  have hscurrent : (s.lokal entryContext).current = some 0 := by
    simp only [s, ExecFrame.advance, Function.update_self, frame0, ExecFrame.declare, hs0states]
  have shalted : (s.lokal entryContext).halted = false := by
    simp only [s, ExecFrame.advance, Function.update_self, frame0, ExecFrame.declare]
    rfl
  let next : ExecFrame := { (s.lokal entryContext) with
    werte := Function.update (s.lokal entryContext).werte dest
      (some (cyclesWert (s.lokal entryContext) dest))
    result := some (.cyclesRead dest) }
  have hcond : (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted := by
    constructor
    · rw [hscurrent]
      rfl
    · intro hh
      rw [shalted] at hh
      cases hh
  have heval : op.evaluate s entryContext = some next := by
    change (if (s.lokal entryContext).current.isSome ∧ ¬ (s.lokal entryContext).halted then
      some { (s.lokal entryContext) with
        werte := Function.update (s.lokal entryContext).werte dest
          (some (cyclesWert (s.lokal entryContext) dest))
        result := some (.cyclesRead dest) } else none) = some next
    rw [if_pos hcond]
  have hhead0 : E.system.kopf s0 entryContext = some (.declareState decl : ExecInstruction) := by
    change execHead [(.declareState decl : ExecInstruction), .readCycles dest] s0 entryContext =
      some (.declareState decl : ExecInstruction)
    unfold execHead
    rw [if_pos rfl, hs0status, hs0pc]
    dsimp
    simp only [List.getElem?_cons_zero, Option.bind_some]
    rw [if_pos (by rw [heval0]; rfl)]
  have hhead : E.system.kopf s entryContext = some op := by
    change execHead [(.declareState decl : ExecInstruction), .readCycles dest] s entryContext =
      some (.readCycles dest : ExecInstruction)
    unfold execHead
    rw [if_pos rfl, hsstatus, hspc]
    dsimp
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
      Option.bind_some]
    rw [if_pos (by rw [heval]; rfl)]
  have hstep0 : ((ExecInstruction.rule (.declareState decl : ExecInstruction)).ideal
      entryContext s0 () [plan] s) := by
    change ∃ frame : ExecFrame,
      (.declareState decl : ExecInstruction).evaluate s0 entryContext = some frame ∧
      [plan] = [plan] ∧ s = frame.advance entryContext s0
    exact ⟨frame0, heval0, rfl, rfl⟩
  have hreach : E.system.IErreichbar (I.startzustand E start).2 s := by
    change E.system.IErreichbar s0 s
    exact System.IErreichbar.schritt entryContext () [plan] System.IErreichbar.start
      ⟨.declareState decl, hhead0, hstep0⟩
  have hstep : E.system.ISchritt entryContext s () [plan] (next.advance entryContext s) := by
    refine ⟨op, hhead, ?_⟩
    exact ⟨next, heval, rfl, rfl⟩
  have himpl : E.system.ImplSchritt entryContext s () [plan] (next.advance entryContext s) := by
    refine ⟨op, hhead, ?_⟩
    exact ⟨next, heval, rfl, rfl⟩
  have hparse : ExecParse text tree := (cyclesDruck tree).2
  have hElab : elaborateExec scope tree = some op := by
    change Option.map ExecInstruction.readCycles (cyclesScope.slotWert name) =
      some (ExecInstruction.readCycles dest)
    rw [hslot]
    rfl
  have hbezeichnet : BezeichnetExec k scope text (execUnit k op) .cpuCycles := by
    refine ⟨tree, hparse, ?_⟩
    exact ⟨op, hElab, rfl⟩
  have haccepted : Annahme.Akzeptiert E := by
    change Annahme.Akzeptiert (execProgram k (pre ++ [op]))
    exact execProgramAkzeptiert k (Plattform.katalog_wohlgeformt .x86_64) (pre ++ [op])
  refine ⟨k, scope, tree, op, env, start, text, pre, s, next, ?_⟩
  refine ⟨⟨decl, rfl, rfl⟩, hardware, ?_, haccepted, ?_, ?_, ?_, ?_,
    hbezeichnet, hparse, hElab, hreach, hhead, heval, hstep, himpl⟩
  · change Katalog.ZulStart k env image start
    exact hstart
  · change ([] : List RawText).Nodup
    exact List.nodup_nil
  · change ([] : List RawText).Nodup
    exact List.nodup_nil
  · change ([] : List RawText).Nodup
    exact List.nodup_nil
  · change ([] : List RawText).Nodup
    exact List.nodup_nil

private theorem cyclesJoint : CyclesJointAussage := by
  exact cyclesErfuellbarBei 0 cyclesC0 (by
    change ([cyclesC0.val, cyclesC1.val, cyclesC2.val, cyclesC3.val] : List RawText).idxOf?
      cyclesC0.val = some 0
    simp only [List.idxOf?_cons, beq_self_eq_true, if_true])

theorem cycles_aussage : CyclesAussage := by
  refine ⟨?kern, cyclesMeaning, cyclesJoint⟩
  unfold execObligationsKern
  exact ⟨cyclesParse, cyclesInversion, cyclesEindeutig, cyclesDruck,
    execElaboriert .cpuCycles, execRealisiert .cpuCycles, execAnnahme .cpuCycles,
    execIdeal .cpuCycles, execEinheit .cpuCycles, execImpl .cpuCycles,
    execFortschritt .cpuCycles, execErhaltung .cpuCycles, execSicher .cpuCycles,
    execRegelAntwortSicher .cpuCycles, execAussen .cpuCycles, execKosten .cpuCycles,
    execSchranken, execEtiketten, execFluss⟩

end Gabbro.Core.Ast.LowLevel
