module

public import Core.Ast.LowLevel.Exec.Proofs.ExecCpuShared

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem capsLetVal : letName.print.value = letKeyword := by rfl
private theorem capsLetWordVal : Token.word letName.val = letKeyword := by rfl
private theorem capsCpuVal : (lowWord 'c' "pu").value = keyword "cpu" := by rfl
private theorem capsCapsVal : (lowWord 'c' "aps").value = keyword "caps" := by rfl
private theorem capsHasVal : (lowWord 'h' "as").value = keyword "has" := by rfl
private theorem capsAssignVal : printAssignment.value = assignment := by rfl
private theorem capsDotVal : printDot.value = dot := by rfl
private theorem capsOpenVal : printOpen.value = openParen := by rfl
private theorem capsCloseVal : printClose.value = closeParen := by rfl
private theorem capsSemicolonVal : printSemicolon.value = semicolon := by rfl
private theorem capsIdentVal (i : Identifier) : i.print.value = Token.word i.val := by rfl
private theorem capsElseVal : (lowWord 'e' "lse").value = keyword "else" := by rfl

private theorem capsPrintValuesNone (dest handler : Identifier) :
    (ExecTree.cpuCaps dest none handler).printPieces.map PrintedToken.value =
      [letKeyword, .word dest.val, assignment, keyword "cpu", dot, keyword "caps",
        keyword "else", .word handler.val, semicolon] := by
  simp only [ExecTree.printPieces, Option.map_none, Option.getD_none, List.map_cons,
    List.map_append, List.map_nil, List.append_nil, List.nil_append, List.cons_append,
    capsLetVal, capsLetWordVal, capsIdentVal, capsAssignVal, capsCpuVal,
    capsDotVal, capsCapsVal, capsElseVal, capsSemicolonVal]

private theorem capsPrintValuesSome (dest f handler : Identifier) :
    (ExecTree.cpuCaps dest (some f) handler).printPieces.map PrintedToken.value =
      [letKeyword, .word dest.val, assignment, keyword "cpu", dot, keyword "caps",
        dot, keyword "has", openParen, .word f.val, closeParen,
        keyword "else", .word handler.val, semicolon] := by
  simp only [ExecTree.printPieces, Option.map_some, Option.getD_some, List.map_cons,
    List.map_append, List.map_nil, List.append_nil, List.nil_append, List.cons_append,
    capsLetVal, capsLetWordVal, capsIdentVal, capsAssignVal, capsCpuVal,
    capsDotVal, capsCapsVal, capsHasVal, capsOpenVal, capsCloseVal, capsElseVal,
    capsSemicolonVal]

private theorem capsPrints (tree : ExecTree .cpuCaps) :
    tree.production (tree.printPieces.map PrintedToken.value) := by
  cases tree with
  | cpuCaps dest feature handler =>
    cases feature with
    | none =>
      rw [capsPrintValuesNone]
      exact Or.inl ⟨rfl, rfl⟩
    | some f =>
      rw [capsPrintValuesSome]
      exact Or.inr ⟨f, rfl, rfl⟩

private theorem capsDerivesSymbols {form : ExecForm} (ts : List LocatedToken) :
    DerivesSymbols (tokenGrammar (fun tokens (t : ExecTree form) => t.production tokens))
      (ts.map Symbol.terminal) ts := by
  induction ts with
  | nil => exact DerivesSymbols.nil
  | cons t ts ih => exact DerivesSymbols.terminal ih

private theorem capsParseOfPrint (tree : ExecTree form)
    (prints : tree.production (tree.printPieces.map PrintedToken.value)) :
    ExecParse tree.print tree := by
  obtain ⟨pieces, lexical, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨True.intro, pieces, lexical, ?_⟩
  refine Derives.production ⟨semanticTokens pieces, rfl, ?_⟩
    (capsDerivesSymbols (semanticTokens pieces))
  change tree.production (canonicalTokens pieces)
  rw [align]
  exact prints

private theorem capsParse : ExecParseAussage .cpuCaps := by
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
      (capsDerivesSymbols (semanticTokens pieces))
    simpa only [canonicalTokens] using prod

private theorem capsInversion : ExecInversionAussage .cpuCaps := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  cases tree with
  | cpuCaps dest feature handler =>
    simp only [ExecTree.production] at prod
    cases feature with
    | none =>
      rw [capsPrintValuesNone] at align
      rcases prod with ⟨_, htok⟩ | ⟨f, hf, _⟩
      · exact align.trans htok.symm
      · cases hf
    | some f =>
      rw [capsPrintValuesSome] at align
      rcases prod with ⟨hnone, _⟩ | ⟨f', hf', htok⟩
      · cases hnone
      · have hff : f = f' := Option.some.inj hf'
        subst f'
        exact align.trans htok.symm

private theorem capsEindeutig : ExecEindeutigAussage .cpuCaps := by
  intro first second tokens hfirst hsecond
  cases first with
  | cpuCaps d1 f1 h1 =>
    cases second with
    | cpuCaps d2 f2 h2 =>
      simp only [ExecTree.production] at hfirst hsecond
      cases f1 with
      | none =>
        cases f2 with
        | none =>
          rcases hfirst with ⟨_, ht1⟩ | ⟨f, hf, _⟩
          · rcases hsecond with ⟨_, ht2⟩ | ⟨f', hf', _⟩
            · have ht := ht1.symm.trans ht2
              injection ht with eqLet t1
              injection t1 with eqDest t2
              injection t2 with eqAssign t3
              injection t3 with eqCpu t4
              injection t4 with eqDot t5
              injection t5 with eqCaps t6
              injection t6 with eqElse t7
              injection t7 with eqHandler _
              have hd : d1 = d2 := Subtype.ext (by injection eqDest)
              have hhe : h1 = h2 := Subtype.ext (by injection eqHandler)
              subst d2
              subst h2
              rfl
            · cases hf'
          · cases hf
        | some f2 =>
          rcases hfirst with ⟨_, ht1⟩ | ⟨f, hf, _⟩
          · rcases hsecond with ⟨hnone, _⟩ | ⟨f', hf', ht2⟩
            · cases hnone
            · have hff : f2 = f' := Option.some.inj hf'
              subst f'
              have ht := ht1.symm.trans ht2
              have hlen := congrArg List.length ht
              simp only [List.length_cons, List.length_nil] at hlen
              omega
          · cases hf
      | some f1 =>
        cases f2 with
        | none =>
          rcases hfirst with ⟨hnone, _⟩ | ⟨f', hf', ht1⟩
          · cases hnone
          · have hff : f1 = f' := Option.some.inj hf'
            subst f'
            rcases hsecond with ⟨_, ht2⟩ | ⟨f, hf, _⟩
            · have ht := ht1.symm.trans ht2
              have hlen := congrArg List.length ht
              simp only [List.length_cons, List.length_nil] at hlen
              omega
            · cases hf
        | some f2 =>
          rcases hfirst with ⟨hnone, _⟩ | ⟨f', hf', ht1⟩
          · cases hnone
          · have hff : f1 = f' := Option.some.inj hf'
            subst f'
            rcases hsecond with ⟨hnone', _⟩ | ⟨f'', hf'', ht2⟩
            · cases hnone'
            · have hff'' : f2 = f'' := Option.some.inj hf''
              subst f''
              have ht := ht1.symm.trans ht2
              injection ht with eqLet t1
              injection t1 with eqDest t2
              injection t2 with eqAssign t3
              injection t3 with eqCpu t4
              injection t4 with eqDot t5
              injection t5 with eqCaps t6
              injection t6 with eqDot2 t7
              injection t7 with eqHas t8
              injection t8 with eqOpen t9
              injection t9 with eqF t10
              injection t10 with eqClose t11
              injection t11 with eqElse t12
              injection t12 with eqHandler _
              have hd : d1 = d2 := Subtype.ext (by injection eqDest)
              have hfe : f1 = f2 := Subtype.ext (by injection eqF)
              have hhe : h1 = h2 := Subtype.ext (by injection eqHandler)
              subst d2
              subst f2
              subst h2
              rfl

private theorem capsDruck : ExecDruckAussage .cpuCaps := by
  intro tree
  constructor
  · exact capsPrints tree
  · exact capsParseOfPrint tree (capsPrints tree)

private theorem capsMeaning : CapsMeaningAussage := by
  intro dest feature handler s c frame heval
  change (if (s.lokal c).current.isSome ∧ ¬ (s.lokal c).halted then
    match capsResume dest handler (capsAntwortErlaubt (s.lokal c) dest feature)
        (capsWert (s.lokal c) dest feature) with
    | .bind d value =>
      some { (s.lokal c) with
        werte := Function.update (s.lokal c).werte d (some value)
        result := some (.capsRead dest feature) }
    | .branch h => some { (s.lokal c) with result := some (.capsElse h) }
    else none) = some frame at heval
  split at heval
  · rename_i hcond
    simp only [capsAntwortErlaubt, capsResume, if_true] at heval
    cases heval
    refine ⟨hcond.1, hcond.2, Or.inr ?_⟩
    refine ⟨capsWert (s.lokal c) dest feature, ?_, ?_, ?_, rfl⟩
    · simp only [Function.update_self]
    · cases feature with
      | none =>
        intro _
        rfl
      | some f =>
        intro hf
        cases hf
    · intro f hf
      rw [hf]
      simp only [capsWert]
      constructor
      · exact Nat.mod_two_eq_zero_or_one _
      · intro k
        have hz : k.plattform.ziel.features = [] := by
          cases k.plattform <;> rfl
        have ho : k.plattform.ziel.verfuegbarkeit f = .offen :=
          zielVerfuegbarkeit_leer _ _ hz
        rw [zielFeatureErlaubt_offen _ _ _ ho]
        exact Nat.mod_two_eq_zero_or_one _
  · cases heval

private def capsX : Identifier := keywordName 'x' [] (by decide) (by intro c h; cases h)
private def capsY : Identifier := keywordName 'y' [] (by decide) (by intro c h; cases h)
private def capsF : Identifier := keywordName 'f' [] (by decide) (by intro c h; cases h)
private def capsH : Identifier := keywordName 'h' [] (by decide) (by intro c h; cases h)
private def capsState : Identifier := keywordName 's' [] (by decide) (by intro c h; cases h)
private def capsScope : ExecScope :=
  ⟨[capsState], [], [], [(capsH, capsState)], [], [capsX, capsY], [capsF]⟩

private theorem capsErfuellbarBei (dest : Nat) (name : Identifier)
    (hslot : capsScope.slotWert name = some dest) :
    ExecErfuellbarNach .cpuCaps fun «prefix» op =>
      ∃ decl, «prefix» = [.declareState decl] ∧ op = .readCaps dest (some 0) 0 := by
  let k : Katalog := Plattform.x86_64.katalog
  let decl : ExecStateDecl := ⟨64, .kernel, .off, []⟩
  let scope : ExecScope := capsScope
  let tree : ExecTree .cpuCaps := .cpuCaps name (some capsF) capsH
  let op : ExecInstruction := .readCaps dest (some 0) 0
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
      (some (capsWert (s.lokal entryContext) dest (some 0)))
    result := some (.capsRead dest (some 0)) }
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
          (some (capsWert (s.lokal entryContext) dest (some 0)))
        result := some (.capsRead dest (some 0)) } else none) = some next
    rw [if_pos hcond]
  have hhead0 : E.system.kopf s0 entryContext = some (.declareState decl : ExecInstruction) := by
    change execHead [(.declareState decl : ExecInstruction), .readCaps dest (some 0) 0] s0 entryContext =
      some (.declareState decl : ExecInstruction)
    unfold execHead
    rw [if_pos rfl, hs0status, hs0pc]
    dsimp
    simp only [List.getElem?_cons_zero, Option.bind_some]
    rw [if_pos (by rw [heval0]; rfl)]
  have hhead : E.system.kopf s entryContext = some op := by
    change execHead [(.declareState decl : ExecInstruction), .readCaps dest (some 0) 0] s entryContext =
      some (.readCaps dest (some 0) 0 : ExecInstruction)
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
  have hparse : ExecParse text tree := (capsDruck tree).2
  have hElab : elaborateExec scope tree = some op := by
    change (do
      let destination ← capsScope.slotWert name
      let f ← (capsScope.slotFeature capsF).map some
      let handler ← capsScope.slotCode capsH
      pure (ExecInstruction.readCaps destination f handler)) =
      some (ExecInstruction.readCaps dest (some 0) 0)
    rw [hslot]
    have hf : capsScope.slotFeature capsF = some 0 := by
      change ([capsF.val] : List RawText).idxOf? capsF.val = some 0
      simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
    rw [hf]
    have hh : capsScope.slotCode capsH = some 0 := by
      change ([capsH.val] : List RawText).idxOf? capsH.val = some 0
      simp only [List.idxOf?_cons, beq_self_eq_true, if_true]
    rw [hh]
    rfl
  have hbezeichnet : BezeichnetExec k scope text (execUnit k op) .cpuCaps := by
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
  · change [capsState.val].Nodup
    simp only [List.nodup_cons, List.not_mem_nil, not_false_eq_true, and_true, List.nodup_nil]
  · change ([] : List RawText).Nodup
    exact List.nodup_nil
  · change ([] : List RawText).Nodup
    exact List.nodup_nil
  · change ([] : List RawText).Nodup
    exact List.nodup_nil

private theorem capsJoint : CapsJointAussage := by
  refine ⟨?_, ?_⟩
  · exact capsErfuellbarBei 0 capsX (by rfl)
  · exact capsErfuellbarBei 1 capsY (by rfl)

theorem caps_aussage : CapsAussage := by
  refine ⟨?kern, capsMeaning, capsJoint⟩
  unfold execObligationsKern
  exact ⟨capsParse, capsInversion, capsEindeutig, capsDruck,
    execElaboriert .cpuCaps, execRealisiert .cpuCaps, execAnnahme .cpuCaps,
    execIdeal .cpuCaps, execEinheit .cpuCaps, execImpl .cpuCaps,
    execFortschritt .cpuCaps, execErhaltung .cpuCaps, execSicher .cpuCaps,
    execRegelAntwortSicher .cpuCaps, execAussen .cpuCaps, execKosten .cpuCaps,
    execSchranken, execEtiketten, execFluss⟩

end Gabbro.Core.Ast.LowLevel
