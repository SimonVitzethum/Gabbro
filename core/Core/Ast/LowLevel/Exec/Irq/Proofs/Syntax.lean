module

public import Core.Ast.LowLevel.Exec.Irq.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter

private theorem irqIntVal (n : Nat) : (printInteger n).value = .natural n := by rfl
private theorem irqIdVal (i : Identifier) : (Identifier.print i).value = .word i.val := by rfl
private theorem irqSemiVal : printSemicolon.value = semicolon := by rfl
private theorem irqCommaVal : printComma.value = comma := by rfl
private theorem irqDotVal : printDot.value = dot := by rfl
private theorem irqOpenVal : printOpen.value = openParen := by rfl
private theorem irqCloseVal : printClose.value = closeParen := by rfl
private theorem irqAssignVal : printAssignment.value = assignment := by rfl
private theorem irqLetVal : letName.print.value = letKeyword := by rfl

private theorem irqTimerVal (k : TimerKind) :
    (timerKindWord k).value = keyword (match k with | .at => "at" | .after => "after") := by
  cases k <;> rfl

private theorem irqWatchVal (m : WatchMode) :
    (watchModeWord m).value = keyword (match m with
      | .onRead => "read" | .onWrite => "write" | .onReadWrite => "read_write") := by
  cases m <;> rfl

private theorem irqDebugVal (k : DebugEntryKind) :
    (debugEntryWord k).value = keyword (match k with
      | .watchpoint => "watchpoint" | .breakpoint => "breakpoint") := by
  cases k <;> rfl

private theorem irqStepVal (t : StepTarget) :
    (stepTargetWord t).value = keyword (match t with
      | .thread => "thread" | .guest => "guest" | .virtualCore => "virtual_core") := by
  cases t <;> rfl

private theorem irqEventVal (e : CounterEvent) :
    (counterEventWord e).value = keyword (match e with
      | .cycles => "cycles" | .instructions => "instructions"
      | .cacheMisses => "cache_misses" | .branchMisses => "branch_misses") := by
  cases e <;> rfl

private def irqTokens : IrqTree form → List Token :=
  fun tree => tree.printPieces.map PrintedToken.value

private theorem irqTokens_off :
    irqTokens (.interruptsOff : IrqTree .interruptsOff) =
      [keyword "interrupts", keyword "off", semicolon] := by rfl

private theorem irqTokens_priority (n : Nat) :
    irqTokens (.priorityAtLeast n : IrqTree .priorityAtLeast) =
      [keyword "priority", keyword "at", keyword "least", .natural n, semicolon] := by rfl

private theorem irqTokens_send (v c : Nat) :
    irqTokens (.sendInterrupt v c : IrqTree .sendInterrupt) =
      [keyword "send", keyword "interrupt", .natural v, keyword "to", keyword "core",
        .natural c, semicolon] := by rfl

private theorem irqTokens_route (l c p : Nat) :
    irqTokens (.routeLine l c p : IrqTree .routeLine) =
      [keyword "route", keyword "line", .natural l, keyword "to", keyword "core",
        .natural c, keyword "priority", .natural p, semicolon] := by rfl

private theorem irqTokens_timer (kind : TimerKind) (v : Nat) :
    irqTokens (.timerSet kind v : IrqTree .timerSet) =
      [keyword "timer", dot, (timerKindWord kind).value, openParen, .natural v, closeParen,
        semicolon] := by
  rfl

private theorem irqTokens_watch (a : Identifier) (n : Nat) (m : WatchMode) (h : Identifier) :
    irqTokens (.watch a n m h : IrqTree .watch) =
      [keyword "watch", openParen, .word a.val, comma, .natural n, comma,
        (watchModeWord m).value, closeParen, keyword "else", .word h.val, semicolon] := by
  rfl

private theorem irqTokens_debug (name : Identifier) (kind : DebugEntryKind) :
    irqTokens (.debugEntry name kind : IrqTree .debugEntry) =
      [keyword "entry", (debugEntryWord kind).value, .word name.val, semicolon] := by rfl

private theorem irqTokens_step (t : StepTarget) (name : Identifier) :
    irqTokens (.step t name : IrqTree .step) =
      [keyword "step", (stepTargetWord t).value, .word name.val, semicolon] := by rfl

private theorem irqTokens_counter (d : Identifier) (e : CounterEvent) (h : Identifier) :
    irqTokens (.counterStart d e h : IrqTree .counterStart) =
      [letKeyword, .word d.val, assignment, keyword "counter", dot, keyword "start",
        openParen, keyword "event", (counterEventWord e).value, closeParen, keyword "else",
        .word h.val, semicolon] := by
  rfl

private theorem irqTokens_perf (name : Identifier) :
    irqTokens (.perfOverflowEntry name : IrqTree .perfOverflowEntry) =
      [keyword "entry", keyword "perf_overflow", .word name.val, semicolon] := by rfl

private theorem irqTimerInj {a b : TimerKind} (h : (timerKindWord a).value = (timerKindWord b).value) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    simp only [irqTimerVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqTimerVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl

private theorem irqWatchInj {a b : WatchMode} (h : (watchModeWord a).value = (watchModeWord b).value) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    simp only [irqWatchVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqWatchVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqWatchVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl
  · exfalso
    simp only [irqWatchVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqWatchVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqWatchVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl

private theorem irqDebugInj {a b : DebugEntryKind} (h : (debugEntryWord a).value = (debugEntryWord b).value) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    simp only [irqDebugVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqDebugVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl

private theorem irqStepInj {a b : StepTarget} (h : (stepTargetWord a).value = (stepTargetWord b).value) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    simp only [irqStepVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqStepVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqStepVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl
  · exfalso
    simp only [irqStepVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqStepVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqStepVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl

private theorem irqEventInj {a b : CounterEvent} (h : (counterEventWord a).value = (counterEventWord b).value) :
    a = b := by
  cases a <;> cases b
  · rfl
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · exfalso
    simp only [irqEventVal] at h
    injection h with hl
    simp only [String.reduceToList, List.cons.injEq, Char.reduceEq] at hl
    tauto
  · rfl

private theorem irqTokensInj {form : IrqForm} {a b : IrqTree form} (h : irqTokens a = irqTokens b) :
    a = b := by
  cases a with
  | interruptsOff =>
      cases b
      rfl
  | priorityAtLeast f =>
      cases b with
      | priorityAtLeast f' =>
          rw [irqTokens_priority, irqTokens_priority] at h
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with _ h3
          injection h3 with hf _
          injection hf with hf
          subst f'
          rfl
  | sendInterrupt v c =>
      cases b with
      | sendInterrupt v' c' =>
          rw [irqTokens_send, irqTokens_send] at h
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with hv h3
          injection hv with hv
          injection h3 with _ h4
          injection h4 with _ h5
          injection h5 with hc _
          injection hc with hc
          subst v'
          subst c'
          rfl
  | routeLine l c p =>
      cases b with
      | routeLine l' c' p' =>
          rw [irqTokens_route, irqTokens_route] at h
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with hl h3
          injection hl with hl
          injection h3 with _ h4
          injection h4 with _ h5
          injection h5 with hc h6
          injection hc with hc
          injection h6 with _ h7
          injection h7 with hp _
          injection hp with hp
          subst l'
          subst c'
          subst p'
          rfl
  | timerSet kind v =>
      cases b with
      | timerSet kind' v' =>
          rw [irqTokens_timer, irqTokens_timer] at h
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with hk h3
          have hkind : kind = kind' := irqTimerInj hk
          subst kind'
          injection h3 with _ h4
          injection h4 with hv h5
          injection hv with hv
          subst v'
          rfl
  | watch address length mode failure =>
      cases b with
      | watch address' length' mode' failure' =>
          rw [irqTokens_watch, irqTokens_watch] at h
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with ha h3
          have haddress : address = address' := Subtype.ext (by injection ha)
          subst address'
          injection h3 with _ h4
          injection h4 with hn h5
          injection hn with hn
          subst length'
          injection h5 with _ h6
          injection h6 with hm h7
          have hmode : mode = mode' := irqWatchInj hm
          subst mode'
          injection h7 with _ h8
          injection h8 with _ h9
          injection h9 with hf h10
          have hfailure : failure = failure' := Subtype.ext (by injection hf)
          subst failure'
          rfl
  | debugEntry name kind =>
      cases b with
      | debugEntry name' kind' =>
          rw [irqTokens_debug, irqTokens_debug] at h
          injection h with _ h1
          injection h1 with hk h2
          have hkind : kind = kind' := irqDebugInj hk
          subst kind'
          injection h2 with hn _
          have hname : name = name' := Subtype.ext (by injection hn)
          subst name'
          rfl
  | step target name =>
      cases b with
      | step target' name' =>
          rw [irqTokens_step, irqTokens_step] at h
          injection h with _ h1
          injection h1 with ht h2
          have htarget : target = target' := irqStepInj ht
          subst target'
          injection h2 with hn _
          have hname : name = name' := Subtype.ext (by injection hn)
          subst name'
          rfl
  | counterStart destination event failure =>
      cases b with
      | counterStart destination' event' failure' =>
          rw [irqTokens_counter, irqTokens_counter] at h
          injection h with _ h1
          injection h1 with hd h2
          have hdest : destination = destination' := Subtype.ext (by injection hd)
          subst destination'
          injection h2 with _ h3
          injection h3 with _ h4
          injection h4 with _ h5
          injection h5 with _ h6
          injection h6 with _ h7
          injection h7 with _ h8
          injection h8 with he h9
          have hevent : event = event' := irqEventInj he
          subst event'
          injection h9 with _ h10
          injection h10 with _ h11
          injection h11 with hf _
          have hfailure : failure = failure' := Subtype.ext (by injection hf)
          subst failure'
          rfl
  | perfOverflowEntry name =>
      cases b with
      | perfOverflowEntry name' =>
          rw [irqTokens_perf, irqTokens_perf] at h
          injection h with _ h1
          injection h1 with _ h2
          injection h2 with hn _
          have hname : name = name' := Subtype.ext (by injection hn)
          subst name'
          rfl

private def irqSyntax (form : IrqForm) : Text.Syntax (IrqTree form) where
  reads := fun tokens tree => tree.production tokens
  unique := by
    intro tokens a b ha hb
    exact irqTokensInj (ha.symm.trans hb)
  printPieces := IrqTree.printPieces
  reads_print := by intro tree; rfl

theorem irqEindeutig (form : IrqForm) : IrqEindeutigAussage form := by
  intro first second tokens hfirst hsecond
  exact irqTokensInj (hfirst.symm.trans hsecond)

theorem irqParse (form : IrqForm) : IrqParseAussage form := by
  intro text tree
  change Text.Parse (irqSyntax form).grammar text tree ↔
    ∃ pieces, Lexed text pieces ∧ tree.production (canonicalTokens pieces)
  exact (irqSyntax form).parse_iff

theorem irqInversion (form : IrqForm) : IrqInversionAussage form := by
  intro tree tokens prod
  obtain ⟨pieces, lex, align⟩ := PrintedToken.renderLexed 0 tree.printPieces
  refine ⟨pieces, lex, ?_⟩
  exact align.trans prod.symm

theorem irqDruck (form : IrqForm) : IrqDruckAussage form := by
  intro tree
  constructor
  · rfl
  · change Text.Parse (irqSyntax form).grammar ((irqSyntax form).print tree) tree
    exact (irqSyntax form).parse_print tree

end Gabbro.Core.Ast.LowLevel
