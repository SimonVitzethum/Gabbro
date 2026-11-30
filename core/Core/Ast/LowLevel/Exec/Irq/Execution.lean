module

public import Core.Ast.LowLevel.Exec.Irq.Meaning
public import Core.Ast.LowLevel.Execution
public import Core.Annahme.AussenLauf

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

abbrev IrqUnit := Maschine.Einheit PUnit Nat UInt8 PUnit IrqFrame PUnit PUnit PUnit IrqInstruction

def IrqFrame.advance (next : IrqFrame) (c : Kontext) (s : IrqState) : IrqState :=
  { s with lokal := Function.update s.lokal c { next with pc := (s.lokal c).pc + 1 } }

def IrqInstruction.step (op : IrqInstruction) (c : Kontext) (s : IrqState)
    (_ : PUnit.{1}) (plans : List Plan) (next : IrqState) : Prop :=
  ∃ frame, op.evaluate s c = some frame ∧ plans = [plan] ∧ next = frame.advance c s

def IrqInstruction.rule (op : IrqInstruction) : Regel IrqState Plan PUnit :=
  ⟨op.step, op.step⟩

def irqHead (code : List IrqInstruction) (s : IrqState) (c : Kontext) :
    Option IrqInstruction :=
  if c = entryContext then
    match s.status c with
    | .laeuft => do
      let op ← code[(s.lokal c).pc]?
      if (op.evaluate s c).isSome then some op else none
    | .ruht | .beendet _ => none
  else none

/-- The arrival contract hands RAM regions; the acting core starts in the
    running state with an empty interrupt frame. Interrupt state is abstract:
    vector numbers, lines and priorities are machine numbers, never addresses. -/
def irqBoot (regions : List Strecke) (core : Option Nat) :
    Startdaten UInt8 PUnit IrqFrame PUnit :=
  ⟨fun c => if c = entryContext then {} else {},
    fun c => if c = entryContext then .laeuft else .ruht,
    fun n => ⟨if some n = core then some entryContext else none, .nutzer, (),
      fun _ => false, 0, false, []⟩, ⟨fun i => decide (i < regions.length), fun _ => 0⟩⟩

def irqSetup : Einrichtung PUnit Nat UInt8 PUnit IrqFrame PUnit PUnit :=
  ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => False, fun _ _ => True,
    ⟨0, 0⟩, ⟨entryContext, 0, fun _ => irqBoot [] (some 0), fun _ _ => 0, id⟩,
    fun _ => 0, fun _ _ _ => none⟩

def irqProgram (k : Katalog) (code : List IrqInstruction) : IrqUnit :=
  { katalog := k
    bild := image
    einrichtung := irqSetup
    system := ⟨IrqInstruction.rule, irqHead code,
      fun s c => irqHead code s c = none, fun _ _ _ => False, false⟩
    startdaten := fun start => irqBoot start.regions (start.assignment 0)
    startmedium := medium
    laden := fun start load =>
      if load.starts 0 = some 0 ∧ load.bytes 0 = some 0 then
        let d := irqBoot start.regions (start.assignment 0)
        some (Zustand.start d.lokal d.status d.kerne d.rechte irqSetup.initial (.leer (medium start)))
      else none
    lokalerBezug := Eq
    stotterLaenge := fun _ => 0
    quelltabellen := ⟨.leer, fun _ _ _ => False⟩ }

def irqUnit (k : Katalog) (op : IrqInstruction) : IrqUnit := irqProgram k [op]

def irqSafetyUnit (k : Katalog) (op : IrqInstruction) :
    Sicherheit.Einheit PUnit Nat UInt8 PUnit IrqFrame PUnit PUnit PUnit IrqInstruction :=
  ⟨irqUnit k op, []⟩

end Gabbro.Core.Ast.LowLevel
