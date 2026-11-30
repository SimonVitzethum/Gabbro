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

/-- An incoming interrupt offer at the machine-G delivery boundary: a vector and its
    priority. It names an arrival slot on the core, never a controller register. -/
structure IrqOffer where
  vector : Nat
  priority : Nat
  deriving DecidableEq

/-- The core on which an interrupt form acts. The single-core entry thread runs on
    core 0; a handler or NMI context is bound to its own core. -/
def irqCore (c : Kontext) : Nat :=
  match c with
  | .faden _ => 0
  | .handler k _ _ => k
  | .nmi k _ => k

/-- Machine-G delivery decision (mask, priority and vector): the vector is unmasked
    and no NMI runs, and its priority reaches the core's floor. This is the frame-free
    core-side counterpart of `NimmtUnterbrechung.handler_bei`. -/
def irqDelivery (s : IrqState) (k : Nat) (offer : IrqOffer) : Prop :=
  (s.kerne k).NimmtAn offer.vector ∧ (s.kerne k).untergrenze ≤ offer.priority

/-- Machine-G acceptance: the running context with its NMI state is saved on the
    core's stack and the named vector handler is installed. The acting program frame
    is untouched -- this is a context-switch step of machine G, not an op step. -/
def irqEnter (s : IrqState) (k : Nat) (offer : IrqOffer) : IrqState :=
  { s with kerne := Function.update s.kerne k ((s.kerne k).unterbrechen (.handler k offer.vector 0) false) }

/-- Machine-G return: the saved context and NMI state are restored from the core's
    stack, bit for bit. -/
def irqLeave (s : IrqState) (k : Nat) : IrqState :=
  { s with kerne := Function.update s.kerne k (s.kerne k).zurueck }

/-- On one core, entering a handler and returning restores the saved context, the
    NMI state, the stack and the mask exactly. -/
theorem irqKernEnterLeave (z : KernZustand PUnit) (k : Nat) (offer : IrqOffer) :
    (z.unterbrechen (.handler k offer.vector 0) false).zurueck = z := by
  simp only [KernZustand.unterbrechen, KernZustand.zurueck, Bool.false_or]

/-- Acceptance and return are inverse on the whole state: the saved frame, the mask,
    the floor and the core stack are restored exactly. -/
theorem irqEnterLeave (s : IrqState) (k : Nat) (offer : IrqOffer) :
    irqLeave (irqEnter s k offer) k = s := by
  cases s with
  | mk lokal status kerne sperren rechte graph fragen antworten verlauf verbraucht
        zustellungen leihen initial persistenz epoche verworfen buchung naechsterFaden
        erzeuger software leitung iommu =>
    simp only [irqLeave, irqEnter]
    have hk : Function.update
          (Function.update kerne k ((kerne k).unterbrechen (.handler k offer.vector 0) false)) k
          (((Function.update kerne k ((kerne k).unterbrechen (.handler k offer.vector 0) false)) k).zurueck) =
        kerne := by
      rw [Function.update_self, irqKernEnterLeave]
      funext k'
      by_cases h : k' = k
      · subst k'
        simp only [Function.update_self]
      · simp only [Function.update, h, dite_false]
    rw [hk]

/-- The implementation rule of one form. An implementation step is either the ordinary
    atomic op step (the ideal step), or a machine-G interruption point between atomic
    steps: an accepted offer enters its handler with the frame saved on the core stack.
    An interruption point records no memory event, so it never splits an atomic block. -/
def IrqInstruction.impl (op : IrqInstruction) (c : Kontext) (s : IrqState)
    (_ : PUnit.{1}) (plans : List Plan) (next : IrqState) : Prop :=
  op.step c s () plans next ∨
  ∃ offer : IrqOffer, irqDelivery s (irqCore c) offer ∧ plans = [] ∧
    next = irqEnter s (irqCore c) offer

def IrqInstruction.rule (op : IrqInstruction) : Regel IrqState Plan PUnit :=
  ⟨op.impl, op.step⟩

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
