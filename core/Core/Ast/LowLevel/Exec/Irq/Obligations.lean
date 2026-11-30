module

public import Core.Ast.LowLevel.Exec.Irq.Execution
public import Core.Annahme.Annahme
public import Core.Verfeinerung.Maschine
public import Core.Waechter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

def IrqParseAussage (form : IrqForm) : Prop :=
  ∀ text (tree : IrqTree form), IrqParse text tree ↔
    ∃ pieces, Lexed text pieces ∧ tree.production (canonicalTokens pieces)

def IrqInversionAussage (form : IrqForm) : Prop :=
  ∀ (tree : IrqTree form) tokens, tree.production tokens →
    ∃ pieces, Lexed tree.print pieces ∧ canonicalTokens pieces = tokens

def IrqEindeutigAussage (form : IrqForm) : Prop :=
  ∀ (first second : IrqTree form) tokens, first.production tokens → second.production tokens →
    first = second

def IrqDruckAussage (form : IrqForm) : Prop :=
  ∀ tree : IrqTree form,
    tree.production (tree.printPieces.map PrintedToken.value) ∧ IrqParse tree.print tree

def ElaboriertIrq (k : Katalog) (scope : IrqScope) (tree : IrqTree form) (E : IrqUnit) : Prop :=
  ∃ op, elaborateIrq scope tree = some op ∧ E = irqUnit k op

def BezeichnetIrq (k : Katalog) (scope : IrqScope) (text : RawText) (E : IrqUnit) (form : IrqForm) : Prop :=
  ∃ tree : IrqTree form, IrqParse text tree ∧ ElaboriertIrq k scope tree E

def IrqElaboriertAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    ElaboriertIrq k scope tree (irqUnit k op)

def IrqRealisiertAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    ∀ s c, (irqUnit k op).system.kopf s c = some op ↔
      s.status c = .laeuft ∧ c = entryContext ∧ (s.lokal c).pc = 0 ∧
        (op.evaluate s c).isSome = true

def IrqAnnahmeAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    Annahme.RegelLokal (irqUnit k op) op

def IrqIdealAussage (form : IrqForm) : Prop :=
  ∀ scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    Ideal.RegelBestimmt op.rule

def IrqEinheitAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    (irqUnit k op).stotterLaenge op = 0 ∧ (irqUnit k op).lokalerBezug = Eq

def IrqImplAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    let rule := (irqUnit k op).system.regel op
    ∀ c s w plans next, rule.impl c s w plans next ↔ rule.ideal c s w plans next

def IrqFortschrittAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    Ideal.RegelFortschritt (irqUnit k op).system op

def IrqErhaltungAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    I.RegelAbgleich (irqUnit k op) op ∧
      I.RegelKomponierbar (irqUnit k op).einrichtung (irqUnit k op).system op

def IrqRegelSicherAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    Sicherheit.RegelSicher (irqSafetyUnit k op) op

def IrqRegelAntwortSicherAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    Sicherheit.RegelAntwortSicher (irqSafetyUnit k op) op ∧
    ∀ t c s w middle next p trace, op.step c s w [p] middle →
      FuehrtSchrittAus (irqUnit k op).einrichtung t c s middle p trace next →
      (∀ ev : AntwortEreignis, Ereignis.antwort ev ∉ trace.aussen) ∧ next.verbraucht = s.verbraucht

def IrqAussenLokalAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    Annahme.AussenLokal (irqUnit k op)

def IrqKostenAussage (form : IrqForm) : Prop :=
  ∀ k scope (tree : IrqTree form) op, elaborateIrq scope tree = some op →
    ∀ t c s w middle next p trace, op.step c s w [p] middle →
      FuehrtSchrittAus (irqUnit k op).einrichtung t c s middle p trace next →
      trace = ⟨[], []⟩ ∧ (irqUnit k op).stotterLaenge op = 0

def IrqSchrankenAussage : Prop := ∀ k op, (irqUnit k op).schranken = .leer
def IrqEtikettenAussage : Prop := ∀ k op, (irqUnit k op).etiketten = .leer
def IrqFlussAussage : Prop := ∀ k op, (irqUnit k op).fluss = .leer

/-- A reachable occurrence of an interrupt form. Every form starts at pc 0
    with an empty frame; `precedes` can require a prefix for instances that
    need earlier state. -/
def IrqErfuellbarNach (form : IrqForm) (precedes : List IrqInstruction → IrqInstruction → Prop) : Prop :=
  ∃ (k : Katalog) (scope : IrqScope) (tree : IrqTree form) (op : IrqInstruction)
    (env : Katalog.Umgebung) (start : AussenStart) (text : RawText) («prefix» : List IrqInstruction)
    (s : IrqState) (next : IrqFrame),
    let E := irqProgram k («prefix» ++ [op])
    precedes «prefix» op ∧ Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    (scope.orte.map Subtype.val).Nodup ∧ (scope.werte.map Subtype.val).Nodup ∧
    (scope.eintraege.map Subtype.val).Nodup ∧
    BezeichnetIrq k scope text (irqUnit k op) form ∧ IrqParse text tree ∧
    elaborateIrq scope tree = some op ∧ E.system.IErreichbar (I.startzustand E start).2 s ∧
    E.system.kopf s entryContext = some op ∧ op.evaluate s entryContext = some next ∧
    E.system.ISchritt entryContext s () [plan] (next.advance entryContext s) ∧
    E.system.ImplSchritt entryContext s () [plan] (next.advance entryContext s)

def IrqErfuellbarAussage (form : IrqForm) : Prop := IrqErfuellbarNach form (fun _ _ => True)

def irqObligationsKern (form : IrqForm) : Prop :=
  IrqParseAussage form ∧ IrqInversionAussage form ∧ IrqEindeutigAussage form ∧
  IrqDruckAussage form ∧ IrqElaboriertAussage form ∧ IrqRealisiertAussage form ∧
  IrqAnnahmeAussage form ∧ IrqIdealAussage form ∧ IrqEinheitAussage form ∧
  IrqImplAussage form ∧ IrqFortschrittAussage form ∧ IrqErhaltungAussage form ∧
  IrqRegelSicherAussage form ∧ IrqRegelAntwortSicherAussage form ∧
  IrqAussenLokalAussage form ∧ IrqKostenAussage form ∧
  IrqSchrankenAussage ∧ IrqEtikettenAussage ∧ IrqFlussAussage

theorem irqElaboriert (form : IrqForm) : IrqElaboriertAussage form :=
  fun _ _ _ op elaborated => ⟨op, elaborated, rfl⟩

theorem irqEinheit (form : IrqForm) : IrqEinheitAussage form := fun _ _ _ _ _ => ⟨rfl, rfl⟩

theorem irqImpl (form : IrqForm) : IrqImplAussage form :=
  fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl

theorem irqSchranken : IrqSchrankenAussage := fun _ _ => rfl
theorem irqEtiketten : IrqEtikettenAussage := fun _ _ => rfl
theorem irqFluss : IrqFlussAussage := fun _ _ => rfl

end Gabbro.Core.Ast.LowLevel
