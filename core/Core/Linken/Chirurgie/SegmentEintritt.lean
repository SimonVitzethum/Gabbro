module

public import Core.Linken.Chirurgie.Segment
public import Core.Linken.Replay

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Agreement at the acting context survives a frame-only step of another context: such a step
    touches only the other context's frame and leaves every status unchanged. -/
theorem stimmtAmKontext_nach_anderer (c c' : Kontext) (b : Befehl) (s : Zustand)
    (hne : c' ≠ c) : StimmtAmKontext c (b.nach c' s) s := by
  have hcc' : c ≠ c' := fun h => hne h.symm
  refine ⟨rfl, ?_⟩
  exact Befehl.nach_lokal_anderer b (c := c') (d := c) hcc' s

/-- Agreement at the acting context survives an environment answer: answering appends to the
    global answer log and the history, and changes neither a frame nor a status. -/
theorem stimmtAmKontext_nach_antwort (c : Kontext) (s : Zustand) (a : AntwortEreignis) :
    StimmtAmKontext c (s.antwort a) s := by
  refine ⟨rfl, ?_⟩
  rfl

/-- Agreement at the acting context survives an interrupt delivery whose handler context is a
    different one: delivery changes only the handler's status and never a frame. -/
theorem stimmtAmKontext_nach_interrupt_anderer
    {e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit}
    {hw : HwLauf} {t : Nat} {id : Nat × Nat}
    {s : Zustand} {spur : SchrittSpur Zelle Int} {s' : Zustand}
    (c c' : Kontext) (hne : c' ≠ c)
    (step : UnterbrechungsSchritt (e := e) hw t id s spur s') :
    StimmtAmKontext c s' s := by
  obtain ⟨k, handler, hdel, hstatus, hlok⟩ := UnterbrechungsSchritt.rahmen step
  refine ⟨hstatus c hne, ?_⟩
  rw [hlok]

/-- A guard use of a linked whole at a fixed context belongs to some module at the state relocated
    by that module's cumulative concatenation offset. This is the selection half of the segment
    data: it fixes the acting module, its offset and the acting context at the guard cut. -/
theorem segment_guard_modul (plan : Bauplan) (s : Zustand) (c : Kontext)
    (op : PartielleOperation) (args : Operanden op)
    (need : zustandsBedarfBei (verknuepfteFragmente plan) c s op args) :
    ∃ m ∈ plan.module, ∃ off, zustandsBedarfBei m.fragment c (zustandImModul off c s) op args :=
  zustandsBedarfBei_hat_modul_mitOff plan s c op args need

end Gabbro.Core.Linken
