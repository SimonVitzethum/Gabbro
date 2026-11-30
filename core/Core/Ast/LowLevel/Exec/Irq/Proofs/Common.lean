module

public import Core.Ast.LowLevel.Exec.Irq.Proofs.Syntax
public import Core.Ast.LowLevel.Exec.Irq.Proofs.IrqKern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private theorem irqImageGueltig : image.gueltig (Plattform.x86_64).ziel := by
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

theorem irqProgramAkzeptiert (k : Katalog) (hwk : KatalogWohlgeformt k)
    (code : List IrqInstruction) : Annahme.Akzeptiert (irqProgram k code) := by
  let E := irqProgram k code
  refine ⟨⟨hwk, ?_, ⟨zulassung_m2 _, ?_⟩,
    irqProgramFlussLokal _ code, ?_, ?_, ?_, List.nodup_nil⟩, ?_, ?_⟩
  · intro i
    exact irqRegelLokal k i
  · apply aussen_gueltig_aus_kontext
    intro run t s c w spur s' step
    cases step with
    | kontext _ _ regel execute =>
      obtain ⟨i, hi, frame, heval, planEq, hu⟩ := regel
      cases (List.cons.inj planEq).1
      obtain ⟨traceEq, nextEq⟩ := irqGenauInternal execute
      subst spur
      rw [nextEq, hu]
      simp only [IrqFrame.advance]
      refine ⟨?_, ?_⟩
      · refine ⟨fun _ mem => (List.not_mem_nil mem).elim, [], ?_,
          fun _ mem => (List.not_mem_nil mem).elim⟩
        rw [List.append_nil]
      · intro h q hq hcut hans
        exact h q hq hcut hans
  · exact schrankenLokal_leer rfl rfl rfl
  · exact Gabbro.Core.Annahme.abschnittWartefrei_ohne_blockade _ fun _ _ _ hb => hb
  · exact irqDomaenenLokal _ _
  · intro ρ lauf
    change (∀ p ∈ ([] : List (IrqState → Prop)), p (I.startzustand E ρ.start).2) ∧
      (∀ t : I.Schnitt E ρ, ∀ p ∈ ([] : List (IrqState → Prop)), p (ρ.zeit.zustand t.val)) ∧
      (∀ t : I.Schnitt E ρ, (∀ c, E.system.fertig (ρ.zeit.zustand t.val) c) →
        ∀ p ∈ ([] : List (IrqState → Prop)), p (ρ.zeit.zustand t.val))
    exact ⟨fun _ h => (List.not_mem_nil h).elim,
      fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro ρ lauf t op args need
      exact False.elim need
    · intro ρ lauf t waiting
      obtain ⟨C, nonEmpty, blocked⟩ := waiting
      obtain ⟨c, hc⟩ := nonEmpty
      obtain ⟨b, hb, _⟩ := blocked c hc
      simpa only [irqProgram] using hb
    · intro ρ lauf t l h holder bound
      have hnone : E.schranken.halten l = none := by
        rfl
      rw [hnone] at bound
      exact (bound rfl).elim

/-- A canonical outside start and the resulting arrival state used to witness
    evaluation of one operation. -/
def irqRefStart : AussenStart :=
  ⟨0, fun _ => some 0, [], fun _ => none,
    (Katalog.Umgebung.referenz Plattform.x86_64.katalog 1
      (fun _ _ => AussenSicht.leer)).politik.sicht 0 []⟩

def irqRefState (op : IrqInstruction) : IrqState :=
  (I.startzustand (irqProgram Plattform.x86_64.katalog [op]) irqRefStart).2

theorem irqRefFrame (op : IrqInstruction) : (irqRefState op).lokal entryContext = {} := by
  rfl

/-- The shared non-degeneracy scaffold. Every interrupt form evaluates at the
    arrival frame, which does not depend on the start datum. A scope with fresh
    slots and the canonical text make the occurrence reachable, accepted and
    elaborated. No compiler run is involved. -/
theorem irqErfuellbarVon
    (form : IrqForm) (scope : IrqScope) (tree : IrqTree form) (op : IrqInstruction)
    (next : IrqFrame)
    (hparse : IrqParse tree.print tree) (helab : elaborateIrq scope tree = some op)
    (heval : op.evaluate (irqRefState op) entryContext = some next)
    (horte : (scope.orte.map Subtype.val).Nodup)
    (hwerte : (scope.werte.map Subtype.val).Nodup)
    (heintraege : (scope.eintraege.map Subtype.val).Nodup) :
    IrqErfuellbarAussage form := by
  let k : Katalog := Plattform.x86_64.katalog
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer
  let env : Katalog.Umgebung := Katalog.Umgebung.referenz k 1 sicht
  have hardware : Hardware k env := by
    apply Katalog.Umgebung.referenz_hardware k 1 sicht
    · simpa only [k] using (Plattform.katalog_wohlgeformt .x86_64)
    · omega
  obtain ⟨start, hstart⟩ :=
    Katalog.zulStart_erfuellbar (k := k) (h := env) (bild := image) hardware irqImageGueltig
  let E : IrqUnit := irqProgram k [op]
  let s : IrqState := (I.startzustand E start).2
  have hsstatus : s.status entryContext = .laeuft := by
    simp only [s, I.startzustand, E, irqProgram, irqBoot, Zustand.start, entryContext, ↓reduceIte]
  have hspc : (s.lokal entryContext).pc = 0 := by rfl
  have hlocals : s.lokal = (irqRefState op).lokal := by
    simp only [s, I.startzustand, E, irqProgram, irqBoot, Zustand.start, irqRefState, irqRefStart]
  have hEval : op.evaluate s entryContext = some next := by
    rw [IrqInstruction.evaluate_congr op entryContext hlocals]
    exact heval
  have hhead : E.system.kopf s entryContext = some op := by
    change irqHead [op] s entryContext = some op
    unfold irqHead
    rw [if_pos rfl, hsstatus, hspc]
    dsimp
    simp only [List.getElem?_cons_zero, Option.bind_some]
    rw [if_pos (by rw [hEval]; rfl)]
  have hstep : E.system.ISchritt entryContext s () [plan] (next.advance entryContext s) := by
    refine ⟨op, hhead, ?_⟩
    exact ⟨next, hEval, rfl, rfl⟩
  have himpl : E.system.ImplSchritt entryContext s () [plan] (next.advance entryContext s) := by
    refine ⟨op, hhead, ?_⟩
    exact Or.inl ⟨next, hEval, rfl, rfl⟩
  have hbezeichnet : BezeichnetIrq k scope tree.print (irqUnit k op) form := by
    refine ⟨tree, hparse, ?_⟩
    exact ⟨op, helab, rfl⟩
  have haccepted : Annahme.Akzeptiert E := by
    change Annahme.Akzeptiert (irqProgram k [op])
    exact irqProgramAkzeptiert k (by simpa only [k] using (Plattform.katalog_wohlgeformt .x86_64)) [op]
  refine ⟨k, scope, tree, op, env, start, tree.print, [], s, next, ?_⟩
  refine ⟨trivial, hardware, ?_, haccepted, horte, hwerte, heintraege,
    hbezeichnet, hparse, helab, ?_, hhead, hEval, hstep, himpl⟩
  · change Katalog.ZulStart k env image start
    exact hstart
  · change E.system.IErreichbar s s
    exact System.IErreichbar.start

end Gabbro.Core.Ast.LowLevel
