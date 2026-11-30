module

public import Core.Ast.LowLevel.Exec.Irq.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- Return a core kernel state past every saved context, structurally on the
    saved stack. The accumulator form needs no separate termination proof. -/
def irqKernBasisAux (z : KernZustand PUnit) : List (Option Kontext × Bool) → KernZustand PUnit
  | [] => z
  | _ :: rest => irqKernBasisAux z.zurueck rest

def irqKernBasis (z : KernZustand PUnit) : KernZustand PUnit :=
  irqKernBasisAux z z.stapel

theorem irqKernBasisAux_cons (z : KernZustand PUnit) (entry : Option Kontext × Bool)
    (stack : List (Option Kontext × Bool)) :
    irqKernBasisAux z (entry :: stack) = irqKernBasisAux z.zurueck stack := rfl

/-- One acceptance followed by one return is the identity, whatever the NMI
    bit installed by the handler. -/
theorem irqKernUnterbrechenZurueck (z : KernZustand PUnit) (h : Kontext) (nmi : Bool) :
    (z.unterbrechen h nmi).zurueck = z := by
  cases z
  simp only [KernZustand.unterbrechen, KernZustand.zurueck]

/-- An acceptance adds one saved frame that the normalization immediately
    removes, so it leaves the normalized core unchanged. -/
theorem irqKernBasis_unterbrechen (z : KernZustand PUnit) (h : Kontext) (nmi : Bool) :
    irqKernBasis (z.unterbrechen h nmi) = irqKernBasis z := by
  unfold irqKernBasis
  change irqKernBasisAux (z.unterbrechen h nmi) ((z.laeuft, z.nmiAktiv) :: z.stapel) =
    irqKernBasisAux z z.stapel
  rw [irqKernBasisAux_cons]
  rw [irqKernUnterbrechenZurueck]

theorem irqKernBasis_eq_self {z : KernZustand PUnit} (h : z.stapel = []) :
    irqKernBasis z = z := by
  unfold irqKernBasis irqKernBasisAux
  rw [h]

/-- The IRET-normalized projection of a state: each core is returned past all
    of its saved handler frames. An entry and its matching return therefore
    project to the same state, while the program frame and status are untouched. -/
def irqProj (s : IrqState) : IrqState :=
  { s with kerne := fun k => irqKernBasis (s.kerne k) }

theorem irqProj_lokal (s : IrqState) : (irqProj s).lokal = s.lokal := rfl

theorem irqProj_status (s : IrqState) : (irqProj s).status = s.status := rfl

theorem irqProj_advance (frame : IrqFrame) (c : Kontext) (s : IrqState) :
    irqProj (frame.advance c s) = frame.advance c (irqProj s) := by
  rfl

theorem irqProj_enter (s : IrqState) (k : Nat) (offer : IrqOffer) :
    irqProj (irqEnter s k offer) = irqProj s := by
  unfold irqProj irqEnter
  congr 1
  funext k'
  by_cases h : k' = k
  · subst k'
    simp only [Function.update_self, irqKernBasis_unterbrechen]
  · simp only [Function.update, h, dite_false]

theorem irqProj_eq_self {s : IrqState} (h : ∀ k, (s.kerne k).stapel = []) :
    irqProj s = s := by
  unfold irqProj
  congr 1
  funext k
  exact irqKernBasis_eq_self (h k)

theorem irqHead_proj (code : List IrqInstruction) (s : IrqState) (c : Kontext) :
    irqHead code (irqProj s) c = irqHead code s c := by
  unfold irqHead
  rfl

/-- **Implementation runs refine ideal runs under IRET normalization.** Delete
    every acceptance/return pair from an implementation run: the projection of
    its final state is reachable by ideal steps alone. An ideal step commutes
    with the projection; an interruption point leaves the projection unchanged. -/
def IrqLaufVerfeinerungAussage : Prop :=
  ∀ (k : Katalog) (code : List IrqInstruction) (s0 s : IrqState),
    (∀ kern, (s0.kerne kern).stapel = []) →
    (irqProgram k code).system.ImplErreichbar s0 s →
    (irqProgram k code).system.IErreichbar s0 (irqProj s)

theorem irqLaufVerfeinerung : IrqLaufVerfeinerungAussage := by
  intro k code s0 s hstapel run
  induction run with
  | start =>
      rw [irqProj_eq_self hstapel]
      exact System.IErreichbar.start
  | @schritt s u c w es reach step ih =>
      rcases step with ⟨i, hikopf, himpl⟩
      change irqHead code s c = some i at hikopf
      change IrqInstruction.impl i c s w es u at himpl
      rcases himpl with hstep | ⟨offer, hdel, hnil, hu⟩
      · have hikopfProj : irqHead code (irqProj s) c = some i := by
          rw [irqHead_proj]
          exact hikopf
        have hstepProj : IrqInstruction.step i c (irqProj s) w es (irqProj u) := by
          rcases hstep with ⟨frame, heval, hes, huEq⟩
          refine ⟨frame, ?_, hes, ?_⟩
          · rw [IrqInstruction.evaluate_congr i c rfl]
            exact heval
          · rw [huEq, irqProj_advance]
        exact System.IErreichbar.schritt c w es ih ⟨i, hikopfProj, hstepProj⟩
      · have hproj : irqProj u = irqProj s := by
          rw [hu, irqProj_enter]
        rw [hproj]
        exact ih

end Gabbro.Core.Ast.LowLevel
