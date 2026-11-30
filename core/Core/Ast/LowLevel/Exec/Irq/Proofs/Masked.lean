module

public import Core.Ast.LowLevel.Exec.Irq.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- **Per-vector atomicity.** A vector masked by the core's delivery mask is never
    accepted (`KernZustand.NimmtAn`), hence no interruption point for it can be
    inserted into an atomic or critical section. This complements the NMI-only
    statement: it is the vector mask, not only the NMI state, that gates delivery. -/
def IrqMaskiertAtomarAussage : Prop :=
  ∀ (s : IrqState) (k : Nat) (vector : Nat),
    (s.kerne k).maske vector = true →
    ∀ offer : IrqOffer, offer.vector = vector → ¬ irqDelivery s k offer

/-- The mask is the delivery gate: `NimmtAn` already conjoins an unmasked vector
    with an inactive NMI. A masked vector refutes the first conjunct before the
    floor is even consulted. -/
theorem irqMaskiertAtomar : IrqMaskiertAtomarAussage := by
  intro s k vector hmask offer hvector delivery
  rcases delivery with ⟨accepts, _⟩
  rw [hvector] at accepts
  exact (KernZustand.maskiert_nicht (s.kerne k) hmask) accepts

end Gabbro.Core.Ast.LowLevel
