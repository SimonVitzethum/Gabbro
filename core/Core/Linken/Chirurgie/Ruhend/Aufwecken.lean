module

public import Core.Linken.Chirurgie.Ruhend.Invariante
public import Core.Linken.Chirurgie.Eintritt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The delivery rule with its woken context named. The ordinary step quantifies that context;
    naming it lets a wake statement speak about the context whose entry frame is in question. -/
def WakeSchritt (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) (j : Nat) (id : Nat × Nat) (c : Kontext)
    (spur : SchrittSpur Zelle Int) : Prop :=
  ∃ k irq nmi,
    (ρ.hw.angebot j).interrupt k = true ∧
    UnterbrechungAusstehend (ρ.zeit.zustand j) ρ.hw j k id irq ∧
    NimmtUnterbrechung ((ρ.zeit.zustand j).kerne k) k (Nat.pair id.1 id.2) irq c nmi ∧
    (ρ.zeit.zustand j).status c = .ruht ∧
    spur.aussen = [.interrupt k irq .handler] ∧
    Speicherfolge (ρ.zeit.zustand j).initial .aussen (ρ.zeit.zustand j).graph
      [aussenEtikett (frag.einheit platform).einrichtung (.interrupt k irq .handler)]
      spur.speicher (ρ.zeit.zustand (j + 1)).graph ∧
    ρ.zeit.zustand (j + 1) =
      { Zustellzustand (ρ.zeit.zustand j) (ρ.hw.angebot j) k id irq c nmi with
        graph := (ρ.zeit.zustand (j + 1)).graph }

/-- A wake keeps the frame of every context. The fresh frame is installed by the return to rest,
    not by the delivery. -/
theorem rahmen_nach_aufwecken (frag : Fragment) (platform : Plattform)
    (ρ : I.Lauf (frag.einheit platform)) (j : Nat) (id : Nat × Nat) (c : Kontext)
    (spur : SchrittSpur Zelle Int) (step : WakeSchritt frag platform ρ j id c spur) :
    (ρ.zeit.zustand (j + 1)).lokal = (ρ.zeit.zustand j).lokal := by
  obtain ⟨k, irq, nmi, _, _, _, _, _, _, hnext⟩ := step
  rw [hnext]
  rfl

/-- The entry state after a wake follows from the resting invariant, not from a change of the
    delivery rule: the woken context already carried its entry frame while at rest. -/
theorem eintrittszustand_nach_aufwecken (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
    (j : Nat) (id : Nat × Nat) (c : Kontext) (spur : SchrittSpur Zelle Int)
    (step : WakeSchritt frag plan.plattform ρ j id c spur)
    (m : Modul) (off : Nat) (hoff : off = (frag.eintritte c).getD 0) :
    Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand (j + 1))) := by
  obtain ⟨k, irq, nmi, _, _, _, hruht, _, _, hnext⟩ := step
  have hinv := ruhendTraegtEintritt plan frag hlink hpriv ρ hρ j c hruht
  rw [hnext]
  have hpc : ((Zustellzustand (ρ.zeit.zustand j) (ρ.hw.angebot j) k id irq c nmi).lokal c).pc = off := by
    change ((ρ.zeit.zustand j).lokal c).pc = off
    rw [hinv.1, ← hoff]
  have hrueck : ((Zustellzustand (ρ.zeit.zustand j) (ρ.hw.angebot j) k id irq c nmi).lokal c).rueckgabe = none := by
    change ((ρ.zeit.zustand j).lokal c).rueckgabe = none
    exact hinv.2.1
  have hstopp : ((Zustellzustand (ρ.zeit.zustand j) (ρ.hw.angebot j) k id irq c nmi).lokal c).stopp = none := by
    change ((ρ.zeit.zustand j).lokal c).stopp = none
    exact hinv.2.2
  have hstatus : (Zustellzustand (ρ.zeit.zustand j) (ρ.hw.angebot j) k id irq c nmi).status c = .laeuft := by
    change Function.update (ρ.zeit.zustand j).status c .laeuft c = .laeuft
    rw [Function.update_self]
  exact eintrittszustand_bei_null m off c _ hpc hstatus hrueck hstopp

end Gabbro.Core.Linken
