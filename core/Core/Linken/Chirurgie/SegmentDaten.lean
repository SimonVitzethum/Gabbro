module

public import Core.Linken.Chirurgie.SegmentTaktFolgen
public import Core.Linken.Chirurgie.Eintritt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Once a module, an acting context and a crash-free segment start are fixed, the three segment
    data follow from the entry state, the localized guard use and the two per-tick lemmas. This is
    the assembly half of the surgery; only the construction of the start still has to be supplied. -/
theorem segment_daten_aus_eintritt (plan : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (m : Modul) (hm : m ∈ plan.module) (off : Nat) (c : Kontext) (i₀ : Nat)
    (ρ : I.Lauf ((verknuepfteFragmente plan).einheit plan.plattform))
    (hρ : I.Laeufe _ ρ) (t : I.Schnitt _ ρ) (op : PartielleOperation) (args : Operanden op)
    (hle : i₀ ≤ t.val)
    (hentry : Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i₀)))
    (hguard : zustandsBedarfBei m.fragment c (zustandImModul off c (ρ.zeit.zustand t.val)) op args)
    (hpc : ∀ j, i₀ ≤ j → j ≤ t.val →
      off ≤ ((ρ.zeit.zustand j).lokal c).pc ∧ ((ρ.zeit.zustand j).lokal c).pc < off + m.fragment.code.length)
    (hnocrash : ∀ j, i₀ ≤ j → j < t.val →
      ¬ AbsturzAngeboten ((verknuepfteFragmente plan).einheit plan.plattform).katalog ρ.hw j)
    (hstatus : ∀ j, i₀ ≤ j → j ≤ t.val → (ρ.zeit.zustand j).status c = .laeuft)
    (hhead : ∀ j, i₀ ≤ j → j < t.val → ∀ b : Befehl,
      kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand j) c = some b →
      kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand j)) c = some b) :
    ∃ (m : Modul) (_ : m ∈ plan.module) (off : Nat) (c : Kontext) (i₀ : Nat),
      i₀ ≤ t.val ∧
      Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i₀)) ∧
      zustandsBedarfBei m.fragment c (zustandImModul off c (ρ.zeit.zustand t.val)) op args ∧
      (∀ j, i₀ ≤ j → j < t.val →
        Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand (j + 1)) =
          Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j)) ∧
      ∀ j, i₀ ≤ j → j < t.val →
        StimmtAmKontext c (ρ.zeit.zustand (j + 1)) (ρ.zeit.zustand j) ∨
        ∃ b : Befehl, b.Privat ∧
          kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand j)) c = some b ∧
          StimmtAmKontext c (zustandImModul off c (ρ.zeit.zustand (j + 1)))
            (b.nach c (zustandImModul off c (ρ.zeit.zustand j))) := by
  refine ⟨m, hm, off, c, i₀, hle, hentry, hguard, ?_, ?_⟩
  · intro j hj₀ hj
    exact regionLive_ohne_absturz plan hpriv ρ j (hnocrash j hj₀ hj)
  · intro j hj₀ hj
    exact stimmtOderPrivat_ohne_absturz plan hpriv m off c ρ j (hnocrash j hj₀ hj)
      (hstatus j hj₀ (Nat.le_of_lt hj)) (hpc j hj₀ (Nat.le_of_lt hj)).1 (hhead j hj₀ hj)

end Gabbro.Core.Linken
