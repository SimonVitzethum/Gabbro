module

public import Core.Linken.Chirurgie.ZeitlaufSurgery

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The data the entry/abschottung half of the surgery contributes at a guard use: the acting
    context and segment start, the relocated entry state, the relocated guard use and, for each
    whole tick of the segment, the instruction the whole executes and the instruction at the acted
    module's relocated head (the same instruction), the segment bound on the program counter, the
    frame-only successor state and the hardware opportunity. Kept as an explicit premise until the
    entry half is integrated. -/
def ChirurgieVoraussetzung (plan : Bauplan) : Prop :=
  ∀ (frag : Fragment), linke plan = some frag →
    ∀ (ρ : I.Lauf (frag.einheit plan.plattform)) (hρ : I.Laeufe _ ρ)
      (t : I.Schnitt _ ρ) (op : PartielleOperation) (args : Operanden op),
      (kanonischeVerwendung _).bedarf ρ t op args →
      ∃ (m : Modul) (_ : m ∈ plan.module) (off : Nat) (c : Kontext) (i₀ : Nat),
        i₀ ≤ t.val ∧ 0 < t.val - i₀ ∧
        Eintrittszustand m (zustandImModul off c (ρ.zeit.zustand i₀)) ∧
        zustandsBedarfBei m.fragment c (zustandImModul off c (ρ.zeit.zustand t.val)) op args ∧
        (∀ j < t.val - i₀, ∃ b : Befehl,
          kopf (verknuepfteFragmente plan).code (ρ.zeit.zustand (i₀ + j)) c = some b ∧
          kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand (i₀ + j))) c = some b ∧
          off ≤ ((ρ.zeit.zustand (i₀ + j)).lokal c).pc ∧
          ρ.zeit.zustand (i₀ + j + 1) =
            b.maschinennach j c (ρ.zeit.zustand (i₀ + j)) (b.nach c (ρ.zeit.zustand (i₀ + j))) ∧
          (ρ.hw.angebot (i₀ + j)).crash = false ∧
          KannSchreiten ρ.hw (i₀ + j) c (ρ.zeit.zustand (i₀ + j)))

/-- The open run surgery holds for a private linked whole, provided the entry surgery supplies the
    segment data. Privacy is what makes the segment steps projectable: a frame-only instruction's
    transfer ignores the read value and the answer, so the single module needs no outside
    environment to reproduce the whole's step. -/
theorem offeneLaufChirurgie_privat
    (plan : Bauplan)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (hvorb : ChirurgieVoraussetzung plan) :
    OffeneLaufChirurgieAussage plan := by
  intro frag hlink ρ hρ t op args need
  obtain ⟨m, hm, off, c, i₀, hle, hpos, hentry, hguardm, hsteps⟩ :=
    hvorb frag hlink ρ hρ t op args need
  let n := t.val - i₀
  have hn : 0 < n := hpos
  have ht : t.val = i₀ + n := by omega
  have hcmd : ∀ j < n, ∃ b : Befehl,
      b.Privat ∧
      kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand (i₀ + j))) c = some b ∧
      off ≤ ((ρ.zeit.zustand (i₀ + j)).lokal c).pc ∧
      ρ.zeit.zustand (i₀ + j + 1) =
        b.maschinennach j c (ρ.zeit.zustand (i₀ + j)) (b.nach c (ρ.zeit.zustand (i₀ + j))) ∧
      (ρ.hw.angebot (i₀ + j)).crash = false ∧
      KannSchreiten ρ.hw (i₀ + j) c (ρ.zeit.zustand (i₀ + j)) := by
    intro j hj
    obtain ⟨b, head_whole, head_modul, hpc, hpost, hcrash, hbereit⟩ := hsteps j hj
    exact ⟨b, hpriv b (kopf_mem head_whole), head_modul, hpc, hpost, hcrash, hbereit⟩
  obtain ⟨hw, ρm, hstart, tm, htmval, htmstate⟩ :=
    Zeitlauf.aus_privatemSegment plan m off frag c i₀ n ρ hcmd hn
  refine ⟨m, hm, hw, ρm, ?_, ?_⟩
  · rw [hstart]
    exact hentry
  · refine ⟨tm, ?_⟩
    rw [htmstate, ← ht, tabellen_guard_form]
    exact ⟨c, hguardm⟩

/-- Linker acceptance for a private linked whole without a separate surgery hypothesis. The
    surgery premise of `linker_akzeptiert_aus_offen` is discharged by
    `offeneLaufChirurgie_privat`; privacy and the entry data are the only remaining assumptions. -/
theorem linker_akzeptiert_aus_offen_privat
    (plan : Bauplan) (frag : Fragment)
    (hlink : linke plan = some frag)
    (hpriv : ∀ b ∈ (verknuepfteFragmente plan).code, b.Privat)
    (offen : (verknuepfteFragmente plan).hatGeheimeLokale = false)
    (hoff : ∀ m ∈ plan.module, OffenAkzeptiertAussage m plan.plattform)
    (hvorb : ChirurgieVoraussetzung plan) :
    Akzeptiert (frag.einheit plan.plattform) := by
  apply linker_akzeptiert_aus_offen plan frag hlink hpriv offen hoff
  exact offeneLaufChirurgie_privat plan hpriv hvorb

end Gabbro.Core.Linken
