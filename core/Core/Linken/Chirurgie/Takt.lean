module

public import Core.Linken.Chirurgie.Kopf

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

variable {L Ort Wert Raum Lok Grund Bedingung : Type}

/-- An IOMMU step changes only the IOMMU, graph and booking fields, so every context's status and
    frame survive it. -/
theorem StimmtAmKontext_nach_iommu (c : Kontext) {k run t offer read s spur next}
    (step : IommuSchritt k run t offer read s spur next) : StimmtAmKontext c next s := by
  rw [IommuSchritt.frame step]
  exact ⟨rfl, rfl⟩

/-- An interrupt delivery wakes exactly the handler context, whose status was at rest. A running
    context is therefore untouched: its frame is identical and so is its status. -/
theorem StimmtAmKontext_nach_interrupt (c : Kontext) {frag : Fragment} {platform : Plattform}
    {run t id s spur next}
    (step : UnterbrechungsSchritt (frag.einheit platform).einrichtung run t id s spur next)
    (hclaeuft : s.status c = .laeuft) : StimmtAmKontext c next s := by
  obtain ⟨k, irq, hctx, nmi, _, _, _, hruht, _, _, hnext⟩ := step
  refine ⟨?_, ?_⟩
  · rw [hnext]
    change Function.update s.status hctx Status.laeuft c = s.status c
    by_cases h : hctx = c
    · subst h
      rw [hclaeuft] at hruht
      cases hruht
    · rw [Function.update_of_ne (fun h' => h h'.symm)]
  · rw [hnext]
    rfl

/-- The protocol of a context step keeps the local map of every context, and keeps the status of
    every context but the acting one; a thread start only wakes the machine-created thread, which
    rests beforehand and is therefore distinct from a running context. -/
theorem fuehrtAus_status_anderer [DecidableEq L] (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    (t : Nat) (c' c : Kontext) (s u v : Zustand L Ort Wert Raum Lok Grund)
    (a : Aktion L Bedingung) (sperren : List (Speicher.Etikett Ort Wert)) (ereignisse : List Ereignis)
    (step : FuehrtAus e t c' s u a sperren ereignisse v)
    (hne : c' ≠ c) (hclaeuft : s.status c = .laeuft) (hu : u.status c = s.status c) :
    v.status c = s.status c := by
  cases a with
  | starte =>
    cases step with
    | starte ruht =>
      by_cases hthread : (.faden s.naechsterFaden : Kontext) = c
      · have hr : s.status c = .ruht := by
          simpa only [hthread] using ruht
        rw [hr] at hclaeuft
        cases hclaeuft
      · change Function.update u.status (Kontext.faden s.naechsterFaden) Status.laeuft c = s.status c
        rw [Function.update_of_ne (fun h => hthread h.symm)]
        exact hu
  | _ =>
    cases step <;> exact hu

/-- The protocol never changes a context's frame; the form has already written its own. -/
theorem fuehrtAus_lokal_erhaelt [DecidableEq L] (e : Einrichtung L Ort Wert Raum Lok Grund Bedingung)
    (t : Nat) (c' : Kontext) (s u v : Zustand L Ort Wert Raum Lok Grund)
    (a : Aktion L Bedingung) (sperren : List (Speicher.Etikett Ort Wert)) (ereignisse : List Ereignis)
    (step : FuehrtAus e t c' s u a sperren ereignisse v) : v.lokal = u.lokal := by
  cases step <;> rfl

/-- A running context is unchanged by a context step of another running context whose instruction
    is private. This is the step half of step (c) for the acting module's own ticks. -/
theorem StimmtAmKontext_nach_kontext_anderer (frag : Fragment) (platform : Plattform)
    (hw : HwLauf) (t : Nat) (c' c : Kontext) (s next : Zustand)
    (w : PUnit) (spur : SchrittSpur Zelle Int) (b : Befehl) (plan : Plan)
    (hprivb : b.Privat) (hclaeuft : s.status c = .laeuft) (hne : c' ≠ c)
    (head : kopf frag.code s c' = some b)
    (u : Zustand) (regel : (frag.einheit platform).system.ISchritt c' s w [plan] u)
    (aus : FuehrtSchrittAus (frag.einheit platform).einrichtung t c' s u plan spur next) :
    StimmtAmKontext c next s := by
  have hu_eq : u = b.nach c' s := by
    obtain ⟨i, hi, hform⟩ := regel
    change kopf frag.code s c' = some i at hi
    rw [head] at hi
    cases hi
    exact ((b.ideal_privat hprivb c' s w [plan] u).1 hform).2
  rcases aus with ⟨rahmen, _, sperren, v, fa, _, nextEq⟩
  have hu : StimmtAmKontext c u s := by
    refine ⟨?_, ?_⟩
    · rw [hu_eq, nach_status]
    · rw [hu_eq, Befehl.nach_lokal_anderer b (fun h => hne h.symm) s]
  have hv : StimmtAmKontext c v s := by
    refine ⟨?_, ?_⟩
    · exact fuehrtAus_status_anderer _ t c' c s u v plan.aktion sperren spur.aussen fa hne hclaeuft hu.1
    · rw [fuehrtAus_lokal_erhaelt _ t c' s u v plan.aktion sperren spur.aussen fa]
      exact hu.2
  rw [nextEq]
  exact hv

end Gabbro.Core.Linken
