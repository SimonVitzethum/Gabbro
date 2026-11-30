module

public import Core.Linken.Chirurgie.Satz.KontextGleich

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- Agreement at one context is an equivalence relation. -/
theorem stimmtAmKontext_symm (c : Kontext) {s s' : Zustand}
    (h : StimmtAmKontext c s s') : StimmtAmKontext c s' s :=
  ⟨h.1.symm, h.2.symm⟩

theorem stimmtAmKontext_trans (c : Kontext) {s s' s'' : Zustand}
    (h₁ : StimmtAmKontext c s s') (h₂ : StimmtAmKontext c s' s'') : StimmtAmKontext c s s'' :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- The head reads status and local state of the acting context alone. -/
theorem kopf_stimmt (code : List Befehl) (c : Kontext) {s s' : Zustand}
    (h : StimmtAmKontext c s s') : kopf code s c = kopf code s' c := by
  unfold StimmtAmKontext at h
  unfold kopf
  rw [h.1, h.2]

/-- The frame transfer preserves agreement at the acting context when the two states also agree on
    the liveness map. This extra premise is necessary: the private instruction `bindeRegion` reads
    `s.regionLive` in `Befehl.auswerten` (the only branch of that function that reads the map). -/
theorem nach_stimmt (b : Befehl) (c : Kontext) {s s' : Zustand}
    (h : StimmtAmKontext c s s') (hregion : s.regionLive = s'.regionLive) :
    StimmtAmKontext c (b.nach c s) (b.nach c s') := by
  unfold StimmtAmKontext Befehl.nach
  constructor
  · change s.status c = s'.status c
    exact h.1
  · rw [h.2, hregion]
    simp only [Function.update_self]

/-- The machine effect of a step changes machine fields only. Status and local state of every
    context, in particular of `c`, come from the frame state `u`. -/
theorem maschinennach_stimmt (b : Befehl) (t : Nat) (c : Kontext) (s u : Zustand) :
    StimmtAmKontext c (b.maschinennach t c s u) u := by
  unfold StimmtAmKontext Befehl.maschinennach
  cases ha : (b.plan (s.lokal c) 0).aktion <;> simp only [ha] <;> trivial

/-- The machine effect of a step keeps a context dispatched on a core: the interrupt-control cases
    either leave the core alone or replace its mask/threshold, never its running context. -/
theorem maschinennach_erhaelt_laeuft (b : Befehl) (t : Nat) (c : Kontext) (s u : Zustand) (k : Nat)
    (h : (u.kerne k).laeuft = some c) :
    ((b.maschinennach t c s u).kerne k).laeuft = some c := by
  unfold Befehl.maschinennach
  cases ha : (b.plan (s.lokal c) 0).aktion <;> simp only [ha] <;>
    first | (split <;> exact h) | exact h

/-- Relocation acts on the local state of `c` alone, so agreement at `c` survives it. -/
theorem stimmtAmKontext_zustandImModul (off : Nat) (c : Kontext) {s s' : Zustand}
    (h : StimmtAmKontext c s s') :
    StimmtAmKontext c (zustandImModul off c s) (zustandImModul off c s') := by
  unfold StimmtAmKontext
  constructor
  · change s.status c = s'.status c
    exact h.1
  · rw [zustandImModul_frame, zustandImModul_frame, h.2]

/-- A guard use reads the head and the guard at the acting frame only, so it transfers between
    states that agree at that context. -/
theorem zustandsBedarfBei_stimmt (p : Fragment) (c : Kontext) {s s' : Zustand}
    (h : StimmtAmKontext c s s') (op : PartielleOperation) (args : Operanden op) :
    zustandsBedarfBei p c s op args → zustandsBedarfBei p c s' op args := by
  intro need
  rcases need with ⟨b, head, guard⟩
  refine ⟨b, ?_, ?_⟩
  · rw [← kopf_stimmt p.code c h]
    exact head
  · rw [← h.2]
    exact guard

/-- Neither the frame transfer nor the machine effect changes the liveness map. These are the two
    equations needed to carry region agreement through a private step. -/
theorem nach_regionLive (b : Befehl) (c : Kontext) (s : Zustand) :
    Gabbro.Core.Ast.Semantik.Zustand.regionLive (b.nach c s) =
      Gabbro.Core.Ast.Semantik.Zustand.regionLive s := by
  rfl

theorem maschinennach_regionLive (b : Befehl) (t : Nat) (c : Kontext) (s u : Zustand) :
    Gabbro.Core.Ast.Semantik.Zustand.regionLive (b.maschinennach t c s u) =
      Gabbro.Core.Ast.Semantik.Zustand.regionLive u := by
  unfold Befehl.maschinennach Gabbro.Core.Ast.Semantik.Zustand.regionLive
  cases (b.plan (s.lokal c) 0).aktion <;> rfl

/-- Assigning a core to a context changes no entry condition: an entry state lives in the status and
    the local state of its context. -/
theorem eintrittszustand_mit_kern (m : Modul) (s : Zustand) (k : Nat) (kern : KernZustand Nat) :
    Eintrittszustand m s → Eintrittszustand m { s with kerne := Function.update s.kerne k kern } := by
  intro entry
  rcases entry with ⟨c, p, hpc, hstatus, hframe, hrueck, hstopp⟩
  exact ⟨c, p, hpc, hstatus, hframe, hrueck, hstopp⟩

end Gabbro.Core.Linken
