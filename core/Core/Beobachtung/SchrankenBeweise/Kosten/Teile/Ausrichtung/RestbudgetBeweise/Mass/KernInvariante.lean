/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/KernInvariante.lean
  Subject:   Frame invariant that every named continuation and active frame has
             a source function kernel, with its step transport.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RufZielHatKern
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Aufruf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every named active function and every named saved continuation has a kernel
    in the source unit. -/
def KernInvariante (u : Ast.Unit) (r : Rahmen) : Prop :=
  (∀ name, r.funktion = some name → ∃ kern, findeKern u.2 name = some kern) ∧
  (∀ k ∈ r.fortsetzungen, ∀ name, k.funktion = some name →
    ∃ kern, findeKern u.2 name = some kern)

private theorem KernInvariante.mitFeldern {u : Ast.Unit} {r r' : Rahmen}
    (h : KernInvariante u r)
    (funEq : r'.funktion = r.funktion) (stackEq : r'.fortsetzungen = r.fortsetzungen) :
    KernInvariante u r' := by
  constructor
  · intro name named
    exact h.1 name (funEq.symm.trans named)
  · intro k mem name named
    exact h.2 k (stackEq ▸ mem) name named

private theorem ruf_felder (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    ((r.ruf name args bind).funktion = r.funktion ∧
        (r.ruf name args bind).fortsetzungen = r.fortsetzungen) ∨
    ((r.ruf name args bind).funktion = some name ∧
        (r.ruf name args bind).fortsetzungen = InternalState.KontVonRuf r bind :: r.fortsetzungen) := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen, InternalState.KontVonRuf]
    repeat' first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩ | split

private theorem eintrittArgumente_felder {r entry : Rahmen} {types : List (Ty .value)}
    (prepared : r.eintrittArgumente types = some entry) :
    entry.funktion = r.funktion ∧ entry.fortsetzungen = r.fortsetzungen := by
  unfold Rahmen.eintrittArgumente at prepared
  by_cases empty : types = []
  · simp only [empty, if_true] at prepared
    cases prepared
    exact ⟨rfl, rfl⟩
  · simp only [empty, if_false] at prepared
    by_cases fits : types.all (fun ty => ty == Ty.ownedRegion) &&
        types.length ≤ r.arrivalRegions.length
    · simp only [fits, if_true] at prepared
      cases prepared
      exact ⟨rfl, rfl⟩
    · simp only [fits, if_false] at prepared
      cases prepared

private theorem Zugriffsform.felder_uebertrag (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | exact ⟨rfl, rfl⟩ | split
  all_goals exact ⟨trivial, trivial⟩

private theorem Fadenform.felder_uebertrag (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | exact ⟨rfl, rfl⟩ | split
  all_goals exact ⟨trivial, trivial⟩

private theorem verbraucheSchreibe_funktion (dst : Nat) (q : Frage) (r : Rahmen) (a : Antwort) :
    (verbraucheSchreibe dst q r a).funktion = r.funktion := by
  cases h : Antwort.uebersetzt q a with
  | none => simp only [verbraucheSchreibe, h, Rahmen.halt]
  | some v => simp only [verbraucheSchreibe, h, Rahmen.schreibe]

private theorem KernInvariante.rueckkehr {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (result : Option Dynamisch) :
    KernInvariante u (r.rueckkehr result) := by
  cases stack : r.fortsetzungen with
  | nil =>
      apply h.mitFeldern
      · simp only [Rahmen.rueckkehr, stack]
      · simp only [Rahmen.rueckkehr, stack]
  | cons k rest =>
      rw [Rahmen.rueckkehr, stack]
      constructor
      · intro nm named
        simp only at named
        exact h.2 k (by rw [stack]; exact List.mem_cons_self) nm named
      · intro j mem nm named
        simp only at mem
        exact h.2 j (by rw [stack]; exact List.mem_cons_of_mem k mem) nm named

private theorem KernInvariante.halt {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (reason : Abschluss) :
    KernInvariante u (r.halt reason) :=
  h.mitFeldern (by rfl) (by rfl)

private theorem KernInvariante.weiter {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) : KernInvariante u r.weiter :=
  h.mitFeldern (by rfl) (by rfl)

private theorem KernInvariante.kind {u : Ast.Unit} {r : Rahmen} (pc : Nat)
    (_h : KernInvariante u r) : KernInvariante u (r.kindRahmen pc) := by
  constructor
  · intro name named
    simp only [Rahmen.kindRahmen] at named
    cases named
  · intro k mem
    simp only [Rahmen.kindRahmen] at mem
    cases mem

private theorem KernInvariante.verbraucheSchreibe {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (dst : Nat) (q : Frage) (a : Antwort) :
    KernInvariante u (verbraucheSchreibe dst q r a) :=
  h.mitFeldern (verbraucheSchreibe_funktion dst q r a)
    (verbraucheSchreibe_fortsetzungen dst q r a)

private theorem KernInvariante.ruf {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value))
    (target : ∃ kern, findeKern u.2 name = some kern) :
    KernInvariante u (r.ruf name args bind) := by
  rcases ruf_felder r name args bind with ⟨funEq, stackEq⟩ | ⟨funEq, stackEq⟩
  · exact h.mitFeldern funEq stackEq
  · constructor
    · intro nm named
      rw [funEq] at named
      cases named
      exact target
    · intro k mem nm named
      rw [stackEq] at mem
      rcases List.mem_cons.mp mem with head | tail
      · subst k
        simp only [InternalState.KontVonRuf] at named
        exact h.1 nm named
      · exact h.2 k tail nm named

/-- The invariant transports through one instruction, provided the instruction's
    call targets have kernels. -/
theorem KernInvariante.uebertrag {u : Ast.Unit} {r : Rahmen}
    (h : KernInvariante u r) {b : Befehl} (live : Nat → Bool) (v : Int)
    (rufTarget : ∀ name args bind, b = .rufe name args bind →
      ∃ kern, findeKern u.2 name = some kern)
    (starteTarget : ∀ name, b = .starte name →
      ∃ kern, findeKern u.2 name = some kern) :
    KernInvariante u (b.uebertrag r live v) := by
  cases b with
  | rufe name args bind =>
      simpa only [Befehl.uebertrag, Befehl.auswerten] using
        h.ruf name args bind (rufTarget name args bind rfl)
  | zugriff form =>
      obtain ⟨funEq, stackEq⟩ := Zugriffsform.felder_uebertrag form r v
      exact h.mitFeldern (by simpa only [Befehl.uebertrag] using funEq)
        (by simpa only [Befehl.uebertrag] using stackEq)
  | faden form =>
      obtain ⟨funEq, stackEq⟩ := Fadenform.felder_uebertrag form r v
      exact h.mitFeldern (by simpa only [Befehl.uebertrag] using funEq)
        (by simpa only [Befehl.uebertrag] using stackEq)
  | starte name =>
      simp only [Befehl.uebertrag]
      unfold Befehl.auswerten
      simp only [Id.run]
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [pureRahmen]
      repeat' first | exact KernInvariante.halt h _ | split
      obtain ⟨funEq, stackEq⟩ := eintrittArgumente_felder (r := r) (by assumption)
      exact KernInvariante.ruf (h.mitFeldern funEq stackEq) name _ _
        (starteTarget name rfl)
  | zurueck src target =>
      simpa only [Befehl.uebertrag, Befehl.auswerten] using
        (KernInvariante.rueckkehr h ((r.temp src).bind (wertIn target)))
  | rueckVoid =>
      simpa only [Befehl.uebertrag, Befehl.auswerten] using (KernInvariante.rueckkehr h none)
  | _ =>
      apply h.mitFeldern
      all_goals
        simp only [Befehl.uebertrag, Befehl.auswerten, Id.run, Rahmen.schreibe,
          Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass,
          Rahmen.setzeMass, Rahmen.bindeRegion]
        repeat' first | rfl | split

end Gabbro.Core.Beobachtung
