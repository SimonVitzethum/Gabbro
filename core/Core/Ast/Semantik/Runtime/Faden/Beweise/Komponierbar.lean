/-
  File:      core/Core/Ast/Semantik/Runtime/Faden/Beweise/Komponierbar.lean
  Subject:   THE COMPOSABILITY OF THE ACCEPTED STEPS OF A LIFECYCLE INSTRUCTION WITH THE MACHINE FRAME.
             A step of `Befehl.faden` changes only frames, the acting thread's status and the ledger, records
             no memory event and no lock or outside event. The machine frame therefore holds, the read-label
             condition and the memory sequence are empty, and the action of the plan is executed by the
             corresponding constructor of `FuehrtAus` -- the internal action after a refusal, the class
             action when the machine accepts it. This proves the five independent composability statements
             pinned in `Faden/Offen.lean` and their common statement.
-/
module

public import Core.Ast.Semantik.Runtime.Faden.Offen
public import Core.Ast.Semantik.Runtime.Regeln

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

/-- Every instruction of the thread lifecycle belongs to one of the four lifecycle classes. -/
private theorem fadenform_lebenszyklus (z : Fadenform) :
    (Befehl.faden z).form.Lebenszyklus := by
  cases z <;> simp only [Befehl.form, Befehl.klasse, Fadenform.klasse,
    Schrittform.Lebenszyklus, reduceCtorEq, or_true, true_or, or_false, false_or]

/-- A lifecycle step with no memory events and no protocol events is a machine step: the empty trace
    replays the empty memory sequence, and the state after it is the state the protocol action produced,
    with the graph of the pre-state. -/
private theorem fuehrtSchrittAus_still (e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit)
    (t : Nat) (c : Kontext) (s u : Zustand) (plan : Plan) (v : Zustand)
    (rahmen : Zustandsrahmen s u) (hlesen : plan.lesen = []) (hfuss : plan.fuss = [])
    (haktion : FuehrtAus e t c s u plan.aktion [] [] v) :
    FuehrtSchrittAus e t c s u plan ⟨[], []⟩ { v with graph := s.graph } := by
  refine ⟨rahmen, ?_, [], v, haktion, ?_, rfl⟩
  · intro l hl
    rw [hlesen] at hl
    cases hl
  · rw [hlesen, hfuss]
    change Speicherfolge s.initial (.kontext c) s.graph [] [] s.graph
    exact Speicherfolge.nil _

/-- The facts every ideal step of a lifecycle instruction supplies: the form state stays in the
    machine frame, and the plan records no read and no footprint. -/
private theorem faden_schritt_fakten {z : Fadenform} {c : Kontext} {s u : Zustand} {w : PUnit.{1}}
    {plan : Plan} (step : (Befehl.faden z).ideal c s w [plan] u) :
    Zustandsrahmen s u ∧ plan.lesen = [] ∧ plan.fuss = [] := by
  change (Befehl.faden z).form.ideal c s w [plan] u at step
  obtain ⟨hu, _, hlesen, hfuss⟩ := Schrittform.lebenszyklus_ideal (fadenform_lebenszyklus z) step
  exact ⟨hu.rahmen, hlesen, hfuss⟩

/-- **Composability of the refusal of a lifecycle step** (`FadenVerweigertKomponierbarAussage`).
    The plan of the step is internal, so `FuehrtAus.intern` executes it with the empty trace. -/
theorem fadenVerweigertKomponierbar : FadenVerweigertKomponierbarAussage := by
  intro p platform z t s c w plan u _hkopf hstep hakt
  obtain ⟨rahmen, hlesen, hfuss⟩ := faden_schritt_fakten hstep
  exact ⟨_, _, fuehrtSchrittAus_still (p.einheit platform).einrichtung t c s u plan u
    rahmen hlesen hfuss (by rw [hakt]; exact FuehrtAus.intern)⟩

/-- **Composability of an accepted start** (`StarteKomponierbarAussage`). The resting thread and the
    machine's counter are the premises of `FuehrtAus.starte`; the machine records the acting context as
    the creator of the new thread. -/
theorem starteKomponierbar : StarteKomponierbarAussage := by
  intro p platform z t s c w plan u _hkopf hstep hakt hruht
  obtain ⟨rahmen, hlesen, hfuss⟩ := faden_schritt_fakten hstep
  exact ⟨_, _, fuehrtSchrittAus_still (p.einheit platform).einrichtung t c s u plan
    { u with status := Function.update u.status (.faden s.naechsterFaden) .laeuft,
             naechsterFaden := s.naechsterFaden + 1,
             erzeuger := Function.update u.erzeuger (.faden s.naechsterFaden) (some c) }
    rahmen hlesen hfuss (by rw [hakt]; exact FuehrtAus.starte hruht)⟩

/-- **Composability of an accepted join** (`VerbindeKomponierbarAussage`). The ended status of the
    joined context and the recorded creator are exactly the premises of `FuehrtAus.verbinde`; after the
    join the creator entry is cleared. -/
theorem verbindeKomponierbar : VerbindeKomponierbarAussage := by
  intro p platform z t s c w plan u kind _hkopf hstep hakt hfertig herz
  obtain ⟨rahmen, hlesen, hfuss⟩ := faden_schritt_fakten hstep
  obtain ⟨ausgang, hfertig⟩ := hfertig
  exact ⟨_, _, fuehrtSchrittAus_still (p.einheit platform).einrichtung t c s u plan
    { u with erzeuger := Function.update u.erzeuger kind none }
    rahmen hlesen hfuss (by rw [hakt]; exact FuehrtAus.verbinde hfertig herz)⟩

/-- A terminal lifecycle step has no events and preserves the graph. Its successor
    restores the interrupted dispatch when the acting context is an active handler. -/
theorem beendeVollzug (e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit)
    {z : Fadenform} {t : Nat} {s u : Zustand} {c : Kontext} {plan : Plan} {w : PUnit.{1}}
    (hstep : (Befehl.faden z).ideal c s w [plan] u) (hakt : plan.aktion = .beende)
    (hfertig : ∃ ausgang, u.status c = .beendet ausgang) :
    FuehrtSchrittAus e t c s u plan ⟨[], []⟩
      { Abschlussrueckkehr s u c with graph := s.graph } := by
  obtain ⟨rahmen, hlesen, hfuss⟩ := faden_schritt_fakten hstep
  obtain ⟨ausgang, hfertig⟩ := hfertig
  exact fuehrtSchrittAus_still e t c s u plan (Abschlussrueckkehr s u c)
    rahmen hlesen hfuss (by rw [hakt]; exact FuehrtAus.beende hfertig)

/-- **Composability of an accepted end** (`BeendeKomponierbarAussage`). -/
theorem beendeKomponierbar : BeendeKomponierbarAussage := by
  intro p platform _ _ _ _ _ _ _ _ hstep hakt hfertig
  exact ⟨_, _, beendeVollzug (p.einheit platform).einrichtung hstep hakt hfertig⟩

/-- **Composability of an accepted switch** (`WechsleKomponierbarAussage`). The free core, the running
    context on no core and the distinctness from the acting context are the premises of
    `FuehrtAus.wechsle`. -/
theorem wechsleKomponierbar : WechsleKomponierbarAussage := by
  intro p platform z t s c w plan u kern kind _hkopf hstep hakt hfrei
  obtain ⟨rahmen, hlesen, hfuss⟩ := faden_schritt_fakten hstep
  rcases hfrei with ⟨hfrei, hlaeuft, hnirgends, handers⟩
  exact ⟨_, _, fuehrtSchrittAus_still (p.einheit platform).einrichtung t c s u plan
    { u with kerne := Function.update u.kerne kern { u.kerne kern with laeuft := some kind } }
    rahmen hlesen hfuss (by rw [hakt]; exact FuehrtAus.wechsle hfrei hlaeuft hnirgends handers)⟩

/-- Every action the machine accepts is executed by the protocol with the empty trace. The actions
    that are not lifecycle actions carry `False` as their acceptance condition. -/
private theorem ausfuehrbar_fuehrtAus (e : Einrichtung Nat Zelle Int Nat Rahmen PUnit PUnit)
    (t : Nat) (c : Kontext) (s u : Zustand) (a : Aktion Nat PUnit) (h : a.Ausfuehrbar s u c) :
    ∃ v, FuehrtAus e t c s u a [] [] v := by
  cases a with
  | intern => exact ⟨u, FuehrtAus.intern⟩
  | starte => exact ⟨_, FuehrtAus.starte h⟩
  | verbinde kind =>
    obtain ⟨⟨ausgang, hfertig⟩, herz⟩ := h
    exact ⟨_, FuehrtAus.verbinde hfertig herz⟩
  | beende =>
    obtain ⟨ausgang, hfertig⟩ := h
    exact ⟨_, FuehrtAus.beende hfertig⟩
  | wechsle kern kind =>
    rcases h with ⟨hfrei, hlaeuft, hnirgends, handers⟩
    exact ⟨_, FuehrtAus.wechsle hfrei hlaeuft hnirgends handers⟩
  | maskiere _ _ => exact ⟨_, FuehrtAus.maskiere _ _⟩
  | prioritaet _ => exact ⟨_, FuehrtAus.prioritaet _⟩
  | sende _ _ _ => exact ⟨_, FuehrtAus.sende _ _ _⟩
  | leite _ _ _ => exact ⟨_, FuehrtAus.leite _ _ _⟩
  | warte _ => exact False.elim h
  | sperre _ _ => exact False.elim h
  | frage _ => exact False.elim h
  | verbrauche _ => exact False.elim h
  | rueckkehr => exact False.elim h
  | ruecknahmeAbschliessen _ => exact False.elim h

/-- **Composability of the accepted steps of a lifecycle instruction**
    (`FadenKomponierbarAussage`). The machine's acceptance condition decides which protocol action
    runs; the form supplies the frame, the empty plan and the state the action works on. -/
theorem fadenKomponierbar : FadenKomponierbarAussage := by
  intro p platform z t s c w plan u _hkopf hstep haus
  obtain ⟨rahmen, hlesen, hfuss⟩ := faden_schritt_fakten hstep
  obtain ⟨v, hv⟩ := ausfuehrbar_fuehrtAus (p.einheit platform).einrichtung t c s u
    plan.aktion haus
  exact ⟨_, _, fuehrtSchrittAus_still (p.einheit platform).einrichtung t c s u plan v
    rahmen hlesen hfuss hv⟩

/-- Every protocol action covered by the composability packet occurs at a fragment head
    with an ideal step and an executable plan. The internal action is a refusal. -/
theorem fadenKomponierbar_erfuellbar :
    ∀ a : Aktion Nat PUnit,
      a ∈ [.intern, .starte, .verbinde (.faden 2), .beende, .wechsle 0 (.faden 3)] →
      ∃ (p : Fragment) (platform : Plattform) (z : Fadenform) (s u : Zustand) (c : Kontext) (plan : Plan),
        (p.einheit platform).system.kopf s c = some (.faden z) ∧
        (Befehl.faden z).ideal c s () [plan] u ∧ plan.aktion = a ∧ a.Ausfuehrbar s u c := by
  let frame : Rahmen := { (Leerzustand.lokal eintritt) with
    pc := 0, rueckgabe := none, stopp := none
    temp := fun
      | 0 => some ⟨.int 0 0, Zahl.literal 0⟩
      | 1 => some ⟨.int 2 2, Zahl.literal 2⟩
      | 2 => some ⟨.int 3 3, Zahl.literal 3⟩
      | _ => none }
  let s : Zustand := { Leerzustand with
    lokal := fun _ => frame
    status := fun
      | .faden 0 | .faden 3 => .laeuft
      | .faden 2 => .beendet (.wert 2)
      | _ => .ruht
    kerne := fun k => { Leerzustand.kerne k with laeuft := none }
    erzeuger := fun _ => some eintritt
    naechsterFaden := 1 }
  have head (z : Fadenform) :
      ((Fragment.einzel (.faden z)).einheit .x86_64).system.kopf s eintritt = some (.faden z) :=
    (kopf_laufend (code := [.faden z]) (s := s) (c := eintritt) rfl rfl rfl).trans rfl
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · let z : Fadenform := .beende 3
    refine ⟨Fragment.einzel (.faden z), .x86_64, z, s, (Befehl.faden z).form.verweigert eintritt s,
      eintritt, Semantik.plan, head z, Or.inl ⟨?_, rfl, rfl⟩, rfl, trivial⟩
    exact Bool.false_ne_true
  · let z : Fadenform := .starte 4 0 (.int 0 4) []
    let b := Befehl.faden z
    exact ⟨Fragment.einzel b, .x86_64, z, s, b.form.faedenNach eintritt s, eintritt,
      b.plan frame 0, head z, Or.inr ⟨⟨rfl, fun _ h => (List.not_mem_nil h).elim⟩, rfl, rfl⟩,
      rfl, rfl⟩
  · let z : Fadenform := .verbinde 4 1 (.int 0 4)
    let b := Befehl.faden z
    exact ⟨Fragment.einzel b, .x86_64, z, s, b.form.faedenNach eintritt s, eintritt,
      b.plan frame 0, head z, Or.inr ⟨rfl, rfl, rfl⟩, rfl, ⟨⟨.wert 2, rfl⟩, rfl⟩⟩
  · let z : Fadenform := .beende 0
    let b := Befehl.faden z
    refine ⟨Fragment.einzel b, .x86_64, z, s, b.form.faedenNach eintritt s, eintritt,
      b.plan frame 0, head z, Or.inr ⟨rfl, rfl, rfl⟩, rfl, .wert 0, ?_⟩
    change Function.update s.status eintritt (.beendet (.wert 0)) eintritt = _
    rw [Function.update_self]
  · let z : Fadenform := .wechsle 0 2
    let b := Befehl.faden z
    exact ⟨Fragment.einzel b, .x86_64, z, s, b.form.faedenNach eintritt s, eintritt,
      b.plan frame 0, head z, Or.inr ⟨rfl, rfl, rfl⟩, rfl,
      ⟨Or.inr rfl, rfl, (fun _ h => by cases h),
        fun h => Nat.succ_ne_zero 2 (Kontext.faden.inj h)⟩⟩

end Gabbro.Core.Ast.Semantik
