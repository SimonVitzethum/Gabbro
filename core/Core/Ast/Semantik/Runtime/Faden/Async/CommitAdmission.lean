module

public import Core.Ast.Semantik.Runtime.Atom.Quelle
public import Core.Ast.Declaration.AsyncExecutorLibrary
import Core.Linken.Aussage
import Core.Verfeinerung.Abnahme.Beweise.AsyncExecutorAssembly

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Beobachtung
open Maschine Katalog

/-- An enabled update at a canonical fragment head refutes local flow.
    The two ideal plans from the same state read distinct values. Both read
    values appear in the public plan, before the memory protocol is applied. -/
theorem Fragment.rmwHead_refutes_lokal (p : Fragment) (platform : Plattform)
    (s : Zustand) (c : Kontext) (z : Zugriffsform) (mode : Speicher.Modus)
    (rmw : z.klasse = .rmw mode)
    (head : (p.einheit platform).system.kopf s c = some (.zugriff z))
    (enabled : z.klasse.befugt (z.operand (s.lokal c)) s c) :
    ¬ Annahme.Lokal (p.einheit platform) := by
  let E := p.einheit platform
  let b := Befehl.zugriff z
  let operand := z.operand (s.lokal c)
  intro accepted
  have step (read : Int) : FormSchritt E b c s () (z.klasse.plan operand read)
      (b.form.zugriffNach c s read) := by
    refine ⟨head, ?_⟩
    change b.ideal c s () [z.klasse.plan operand read] (b.form.zugriffNach c s read)
    apply (Zugriffsform.ideal_iff z c s () _ _).2
    refine Or.inr ⟨enabled, read, Or.inl ?_, rfl, rfl⟩
    change z.klasse.liest = true
    simp only [rmw, Wirkungsklasse.liest]
  have same : QuellzustandGleich E s s :=
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  have flow := accepted.2.2.2.1.2 b
  have equalPlans := (flow.2 rfl c s () _ _ s () _ _ same (step 0) (step 1)).2.1
  have reads (read : Int) : (PlanSicht E (z.klasse.plan operand read)).1.map Speicher.Etikett.gelesen = [read] := by
    rw [rmw] <;> rfl
  have equalReads := congrArg (fun view => view.1.map Speicher.Etikett.gelesen) equalPlans
  rw [reads 0, reads 1] at equalReads
  exact (by decide : (0 : Int) ≠ 1) (List.cons.inj equalReads).1

/-- Source-local acceptance excludes an enabled update on the actual executor machine. -/
theorem AsyncExecutorUnit.no_admitted_rmw_head (u : AsyncExecutorUnit capacity)
    (accepted : Annahme.Quelle.Lokal u.sourceMachine) (s : Zustand) (c : Kontext)
    (z : Zugriffsform) (mode : Speicher.Modus) (rmw : z.klasse = .rmw mode)
    (head : u.sourceMachine.system.kopf s c = some (.zugriff z)) :
    ¬ z.klasse.befugt (z.operand (s.lokal c)) s c :=
  fun enabled => u.program.rmwHead_refutes_lokal u.platform s c z mode rmw head enabled accepted.1

/-- The only ideal updates left in a locally accepted source are refused
    steps. A refused step contributes no label to the commit decoder. -/
theorem AsyncExecutorUnit.admitted_rmw_refused (u : AsyncExecutorUnit capacity)
    (accepted : Annahme.Quelle.Lokal u.sourceMachine) (s next : Zustand) (c : Kontext)
    (z : Zugriffsform) (mode : Speicher.Modus) (rmw : z.klasse = .rmw mode)
    (head : u.sourceMachine.system.kopf s c = some (.zugriff z)) (w : PUnit) (p : Plan)
    (step : (u.sourceMachine.system.regel (.zugriff z)).ideal c s w [p] next) : p = plan := by
  change (Befehl.zugriff z).ideal c s w [p] next at step
  rcases (Zugriffsform.ideal_iff z c s w [p] next).1 step with ⟨_, refused, _⟩ | ⟨enabled, _⟩
  · exact (List.cons.inj refused).1
  · exact (u.no_admitted_rmw_head accepted s c z mode rmw head enabled).elim

private theorem contextLabel_mem {c : Kontext} {initial : Zelle → Int} {before after}
    {plans : List (Speicher.Etikett Zelle Int)} {events}
    (execution : Speicherfolge initial (.kontext c) before plans events after)
    {label : Speicher.Etikett Zelle Int} (member : (.kontext c, label) ∈ events) : label ∈ plans := by
  induction execution with
  | nil => exact (List.not_mem_nil member).elim
  | cons init _ _ ih =>
    rcases List.mem_append.mp member with member | member
    · cases init with
      | ohne _ => exact (List.not_mem_nil member).elim
      | erste _ _ _ => cases congrArg Prod.fst (List.mem_singleton.mp member)
    · rcases List.mem_cons.mp member with same | tail
      · cases same
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih tail)

private theorem sourcePlan_noRmw {E : Einheit} (accepted : Annahme.Quelle.Lokal E)
    {c : Kontext} {s next : Zustand} {b : Befehl} {choice : PUnit} {p : Plan}
    (head : E.system.kopf s c = some b) (rule : (E.system.regel b).ideal c s choice [p] next)
    {label : Speicher.Etikett Zelle Int} (member : label ∈ p.lesen) (rmw : label.art = .rmw) : False := by
  obtain ⟨platform, fragment, origin, _, canonical⟩ := accepted.2
  change E = fragment.einheit platform at canonical
  subst E
  have classes : fragment.KlassenRein := by
    cases origin with
    | quelle _ tree => exact fragment_klassenrein .unit tree
    | mitInvarianten _ unit => exact programm_klassenrein unit.baum
    | verlinkt _ _ linked => exact Linken.linke_klassenrein linked
  change b.ideal c s choice [p] next at rule
  rcases classes b (kopf_mem head) with privateForm | ⟨z, rfl⟩
  · have equation := (b.ideal_privat privateForm c s choice [p] next).1 rule
    rw [(List.cons.inj equation.1).1, (b.plan_privat_leer privateForm (s.lokal c)).1] at member
    exact List.not_mem_nil member
  have step := (z.ideal_iff c s choice [p] next).1 rule
  rcases step with ⟨_, equation, _⟩ | ⟨enabled, read, _, equation, _⟩
  · rw [(List.cons.inj equation).1] at member
    exact List.not_mem_nil member
  · rw [(List.cons.inj equation).1] at member
    change label ∈ (z.klasse.plan (z.operand (s.lokal c)) read).lesen at member
    change z.klasse.befugt (z.operand (s.lokal c)) s c at enabled
    cases z with
    | tausche _ _ _ _ _ mode | vergleicheTausche _ _ _ _ _ _ mode | holeUndAddiere _ _ _ _ _ mode =>
      exact fragment.rmwHead_refutes_lokal platform s c _ mode rfl head enabled accepted.1
    | lade | erwarte =>
      have same := List.mem_singleton.mp member
      cases same
      cases rmw
    | speichere | veroeffentliche | zaun => exact List.not_mem_nil member

/-- A conforming ideal executor cut cannot supply any decoded commit when
    the canonical source unit is locally accepted by the current model. -/
theorem AsyncExecutorUnit.no_admitted_commit (u : AsyncExecutorUnit capacity)
    (accepted : Annahme.Quelle.Lokal u.sourceMachine) (run : I.Lauf u.sourceMachine) (tick : Nat) :
    u.readCommit (run.zeit.spur tick) = none := by
  cases run.zeit.takt tick with
  | wartet trace _ _ => simp only [trace, readCommit]
  | schritt trace step =>
    rw [trace]
    cases step with
    | @kontext _ _ p spur c choice _ _ rule executes =>
      obtain ⟨b, head, transfer⟩ := rule
      have localStep := b.impl_aktion_still (w := choice) (by exact transfer)
      obtain ⟨_, _, locks, _, action, memory, _⟩ := executes
      obtain ⟨noLocks, noOutside, _⟩ := action.still_erhaelt localStep
      simp only [noLocks, noOutside, Aktion.graphEreignisse, List.map_nil, List.append_nil,
        List.nil_append] at memory
      have readOnly (label : Speicher.Etikett Zelle Int) (member : (.kontext c, label) ∈ spur.speicher) :
          label.art ≠ .rmw := by
        intro rmw
        rcases List.mem_append.mp (contextLabel_mem memory member) with read | write
        · exact sourcePlan_noRmw accepted head transfer read rmw
        · obtain ⟨cell, _, same⟩ := List.mem_map.mp write
          cases same
          cases rmw
      have ignore (event : SpeicherAkteur Zelle × Speicher.Etikett Zelle Int)
          (member : event ∈ spur.speicher) : u.decodeEvent c event = none := by
        obtain ⟨actor, label⟩ := event
        cases actor with
        | initial _ | aussen => rfl
        | kontext actor =>
          by_cases same : actor = c
          · subst actor
            simp only [decodeEvent, readOnly label member, false_and, and_false, if_false]
          · simp only [decodeEvent, same, false_and, if_false]
      have filterEmpty (events : List (SpeicherAkteur Zelle × Speicher.Etikett Zelle Int))
          (ignored : ∀ e ∈ events, u.decodeEvent c e = none) :
          events.filterMap (u.decodeEvent c) = [] := by
        induction events with
        | nil => rfl
        | cons event rest ih =>
          simp only [List.filterMap_cons, ignored event List.mem_cons_self,
            ih (fun item member => ignored item (List.mem_cons_of_mem _ member))]
      simp only [readCommit, filterEmpty _ ignore]
    | antwort | interrupt | absturz => rfl

/-- The required replay cannot be supplied by any current canonical source
    unit. The conclusion uses the replay of the same real machine. -/
theorem asyncExecutorLibrary_refuted : ¬ ∃ (u : AsyncExecutorUnit 0), AsyncExecutorLibraryAussage u := by
  rintro ⟨u, accepted, _, _, _, ideal, _, _, _, _, replay⟩
  obtain ⟨tick, _, _, _, _, _, _, _, _, _, _, _, _, _, _, claimed, _⟩ := replay
  simp only [AsyncExecutorUnit.commits, u.no_admitted_commit accepted ideal tick, Option.map_none] at claimed
  cases claimed

theorem asyncExecutorLibraryErfuellbar_refuted : ¬ AsyncExecutorLibraryErfuellbarAussage := by
  rintro ⟨u, accepted, rules, steps, replay⟩
  exact asyncExecutorLibrary_refuted ⟨u, asyncExecutorLibrary u accepted rules steps replay⟩

end Gabbro.Core.Ast.Semantik
