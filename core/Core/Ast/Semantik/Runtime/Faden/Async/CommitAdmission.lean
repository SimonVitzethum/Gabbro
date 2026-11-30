module

public import Core.Ast.Semantik.Runtime.Atom.Quelle
public import Core.Ast.Declaration.AsyncExecutorLibrary
import Core.Verfeinerung.Abnahme.Beweise.AsyncExecutorAssembly

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Beobachtung
open Maschine Katalog

private theorem Fragment.rmwFormStep (p : Fragment) (platform : Plattform)
    (s : Zustand) (c : Kontext) (z : Zugriffsform) (mode : Speicher.Modus)
    (rmw : z.klasse = .rmw mode)
    (head : (p.einheit platform).system.kopf s c = some (.zugriff z))
    (enabled : z.klasse.befugt (z.operand (s.lokal c)) s c) (read : Int) :
    FormSchritt (p.einheit platform) (.zugriff z) c s ()
      (z.klasse.plan (z.operand (s.lokal c)) read) ((Befehl.zugriff z).form.zugriffNach c s read) := by
  refine ⟨head, ?_⟩
  change (Befehl.zugriff z).ideal c s () [_] _
  apply (z.ideal_iff c s () _ _).2
  refine Or.inr ⟨enabled, read, Or.inl ?_, rfl, rfl⟩
  change z.klasse.liest = true
  simp only [rmw, Wirkungsklasse.liest]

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
  have step := p.rmwFormStep platform s c z mode rmw head enabled
  have same : QuellzustandGleich E s s :=
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  have flow := accepted.2.2.2.1.2 b
  have equalPlans := (flow.2 rfl c s () _ _ s () _ _ same (step 0) (step 1)).2.1
  have reads (read : Int) : (PlanSicht E (z.klasse.plan operand read)).1.map Speicher.Etikett.gelesen = [read] := by
    rw [rmw] <;> rfl
  have equalReads := congrArg (fun view => view.1.map Speicher.Etikett.gelesen) equalPlans
  rw [reads 0, reads 1] at equalReads
  exact (by omega : (0 : Int) ≠ 1) (List.cons.inj equalReads).1

/-- Agreement of the values supplied at common public read positions. Even
    with this agreement, a comparison must still check read occurrence,
    location, kind, mode and writes in the public plan. -/
def RmwLeseeingabenGleich (labels : Beobachtung.Etiketten Zelle) (left right : Plan) : Prop :=
  ∀ (index : Nat) (l r : Speicher.Etikett Zelle Int),
    left.lesen[index]? = some l → right.lesen[index]? = some r →
    l.ort = r.ort → oeffentlich (labels.ort l.ort) = true → l.gelesen = r.gelesen

/-- Coupling public read values alone does not suffice over the old domain
    of arbitrary source states. Changing only a booking preserves the public
    source-state comparison while changing an authorized update into a refusal. -/
theorem Fragment.rmwReadCoupling_refutes_arbitrary_states (p : Fragment) (platform : Plattform)
    (s : Zustand) (c : Kontext) (z : Zugriffsform) (mode : Speicher.Modus)
    (rmw : z.klasse = .rmw mode)
    (head : (p.einheit platform).system.kopf s c = some (.zugriff z))
    (enabled : z.klasse.befugt (z.operand (s.lokal c)) s c) :
    let E := p.einheit platform
    ∃ (other leftNext rightNext : Zustand) (left right : Plan),
      QuellzustandGleich E s other ∧
      FormSchritt E (.zugriff z) c s () left leftNext ∧
      FormSchritt E (.zugriff z) c other () right rightNext ∧
      RmwLeseeingabenGleich E.etiketten left right ∧ PlanSicht E left ≠ PlanSicht E right := by
  let E := p.einheit platform
  let other : Zustand := { s with buchung := { s.buchung with haelt := fun _ _ _ => False } }
  let b := Befehl.zugriff z
  let left := z.klasse.plan (z.operand (s.lokal c)) 0
  let leftNext := b.form.zugriffNach c s 0
  let rightNext := b.form.verweigert c other
  have denied : ¬ z.klasse.befugt (z.operand (other.lokal c)) other c := by
    rw [rmw]
    intro permitted
    obtain ⟨_, _, _, _, _, _, _, owned⟩ := permitted.1
    exact owned
  have refused : FormSchritt E b c other () plan rightNext := by
    refine ⟨head, ?_⟩
    change b.ideal c other () [plan] rightNext
    exact (z.ideal_iff c other () [plan] rightNext).2 (Or.inl ⟨denied, rfl, rfl⟩)
  have same : QuellzustandGleich E s other :=
    ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩
  refine ⟨other, leftNext, rightNext, left, plan, same,
    p.rmwFormStep platform s c z mode rmw head enabled 0, refused, ?_, ?_⟩
  · intro index _ _ _ found
    change ([] : List (Speicher.Etikett Zelle Int))[index]? = some _ at found
    rw [List.getElem?_nil] at found
    cases found
  · have leftReads : ((PlanSicht E left).1.map Speicher.Etikett.gelesen) = [0] := by
      change ((PlanSicht E (z.klasse.plan _ 0)).1.map Speicher.Etikett.gelesen) = _
      rw [rmw] <;> rfl
    intro agrees
    have equalReads := congrArg (fun view => view.1.map Speicher.Etikett.gelesen) agrees
    rw [leftReads] at equalReads
    exact List.cons_ne_nil _ _ equalReads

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

private theorem sourcePlan_rmwHead {source : Ast.Unit} {platform : Plattform}
    {c : Kontext} {s next : Zustand} {b : Befehl} {choice : PUnit} {p : Plan}
    (head : ((fragment .unit source).einheit platform).system.kopf s c = some b)
    (rule : (((fragment .unit source).einheit platform).system.regel b).ideal c s choice [p] next)
    {label : Speicher.Etikett Zelle Int} (member : label ∈ p.lesen) (rmw : label.art = .rmw) :
    ∃ z mode, b = .zugriff z ∧ z.klasse = .rmw mode ∧ b.isAsyncExecutorUpdate = true ∧
      z.klasse.befugt (z.operand (s.lokal c)) s c := by
  change b.ideal c s choice [p] next at rule
  rcases fragment_klassenrein .unit source b (kopf_mem head) with privateForm | ⟨z, rfl⟩
  · have equation := (b.ideal_privat privateForm c s choice [p] next).1 rule
    rw [(List.cons.inj equation.1).1, (b.plan_privat_leer privateForm (s.lokal c)).1] at member
    exact (List.not_mem_nil member).elim
  have step := (z.ideal_iff c s choice [p] next).1 rule
  rcases step with ⟨_, equation, _⟩ | ⟨enabled, read, _, equation, _⟩
  · rw [(List.cons.inj equation).1] at member
    exact (List.not_mem_nil member).elim
  · rw [(List.cons.inj equation).1] at member
    change label ∈ (z.klasse.plan (z.operand (s.lokal c)) read).lesen at member
    change z.klasse.befugt (z.operand (s.lokal c)) s c at enabled
    cases z with
    | tausche _ _ _ _ _ mode | vergleicheTausche _ _ _ _ _ _ mode | holeUndAddiere _ _ _ _ _ mode =>
      exact ⟨_, mode, rfl, rfl, rfl, enabled⟩
    | lade | erwarte =>
      have same := List.mem_singleton.mp member
      cases same
      cases rmw
    | speichere | veroeffentliche | zaun => exact (List.not_mem_nil member).elim

/-- A decoded commit identifies an authorized RMW at the actual cut. The
    emitting instruction belongs to the compiled source commit table. -/
theorem AsyncExecutorUnit.decoded_rmw_head (u : AsyncExecutorUnit capacity)
    (run : I.Lauf u.sourceMachine) (tick : Nat) {entry}
    (seen : u.readCommit (run.zeit.spur tick) = some entry) :
    ∃ context choice spur z mode,
      run.zeit.spur tick = some (.kontext context choice, spur) ∧
      u.sourceMachine.system.kopf (run.zeit.zustand tick) context = some (.zugriff z) ∧
      z.klasse = .rmw mode ∧ Befehl.zugriff z ∈ u.commitInstructions ∧
      z.klasse.befugt (z.operand ((run.zeit.zustand tick).lokal context))
        (run.zeit.zustand tick) context := by
  cases run.zeit.takt tick with
  | wartet trace _ _ => rw [trace] at seen; cases seen
  | schritt trace step =>
    rw [trace] at seen
    cases step with
    | @kontext _ _ p spur c choice _ _ rule executes =>
      obtain ⟨label, inSpur, rmw⟩ := u.readCommit_rmw_label seen
      obtain ⟨b, head, transfer⟩ := rule
      have localStep := Befehl.klassenGut_aktion_still
        (fragment_klassenrein .unit u.source b (kopf_mem head)) (w := choice) (by exact transfer)
      obtain ⟨_, _, locks, _, action, memory, _⟩ := executes
      obtain ⟨noLocks, noOutside, _⟩ := action.still_erhaelt localStep
      simp only [noLocks, noOutside, Aktion.graphEreignisse, List.map_nil, List.append_nil,
        List.nil_append] at memory
      rcases List.mem_append.mp (contextLabel_mem memory inSpur) with read | write
      · obtain ⟨z, mode, rfl, kind, update, granted⟩ :=
          sourcePlan_rmwHead (source := u.source) head transfer read rmw
        refine ⟨c, choice, spur, z, mode, trace, head, kind, ?_, granted⟩
        exact List.mem_filter.mpr ⟨kopf_mem head, update⟩
      · obtain ⟨cell, _, same⟩ := List.mem_map.mp write
        cases same
        cases rmw
    | antwort | interrupt | absturz | iommu => cases seen

theorem AsyncExecutorUnit.commitRules (u : AsyncExecutorUnit capacity) : AsyncExecutorCommitRulesAussage u := by
  refine ⟨u.sourceSimulation, ?_, ?_⟩
  · intro b member
    exact ⟨u.commitInstructions_mem member, b.simulation u.program u.platform⟩
  · intro run _ tick _ seen
    obtain ⟨context, choice, spur, z, _, trace, head, _, member, _⟩ :=
      u.decoded_rmw_head run tick seen
    exact ⟨context, choice, spur, .zugriff z, trace, head, member⟩

/-- The present source flow rule still rules out every real commit. -/
theorem AsyncExecutorUnit.no_admitted_commit (u : AsyncExecutorUnit capacity)
    (accepted : Annahme.Quelle.Lokal u.sourceMachine) (run : I.Lauf u.sourceMachine) (tick : Nat) :
    u.readCommit (run.zeit.spur tick) = none := by
  cases seen : u.readCommit (run.zeit.spur tick) with
  | none => rfl
  | some entry =>
    obtain ⟨context, _, _, z, mode, _, head, kind, _, granted⟩ :=
      u.decoded_rmw_head run tick seen
    exact (u.no_admitted_rmw_head accepted (run.zeit.zustand tick) context z mode kind head granted).elim

/-- The library's safety premises rule out the wake-during-poll replay: local
    source flow refuses every decoded commit, so the wake cut cannot be
    observed on an ideal run of the same unit. This is why the replay is not a
    conjunct of the library claim (S8 leaves progress unclaimed). -/
theorem asyncExecutorLibrary_replay_refuted (u : AsyncExecutorUnit 0)
    (lib : AsyncExecutorLibraryAussage u) (ideal : I.Lauf u.sourceMachine) :
    ¬ AsyncExecutorReplay (u.commits ideal.zeit.spur)
        (fun tick => some (ideal.zeit.zustand tick).epoche) := by
  intro replay
  obtain ⟨tick, _, _, _, _, _, _, _, _, _, _, _, _, _, _, claimed, _⟩ := replay
  simp only [AsyncExecutorUnit.commits, u.no_admitted_commit lib.1 ideal tick, Option.map_none] at claimed
  cases claimed

end Gabbro.Core.Ast.Semantik
