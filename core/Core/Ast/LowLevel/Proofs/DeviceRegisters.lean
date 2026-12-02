module

public import Core.Ast.LowLevel.DeviceUnit
public import Core.Sicherheit.KatalogSchritt

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Device

open Annahme Katalog Maschine Sicherheit

def RegisterBefugtAussage : Prop :=
  ∀ k (binding : Binding k) access required target c s plan next,
    Rule binding access required target c s plan next →
    Befugt binding required access s c ∧
      Sicherheit.RegisterErlaubt s c.nummer (binding.question access)

theorem register_befugt : RegisterBefugtAussage := by
  intro k binding access required target c s plan next step
  have owns : Befugt binding required access s c := by
    cases step with
    | issue owns _ | consume owns _ _ _ => exact owns
  exact ⟨owns, fun _ => ⟨c, rfl, owns.1⟩⟩

/-- The form uses the actual M5 local predicate at its composed issue and reply steps. -/
def RegisterAussenLokalAussage : Prop :=
  ∀ k (binding : Binding k) access required target
    (E : Maschine.Einheit PUnit Nat UInt8 PUnit Frame PUnit PUnit PUnit PUnit)
    run t c s middle plan trace next,
    E.katalog = k →
    Rule binding access required target c s plan middle →
    FuehrtSchrittAus E.einrichtung t c s middle plan trace next →
    AussenKontextLokal E c run t s trace next ∧
      (OffeneGriffeEigen s → OffeneGriffeEigen next)

theorem register_aussenLokal : RegisterAussenLokalAussage := by
  intro k binding access required target E run t c s middle plan trace next catalogue step executes
  rcases trace with ⟨memory, events⟩
  obtain ⟨_, _, _, _, action, _, after⟩ := executes
  cases step with
  | issue owns _ =>
    cases action
    rw [after]
    refine ⟨⟨?_, [], (List.append_nil _).symm, fun _ mem => (List.not_mem_nil mem).elim⟩, ?_⟩
    · intro ev mem
      cases Ereignis.frage.inj (List.mem_singleton.mp mem)
      rw [catalogue]
      exact ⟨binding.selected, owns.2.2.1⟩
    · intro outstanding asked mem epoch unanswered
      change asked ∈ s.fragen ++ [s.stelleFrage t c (binding.question access)] at mem
      rw [List.mem_append, List.mem_singleton] at mem
      rcases mem with previous | rfl
      · exact outstanding asked previous epoch unanswered
      · exact ⟨c, rfl, owns.2.2.1⟩
  | consume _ _ _ _ _ =>
    cases action
    rw [after]
    exact ⟨⟨fun _ mem => (List.not_mem_nil mem).elim, [],
      (List.append_nil _).symm, fun _ mem => (List.not_mem_nil mem).elim⟩, fun outstanding => outstanding⟩

/-- A unit using the register protocol preserves ownership from issue to
    reply and checks successful answers at the commit cut. -/
def RegisterUnitAussenLokalAussage : Prop :=
  ∀ k (binding : Binding k) access required target
    (E : Maschine.Einheit PUnit Nat UInt8 PUnit Frame PUnit PUnit PUnit PUnit),
    E.katalog = k → (∀ form, E.system.regel form = Rule.machine binding access required target) →
    Annahme.AussenLokal E

theorem register_unit_aussenLokal : RegisterUnitAussenLokalAussage := by
  intro k binding access required target E catalogue rules
  refine ⟨Aussen.zulassung_m2 _, ?_⟩
  apply aussen_gueltig_aus_kontext
  intro run t s c w trace next step
  cases step with
  | kontext _ _ source executes =>
    obtain ⟨form, _, transfer⟩ := source
    rw [rules form] at transfer
    obtain ⟨chosen, plans, rule⟩ := transfer
    cases (List.cons.inj plans).1
    exact register_aussenLokal k binding access required target E run t c s _ _
      trace next catalogue rule executes

/-- A composed implementation step records its one device question and carries
    authority at that exact step. Answer consumption adds no second access. -/
def RegisterSafetyAussage : Prop :=
  ∀ k (binding : Binding k) access required target
    (setup : Einrichtung PUnit Nat UInt8 PUnit Frame PUnit PUnit)
    hw t c s middle plan trace next,
    Rule binding access required target c s plan middle →
    FuehrtSchrittAus setup t c s middle plan trace next →
    Sicherheit.RegisterImSchritt hw t s trace next

theorem register_safety : RegisterSafetyAussage := by
  intro k binding access required target setup hw t c s middle plan trace next step executes
  have authority := (register_befugt k binding access required target c s plan middle step).2
  rcases trace with ⟨memory, events⟩
  obtain ⟨_, _, _, _, action, _, after⟩ := executes
  cases step with
  | issue _ _ =>
    cases action
    rw [after]
    constructor
    · intro ev mem
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨fun q same => by cases same; exact authority,
        fun _ commit => by cases commit.1⟩
    · refine ⟨[], Or.inr ⟨?_, (List.append_nil _).symm⟩, fun _ mem => (List.not_mem_nil mem).elim⟩
      intro crash
      change Ereignis.persistenz .crash ∈ [_] at crash
      cases List.mem_singleton.mp crash
  | consume _ _ _ _ _ =>
    cases action
    rw [after]
    exact ⟨fun _ mem => (List.not_mem_nil mem).elim,
      [], Or.inr ⟨List.not_mem_nil, (List.append_nil _).symm⟩, fun _ mem => (List.not_mem_nil mem).elim⟩

/-- One executed consume statement issues exactly one `.registerConsume` question. The issue
    step records that single question as pending; the reply step consumes the pending question
    and issues none. Since `Denotation.consume` lowers to `registerRule binding (.consume offset)`,
    no step of the device form can repeat, merge or speculate the read. -/
def ConsumeGenauEinmalAussage : Prop :=
  ∀ k (binding : Binding k) offset required target c s plan next,
    Rule binding (.consume offset) required target c s plan next →
      (((binding.question (.consume offset)).operation = .registerConsume offset ∧
        plan.aktion = .frage (binding.question (.consume offset)) ∧
        (next.lokal c).pending = some (binding.question (.consume offset))) ∨
      (∃ answer, plan.aktion = .verbrauche answer ∧
        answer.question = binding.question (.consume offset) ∧
        (s.lokal c).pending = some (binding.question (.consume offset)) ∧
        (next.lokal c).pending = none))

theorem consume_genau_einmal : ConsumeGenauEinmalAussage := by
  intro k binding offset required target c s plan next step
  cases step with
  | issue _ _ =>
    left
    refine ⟨rfl, rfl, ?_⟩
    simp only [setFrame, Function.update_self]
  | consume _ pending _ sameQuestion _ =>
    right
    refine ⟨_, rfl, sameQuestion, pending, ?_⟩
    simp only [setFrame, Function.update_self]

def RegisterCommitAussage : Prop :=
  ∀ k (binding : Binding k) access view answer,
    atomar k.plattform view (binding.question access) = .antwort answer →
    answer.result.isOk = true →
    Aussen.GueltigBeiCommit k.plattform view (binding.question access)

theorem register_commit : RegisterCommitAussage :=
  fun _ _ _ _ _ answer ok => Aussen.atomar_gueltig answer ok

def RegisterFallibleAussage : Prop :=
  (∀ offset range answer value,
    answer.result = .ok (.register value) →
    (RegisterAccess.fallibleRead offset range).result answer =
      if range.lower ≤ value ∧ value ≤ range.upper then .value value else .readOutOfRange value) ∧
  ∀ offset range answer failure,
    answer.result = .error failure →
    (RegisterAccess.fallibleRead offset range).result answer = .refused failure

theorem register_fallible : RegisterFallibleAussage := by
  constructor
  · intro offset range answer value reply
    simp only [RegisterAccess.result, reply]
  · intro offset range answer failure reply
    simp only [RegisterAccess.result, reply]

/-- Every composed operation carries the actual M7 safety obligation,
    including the recorded question's authority at its issue cut. The former
    `kind` selector is gone: the proof never used it, so the claim holds for
    every access. -/
def RegisterRegelSicherAussage : Prop :=
  ∀ k (binding : Binding k) access,
    Sicherheit.RegelSicher (registerSafetyUnit binding access) ()

/-- Every composed operation preserves pending authority, including for
    each question it issues. The former `kind` selector is gone: the proof
    never used it, so the claim holds for every access. -/
def RegisterRegelAntwortSicherAussage : Prop :=
  ∀ k (binding : Binding k) access,
    Sicherheit.RegelAntwortSicher (registerSafetyUnit binding access) ()

def RegisterReadAussage : Prop :=
  RegisterBefugtAussage ∧ RegisterAussenLokalAussage ∧ RegisterUnitAussenLokalAussage ∧ RegisterCommitAussage ∧
  RegisterSafetyAussage ∧ RegisterRegelSicherAussage ∧ RegisterRegelAntwortSicherAussage

def RegisterWriteAussage : Prop :=
  RegisterBefugtAussage ∧ RegisterAussenLokalAussage ∧ RegisterUnitAussenLokalAussage ∧ RegisterCommitAussage ∧
  RegisterSafetyAussage ∧ RegisterRegelSicherAussage ∧ RegisterRegelAntwortSicherAussage

def RegisterReadElseAussage : Prop :=
  RegisterBefugtAussage ∧ RegisterAussenLokalAussage ∧ RegisterUnitAussenLokalAussage ∧ RegisterCommitAussage ∧
  RegisterSafetyAussage ∧ RegisterFallibleAussage ∧
  RegisterRegelSicherAussage ∧ RegisterRegelAntwortSicherAussage ∧
  ∀ (k : Katalog) (scope : Scope) (d : Denotation k scope) destination binding offset promise handler,
    d = .fallibleRead destination binding offset promise handler →
    (∀ err, d.resume (.refused err) = .branch handler) ∧
    ∀ value, d.resume (.readOutOfRange value) = .branch handler

theorem register_fallible_resume :
    ∀ (k : Katalog) (scope : Scope) (d : Denotation k scope) destination binding offset promise handler,
      d = .fallibleRead destination binding offset promise handler →
      (∀ err, d.resume (.refused err) = .branch handler) ∧
      ∀ value, d.resume (.readOutOfRange value) = .branch handler := by
  intro k scope d destination binding offset promise handler definition
  subst d
  constructor <;> intro result <;> rfl


private theorem register_trace (binding : Binding k) (access : RegisterAccess) {stepPlan : Plan}
    (step : Rule binding access required target c s stepPlan middle)
    (execute : FuehrtSchrittAus (setup binding.object) t c s middle stepPlan trace next) :
    next.buchung = s.buchung ∧ next.rechte = s.rechte ∧ next.sperren = s.sperren ∧
      (RennenImGraph s.graph → RennenImGraph next.graph) ∧
      (trace = ⟨[], []⟩ ∨
        ∃ event : FrageEreignis,
          trace = ⟨[(.kontext c, aussenEtikett (setup binding.object) (.frage event))], [.frage event]⟩) := by
  rcases trace with ⟨accesses, events⟩
  obtain ⟨_, _, _, _, action, memory, after⟩ := execute
  cases step with
  | issue _ _ =>
    cases action
    let event := s.stelleFrage t c (binding.question access)
    change Speicherfolge s.initial (.kontext c) s.graph [aussenEtikett (setup binding.object) (.frage event)]
      accesses next.graph at memory
    obtain ⟨rfl, race⟩ := aussen_label_speicher rfl memory
    refine ⟨?_, ?_, ?_, race, Or.inr ⟨event, rfl⟩⟩ <;> rw [after] <;> rfl
  | consume _ _ _ _ _ =>
    cases action
    change Speicherfolge s.initial (.kontext c) s.graph [] accesses next.graph at memory
    have unchanged : accesses = [] ∧ next.graph = s.graph := by
      generalize _h : next.graph = graph at memory ⊢
      cases memory
      exact ⟨rfl, rfl⟩
    obtain ⟨rfl, graph⟩ := unchanged
    refine ⟨?_, ?_, ?_, fun race => graph.symm ▸ race, Or.inl rfl⟩ <;> rw [after] <;> rfl

theorem register_regelSicher : RegisterRegelSicherAussage := by
  intro k binding access H run t c w vor middle next plan trace _ impl execute
  obtain ⟨selected, plans, step⟩ := impl
  cases (List.cons.inj plans).1
  obtain ⟨book, rights, locks, race, traceShape⟩ := register_trace binding access step execute
  have noCrash : ¬ Absturz trace := by
    rcases traceShape with rfl | ⟨event, rfl⟩
    · exact List.not_mem_nil
    · intro crash
      cases List.mem_singleton.mp crash
  obtain ⟨effects, releases⟩ := wirkungsloser_schritt (hw := run.hw) (t := t) noCrash book rights
  refine ⟨⟨?_, [], effects, releases⟩, ?_, fun _ => kein_sperrwechsel locks, race,
    register_safety k binding access _ _ (setup binding.object) run.hw t c vor middle plan trace next step execute,
    ?_, ?_⟩
  · intro i actor label recorded ordinary
    rcases traceShape with rfl | ⟨event, rfl⟩
    · cases recorded
    · cases i with
      | zero =>
        cases Option.some.inj recorded
        exact (ordinary rfl).elim
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at recorded
        cases recorded
  · intro _
    refine ⟨fun _ _ => trivial, ?_⟩
    intro i d declared _
    cases declared
  · refine ⟨?_, [], effects, fun _ mem => (List.not_mem_nil mem).elim⟩
    intro event present answer commit
    rcases traceShape with rfl | ⟨question, rfl⟩
    · cases present
    · cases List.mem_singleton.mp present
      cases commit.1
  · intro c' a' used
    clear traceShape
    cases step with
    | issue _ _ =>
      cases trace with
      | mk _ _ =>
        obtain ⟨rahmen, _, _, zwischen, aktion, _, zustand⟩ := execute
        cases aktion with
        | frage _ =>
          have hverb : next.verbraucht = vor.verbraucht := by
            rw [zustand]
            exact rahmen.verbraucht
          have hused := used.2.1
          have hgleich := congrFun hverb c'
          omega
    | @consume _ answer _ ready _ evidenz =>
      by_cases heq : c' = c
      · subst heq
        have ha : a' = answer := Option.some.inj (used.1.symm.trans ready)
        subst ha
        exact evidenz
      · cases trace with
        | mk _ _ =>
          obtain ⟨rahmen, _, _, zwischen, aktion, _, zustand⟩ := execute
          cases aktion with
          | verbrauche =>
            have hgleich : next.verbraucht c' = vor.verbraucht c' := by
              have e1 : next.verbraucht c' = (middle.verbrauche c).verbraucht c' := by
                rw [zustand]
              have e2 : (middle.verbrauche c).verbraucht c' = middle.verbraucht c' :=
                Function.update_of_ne (Ne.symm heq) _ _
              have e3 : middle.verbraucht c' = vor.verbraucht c' := congrFun rahmen.verbraucht c'
              exact e1.trans (e2.trans e3)
            have hused := used.2.1
            omega

/-- Issuing a question uses the checked device owner. Consuming a reply changes
    its consumption counter and leaves pending questions and their rights intact. -/
theorem register_regelAntwortSicher : RegisterRegelAntwortSicherAussage := by
  intro k binding access t c w vor middle next plan trace _ impl execute befugt
  obtain ⟨selected, plans, step⟩ := impl
  cases (List.cons.inj plans).1
  rcases trace with ⟨memory, events⟩
  obtain ⟨_, _, _, _, action, _, after⟩ := execute
  cases step with
  | issue owns _ =>
    cases action
    rw [after]
    intro q mem epoch unanswered
    change q ∈ vor.fragen ++ [vor.stelleFrage t c (binding.question access)] at mem
    rw [List.mem_append, List.mem_singleton] at mem
    rcases mem with previous | rfl
    · exact befugt q previous epoch unanswered
    · exact ⟨⟨c, rfl, owns.2.2.1⟩, fun _ => ⟨c, rfl, owns.1⟩⟩
  | consume _ _ _ _ _ =>
    cases action
    rw [after]
    exact befugt

theorem register_read : RegisterReadAussage :=
  ⟨register_befugt, register_aussenLokal, register_unit_aussenLokal, register_commit,
    register_safety, register_regelSicher, register_regelAntwortSicher⟩

theorem register_write : RegisterWriteAussage :=
  ⟨register_befugt, register_aussenLokal, register_unit_aussenLokal, register_commit,
    register_safety, register_regelSicher, register_regelAntwortSicher⟩

theorem register_readElse : RegisterReadElseAussage :=
  ⟨register_befugt, register_aussenLokal, register_unit_aussenLokal, register_commit,
    register_safety, register_fallible, register_regelSicher, register_regelAntwortSicher,
    register_fallible_resume⟩

end Gabbro.Core.Ast.LowLevel.Device
