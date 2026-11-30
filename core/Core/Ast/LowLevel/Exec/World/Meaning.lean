module

public import Core.Ast.LowLevel.Exec.World.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- Total meaning of a world form. A missing declaration, an undeclared entry, an absent saved
    context, a contract not proved inside the image or a conflicting physical binding all take the
    `none` branch: the program's `else` handler runs, and no world form halts. -/
def worldEvaluate {form : WorldForm} (tree : WorldTree form) (s : WorldState) : Option WorldResult :=
  match tree with
  | .monitorState name world width =>
      if 0 < width then some (.stateDeclared name world) else none
  | .monitorCall entry _ world _ =>
      if s.hasEntry entry = true && s.hasState world = true then some (.callAccepted entry world) else none
  | .returnToWorld world target _ _ =>
      if s.inMonitor = true && s.hasState world = true then some (.worldEntered world target) else none
  | .resumeWorld world _ _ =>
      if s.inMonitor = true then
        match s.saved with
        | some saved => some (.worldResumed world saved)
        | none => none
      else none
  | .protectPhysical region world _ =>
      if s.protectAdmitted region world = true then
        match s.regionBinding region with
        | some (_, span) => some (.memoryProtected region world span)
        | none => none
      else none
  | .provideEnvironment name _ contract _ =>
      if s.contractProved contract = true then some (.environmentProvided name contract) else none

/-- The declared specification, independent of the evaluator: it states which transition is
    admitted by which gate of the frame. A monitor call needs a declared entry in a declared world,
    a return or resume a declared world in the monitor and a saved context for the resume, a
    protection a held region disjoint from every other world's span, and a provided environment a
    contract proved inside the image. A missing gate admits no result. -/
def worldSpec {form : WorldForm} (tree : WorldTree form) (s : WorldState) (result : WorldResult) :
    Prop :=
  match tree with
  | .monitorState name world width =>
      0 < width ∧ result = .stateDeclared name world
  | .monitorCall entry _ world _ =>
      s.hasEntry entry = true ∧ s.hasState world = true ∧ result = .callAccepted entry world
  | .returnToWorld world target _ _ =>
      s.inMonitor = true ∧ s.hasState world = true ∧ result = .worldEntered world target
  | .resumeWorld world _ _ =>
      s.inMonitor = true ∧
        (∃ saved, s.saved = some saved ∧ result = .worldResumed world saved)
  | .protectPhysical region world _ =>
      s.protectAdmitted region world = true ∧
        (∃ span, s.regionBinding region = some (world, span) ∧
          result = .memoryProtected region world span)
  | .provideEnvironment name _ contract _ =>
      s.contractProved contract = true ∧ result = .environmentProvided name contract

/-- The evaluator and the independent specification agree on every admitted result. -/
theorem worldEvaluate_iff_spec {form : WorldForm} (tree : WorldTree form) (s : WorldState)
    (result : WorldResult) : worldEvaluate tree s = some result ↔ worldSpec tree s result := by
  cases tree
  · rename_i name world width
    constructor
    · intro h
      by_cases widthPositive : 0 < width
      · simp only [worldEvaluate, worldSpec, widthPositive, if_true, Option.some.injEq] at h
        exact ⟨widthPositive, h.symm⟩
      · simp only [worldEvaluate, widthPositive, if_false] at h
        cases h
    · rintro ⟨widthPositive, resultEq⟩
      simp only [worldEvaluate, worldSpec, widthPositive, if_true, Option.some.injEq]
      exact resultEq.symm
  · rename_i entry parameter world otherwise
    constructor
    · intro h
      by_cases entryDeclared : s.hasEntry entry = true
      · by_cases worldDeclared : s.hasState world = true
        · simp only [worldEvaluate, worldSpec, entryDeclared, worldDeclared, decide_true,
            Bool.true_and, if_true, Option.some.injEq] at h
          exact ⟨entryDeclared, worldDeclared, h.symm⟩
        · simp only [worldEvaluate, entryDeclared, worldDeclared, decide_true, decide_false,
            Bool.and_false, if_false] at h
          cases h
      · simp only [worldEvaluate, entryDeclared, decide_false, Bool.false_and, if_false] at h
        cases h
    · rintro ⟨entryDeclared, worldDeclared, resultEq⟩
      simp only [worldEvaluate, worldSpec, entryDeclared, worldDeclared, decide_true,
        Bool.true_and, if_true, Option.some.injEq]
      exact resultEq.symm
  · rename_i world target arguments otherwise
    constructor
    · intro h
      by_cases inMonitor : s.inMonitor = true
      · by_cases worldDeclared : s.hasState world = true
        · simp only [worldEvaluate, worldSpec, inMonitor, worldDeclared, decide_true,
            Bool.true_and, if_true, Option.some.injEq] at h
          exact ⟨inMonitor, worldDeclared, h.symm⟩
        · simp only [worldEvaluate, inMonitor, worldDeclared, decide_true, decide_false,
            Bool.and_false, if_false] at h
          cases h
      · simp only [worldEvaluate, inMonitor, decide_false, Bool.false_and, if_false] at h
        cases h
    · rintro ⟨inMonitor, worldDeclared, resultEq⟩
      simp only [worldEvaluate, worldSpec, inMonitor, worldDeclared, decide_true,
        Bool.true_and, if_true, Option.some.injEq]
      exact resultEq.symm
  · rename_i world saved otherwise
    constructor
    · intro h
      by_cases inMonitor : s.inMonitor = true
      · cases savedContext : s.saved with
        | none =>
            simp only [worldEvaluate, inMonitor, decide_true, if_true, savedContext] at h
            cases h
        | some context =>
            simp only [worldEvaluate, worldSpec, inMonitor, decide_true, if_true, savedContext,
              Option.some.injEq] at h
            exact ⟨inMonitor, context, savedContext, h.symm⟩
      · simp only [worldEvaluate, inMonitor, decide_false, if_false] at h
        cases h
    · rintro ⟨inMonitor, candidate, equal, resultEq⟩
      cases savedContext : s.saved with
      | none =>
          rw [savedContext] at equal
          cases equal
      | some context =>
          have same : candidate = context := by
            rw [savedContext] at equal
            exact (Option.some.inj equal).symm
          subst candidate
          simp only [worldEvaluate, worldSpec, inMonitor, decide_true, if_true, savedContext,
            Option.some.injEq]
          exact resultEq.symm
  · rename_i region world otherwise
    constructor
    · intro h
      by_cases admitted : s.protectAdmitted region world = true
      · cases binding : s.regionBinding region with
        | none =>
            simp only [worldEvaluate, admitted, decide_true, if_true, binding] at h
            cases h
        | some pair =>
            rcases pair with ⟨boundWorld, span⟩
            have boundWorldEq : boundWorld = world := by
              unfold WorldState.protectAdmitted at admitted
              rw [binding] at admitted
              simp only [Bool.and_eq_true, decide_eq_true_eq] at admitted
              exact admitted.1
            subst boundWorld
            simp only [worldEvaluate, worldSpec, admitted, decide_true, if_true, binding,
              Option.some.injEq] at h
            exact ⟨admitted, span, binding, h.symm⟩
      · simp only [worldEvaluate, admitted, decide_false, if_false] at h
        cases h
    · rintro ⟨admitted, candidate, equal, resultEq⟩
      cases binding : s.regionBinding region with
      | none =>
          rw [binding] at equal
          cases equal
      | some pair =>
          rcases pair with ⟨boundWorld, span⟩
          have boundWorldEq : boundWorld = world := by
            unfold WorldState.protectAdmitted at admitted
            rw [binding] at admitted
            simp only [Bool.and_eq_true, decide_eq_true_eq] at admitted
            exact admitted.1
          subst boundWorld
          have same : candidate = span := by
            rw [binding] at equal
            exact (congrArg Prod.snd (Option.some.inj equal)).symm
          subst candidate
          simp only [worldEvaluate, worldSpec, admitted, decide_true, if_true, binding,
            Option.some.injEq]
          exact resultEq.symm
  · rename_i name abi contract otherwise
    constructor
    · intro h
      by_cases proved : s.contractProved contract = true
      · simp only [worldEvaluate, worldSpec, proved, decide_true, if_true, Option.some.injEq] at h
        exact ⟨proved, h.symm⟩
      · simp only [worldEvaluate, proved, decide_false, if_false] at h
        cases h
    · rintro ⟨proved, resultEq⟩
      simp only [worldEvaluate, worldSpec, proved, decide_true, if_true, Option.some.injEq]
      exact resultEq.symm

theorem worldEvaluate_total (tree : WorldTree form) (s : WorldState) :
    (worldEvaluate tree s).isSome = true ∨ worldEvaluate tree s = none := by
  cases h : worldEvaluate tree s with
  | none => exact Or.inr rfl
  | some _ => exact Or.inl rfl

/-- A successful form replaces only the field it names; a failed form leaves the frame untouched so
    the explicit else handler can take over. -/
def worldApply {form : WorldForm} (tree : WorldTree form) (s : WorldState) : WorldState :=
  match worldEvaluate tree s with
      | none => s
      | some result =>
          match result with
          | .stateDeclared name world => { s with declarations := (name, world) :: s.declarations }
          | .callAccepted _ world => { s with inMonitor := true, active := world }
          | .worldEntered world _ => { s with inMonitor := false, active := world }
          | .worldResumed world _ => { s with inMonitor := false, active := world, saved := none }
          | .memoryProtected region world span =>
              { s with installed := (region, world, span) :: s.installed }
          | .environmentProvided name contract =>
              { s with environments := (name, contract) :: s.environments }

/-- The effect of a form on the frame, stated independently of the evaluator: a successful form
    replaces exactly the field it names and leaves every other field; a refused form is the identity. -/
def worldEffect {form : WorldForm} (tree : WorldTree form) (s t : WorldState) : Prop :=
  match tree with
  | .monitorState name world width =>
      if 0 < width then t = { s with declarations := (name, world) :: s.declarations } else t = s
  | .monitorCall entry _ world _ =>
      if s.hasEntry entry = true && s.hasState world = true then
        t = { s with inMonitor := true, active := world }
      else t = s
  | .returnToWorld world _ _ _ =>
      if s.inMonitor = true && s.hasState world = true then
        t = { s with inMonitor := false, active := world }
      else t = s
  | .resumeWorld world _ _ =>
      if s.inMonitor = true then
        match s.saved with
        | some _ => t = { s with inMonitor := false, active := world, saved := none }
        | none => t = s
      else t = s
  | .protectPhysical region world _ =>
      if s.protectAdmitted region world = true then
        match s.regionBinding region with
        | some (_, span) => t = { s with installed := (region, world, span) :: s.installed }
        | none => t = s
      else t = s
  | .provideEnvironment name _ contract _ =>
      if s.contractProved contract = true then
        t = { s with environments := (name, contract) :: s.environments }
      else t = s

/-- The applied frame realises exactly the declared effect. -/
theorem worldApply_effect {form : WorldForm} (tree : WorldTree form) (s : WorldState) :
    worldEffect tree s (worldApply tree s) := by
  cases tree with
  | monitorState name world width =>
      unfold worldEffect worldApply worldEvaluate
      by_cases widthPositive : 0 < width
      · simp only [widthPositive, if_true]
      · simp only [widthPositive, if_false]
  | monitorCall entry parameter world otherwise =>
      unfold worldEffect worldApply worldEvaluate
      by_cases entryDeclared : s.hasEntry entry = true
      · by_cases worldDeclared : s.hasState world = true
        · simp only [entryDeclared, worldDeclared, decide_true, Bool.true_and, if_true]
        · simp only [entryDeclared, worldDeclared, decide_true, decide_false, Bool.false_eq_true,
            Bool.and_false, if_false]
      · simp only [entryDeclared, decide_false, Bool.false_eq_true, Bool.false_and, if_false]
  | returnToWorld world target arguments otherwise =>
      unfold worldEffect worldApply worldEvaluate
      by_cases inMonitor : s.inMonitor = true
      · by_cases worldDeclared : s.hasState world = true
        · simp only [inMonitor, worldDeclared, decide_true, Bool.true_and, if_true]
        · simp only [inMonitor, worldDeclared, decide_true, decide_false, Bool.false_eq_true,
            Bool.and_false, if_false]
      · simp only [inMonitor, decide_false, Bool.false_eq_true, Bool.false_and, if_false]
  | resumeWorld world saved otherwise =>
      unfold worldEffect worldApply worldEvaluate
      by_cases inMonitor : s.inMonitor = true
      · cases savedContext : s.saved with
        | none => simp only [inMonitor, decide_true, if_true, savedContext]
        | some context => simp only [inMonitor, decide_true, if_true, savedContext]
      · simp only [inMonitor, decide_false, Bool.false_eq_true, if_false]
  | protectPhysical region world otherwise =>
      unfold worldEffect worldApply worldEvaluate
      by_cases admitted : s.protectAdmitted region world = true
      · cases binding : s.regionBinding region with
        | none => simp only [admitted, decide_true, if_true, binding]
        | some pair => simp only [admitted, decide_true, if_true, binding]
      · simp only [admitted, Bool.false_eq_true, if_false]
  | provideEnvironment name abi contract otherwise =>
      unfold worldEffect worldApply worldEvaluate
      by_cases proved : s.contractProved contract = true
      · simp only [proved, decide_true, if_true]
      · simp only [proved, decide_false, Bool.false_eq_true, if_false]

theorem worldApply_else (tree : WorldTree form) (s : WorldState)
    (h : worldEvaluate tree s = none) : worldApply tree s = s := by
  unfold worldApply
  rw [h]

/-- The frame theorem: every world form preserves the contracts proved in the image and every
    protection already installed for a world. No form can silently drop a guarantee. -/
theorem worldApply_preserves (tree : WorldTree form) (s : WorldState) :
    (worldApply tree s).contracts = s.contracts ∧
      (∀ entry, entry ∈ s.installed → entry ∈ (worldApply tree s).installed) := by
  unfold worldApply
  cases h : worldEvaluate tree s with
  | none =>
      refine ⟨rfl, ?_⟩
      intro entry member
      exact member
  | some result =>
      cases result with
      | memoryProtected region world span =>
          refine ⟨rfl, ?_⟩
          intro entry member
          exact List.mem_cons_of_mem _ member
      | _ =>
          refine ⟨rfl, ?_⟩
          intro entry member
          exact member

/-- Isolation: a physical protection admitted by the checker is disjoint from every span another
    world already holds. The counterexample for a refusal is the conflicting region. -/
theorem worldEvaluate_protectPhysical (region : Identifier) (world : WorldKind)
    (otherwise : Identifier) (s : WorldState) :
    worldEvaluate (.protectPhysical region world otherwise) s =
      if s.protectAdmitted region world = true then
        match s.regionBinding region with
        | some (_, boundSpan) => some (.memoryProtected region world boundSpan)
        | none => none
      else none := by
  rfl

theorem world_protect_isolated (region : Identifier) (world : WorldKind) (otherwise : Identifier)
    (s : WorldState) (span : Strecke)
    (h : worldEvaluate (.protectPhysical region world otherwise) s =
      some (.memoryProtected region world span)) :
    ∀ other otherWorld otherSpan, (other, otherWorld, otherSpan) ∈ s.regions →
      other.val != region.val → otherWorld ≠ world → otherSpan.getrennt span := by
  rw [worldEvaluate_protectPhysical] at h
  by_cases admitted : s.protectAdmitted region world = true
  · simp only [admitted, if_true] at h
    obtain ⟨admittedSpan, binding, disjoint⟩ := WorldState.protectAdmitted_disjoint admitted
    cases bound : s.regionBinding region with
    | none =>
        have impossible : none = some (world, admittedSpan) := bound.symm.trans binding
        cases impossible
    | some pair =>
        rcases pair with ⟨boundWorld, boundSpan⟩
        rw [bound] at binding
        have pairs : (boundWorld, boundSpan) = (world, admittedSpan) := Option.some.inj binding
        have spanEqBound : admittedSpan = boundSpan := (congrArg Prod.snd pairs).symm
        simp only [bound, Option.some.injEq] at h
        have boundSpanEq : boundSpan = span := by
          cases h
          rfl
        subst boundSpanEq
        subst spanEqBound
        exact disjoint
  · simp only [admitted, Bool.false_eq_true, if_false] at h
    cases h

end Gabbro.Core.Ast.LowLevel
