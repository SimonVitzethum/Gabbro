module

public import Core.Ast.Semantik.Runtime.Faden.Async.AwaitSource
import Core.Ast.Semantik.Runtime.Atom.Klassenrein

public section

namespace Gabbro.Core.Ast

open FutureOwnership

/-- The ownership projection of the current statement grammar has no event
    leaves. Branches and loops may still contribute control flow. -/
private inductive EventFree : Flow → Prop where
  | skip : EventFree .skip
  | seq : EventFree first → EventFree rest → EventFree (.seq first rest)
  | branch : EventFree yes → EventFree no → EventFree (.branch yes no)
  | exit : EventFree .exit
  | loop : EventFree body → EventFree (.loop mayLeave body)
  | unreachable : EventFree .unreachable

private theorem emptyPath {flow : Flow} {events : List Event} {continues : Bool}
    (path : Path flow events continues) (empty : EventFree flow) : events = [] := by
  induction path with
  | skip | exit | loopLeave => rfl
  | event => cases empty
  | seqStopped _ ih =>
    cases empty with
    | seq first _ => exact ih first
  | seqNext _ _ firstIH restIH =>
    cases empty with
    | seq first rest => rw [firstIH first, restIH rest]; rfl
  | branchLeft _ ih =>
    cases empty with
    | branch yes _ => exact ih yes
  | branchRight _ ih =>
    cases empty with
    | branch _ no => exact ih no
  | loopStopped _ ih =>
    cases empty with
    | loop body => exact ih body
  | loopNext _ _ bodyIH loopIH =>
    cases empty with
    | loop body => rw [bodyIH body, loopIH (.loop body)]; rfl

mutual

private theorem eventFreeStmt (stmt : Stmt result before after) : EventFree stmt.futureFlow :=
  match stmt with
  | .ret .. | .retVoid .. | .retOption .. => .exit
  | .ite _ yes no => .branch (eventFreeBraced yes) (eventFreeBraced no)
  | .narrowElse .. => .branch .skip .exit
  | .variantMatch _ arms => eventFreeArms arms
  | .whileBounded _ _ _ _ _ body | .forRange _ _ _ _ _ _ body => .loop (eventFreeBraced body)
  | .forever _ body => .loop (eventFreeBraced body)
  | .letValue .. | .assignVar .. | .letMutable .. | .directCall .. | .bindDirect ..
  | .tupleBind .. | .assignField .. | .letMutableValue .. | .letOption .. | .letRegion ..
  | .access .. | .emit .. | .release .. => .skip

private theorem eventFreeBlock (block : Block result before after) : EventFree block.futureFlow :=
  match block with
  | .done => .skip
  | .step first rest => .seq (eventFreeStmt first) (eventFreeBlock rest)

private theorem eventFreeBraced (block : BracedBlock result before) : EventFree block.futureFlow :=
  match block with
  | .braces body => eventFreeBlock body

private theorem eventFreeArms (arms : VariantArms result scope allowed labels payloads) :
    EventFree arms.futureFlow :=
  match arms with
  | .done => .unreachable
  | .nullary _ _ body rest | .payload _ _ _ body rest =>
    .branch (eventFreeBraced body) (eventFreeArms rest)
  | .wildcard body _ _ => eventFreeBraced body

end

private theorem eventFreeAsyncFlowAt (unit : UnitBody before after) {n name flow}
    (found : unit.asyncFlowAt n = some (name, flow)) : EventFree flow := by
  induction unit generalizing n with
  | done => cases found
  | step decl rest ih =>
    cases n with
    | zero =>
      cases decl <;> cases found
      exact eventFreeBraced _
    | succ n => exact ih (n := n) (by cases decl <;> exact found)

/-- The current grammar cannot supply the consumption premise of an await
    layout, even when the source contains an async declaration. -/
theorem UnitBody.asyncFlowAt_path_nil (unit : UnitBody before after) {n name flow events continues}
    (found : unit.asyncFlowAt n = some (name, flow)) (path : Path flow events continues) :
    events = [] :=
  emptyPath path (eventFreeAsyncFlowAt unit found)

namespace Semantik

theorem AsyncAwaitSite.not_inSource (site : AsyncAwaitSite) (source : Unit) :
    ¬ site.InSource source := by
  rintro ⟨_, _, _, ⟨_, _, _, found, path, consumed⟩, _⟩
  rw [source.2.asyncFlowAt_path_nil found path] at consumed
  exact List.not_mem_nil consumed

theorem AsyncAwaitProgram.layout_sites_nil {u : AsyncExecutorUnit capacity}
    {p : AsyncAwaitProgram u} (layout : AsyncAwaitSourceLayoutAussage u p) : p.sites = [] := by
  cases sites : p.sites with
  | nil => rfl
  | cons first rest =>
    have member : first ∈ p.sites := sites.symm ▸ List.mem_cons_self ..
    exact (first.not_inSource p.source (layout.2.1 first member).1).elim

/-- The pinned end-to-end statement needs a genuine future consumption
    constructor in the source grammar before it can be discharged. -/
theorem asyncAwaitSourceErfuellbar_refuted : ¬ AsyncAwaitSourceErfuellbarAussage := by
  rintro ⟨_, p, _, _parse, _tokens, _library, _publication, _publicationExample, layout, _resume,
    site, member, _⟩
  rw [AsyncAwaitProgram.layout_sites_nil layout] at member
  exact List.not_mem_nil member

/-- The source elaborator emits local operations, calls and accesses. A
    canonical poll publication additionally needs a lifecycle join. -/
theorem AsyncPollPublicationBinding.no_source_join {u : AsyncExecutorUnit capacity}
    (binding : AsyncPollPublicationBinding u) (site : AsyncPollReturnSite) (state : Zustand) :
    ¬ binding.atJoin site state := by
  intro found
  have member := List.mem_of_getElem? found.1
  rcases fragment_klassenrein .unit binding.source site.instruction member with
    privateOp | ⟨access, operation⟩
  · exact (site.instruction.privat_ne_faden_klasse privateOp _) rfl
  · change Befehl.faden _ = .zugriff access at operation
    cases operation

theorem asyncExecutorPollPublicationErfuellbar_refuted
    {u : AsyncExecutorUnit capacity} (binding : AsyncPollPublicationBinding u) :
    ¬ AsyncExecutorPollPublicationErfuellbarAussage u binding := by
  rintro ⟨_, _, _, ideal, _, pending, _, park, _, _, _, _, _, _, _, _, _, publications⟩
  obtain ⟨_, join, _, publication, _⟩ := publications pending park (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨_, _, _, _, found, _⟩ := publication
  exact binding.no_source_join park (ideal.zeit.zustand join) found

end Semantik
end Gabbro.Core.Ast
