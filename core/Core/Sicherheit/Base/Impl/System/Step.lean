module

public import Core.Sicherheit.Base.Impl.System.Rules

/-
  The system small-step relation. One constructor per group is the extension point on which the
  group agents hang their rules; before they fill them, those constructors admit no step. A run is
  any sequence of steps: there is no scheduler, domain or core choice in the model.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- One system step: a core step local to a context, one step from each group's rules, or an error. -/
inductive SysStep : BaseSystem → Option BaseEvent → BaseSystem → Prop where
  /-- A core step rewrites one context only: `Shared`, domain and scheduling status stay equal and no
      event is emitted. -/
  | local (s t : BaseSystem) (c : Ref.Ctx) (cfg cfg' : BaseConfig)
      (source : s.contexts c = some cfg) (target : t.contexts c = some cfg')
      (step : BaseStep cfg cfg')
      (otherContexts : ∀ d, d ≠ c → t.contexts d = s.contexts d)
      (domain : t.domain = s.domain) (status : t.status = s.status)
      (shared : t.shared = s.shared) : SysStep s none t
  /-- The memory group's extension point. -/
  | memStep (rules : GroupRules) (name : BName) (s t : BaseSystem) (e : Option BaseEvent)
      (rule : rules.rule name s e t) : SysStep s e t
  /-- The concurrency group's extension point. -/
  | concStep (rules : GroupRules) (name : BName) (s t : BaseSystem) (e : Option BaseEvent)
      (rule : rules.rule name s e t) : SysStep s e t
  /-- The external group's extension point. -/
  | extStep (rules : GroupRules) (name : BName) (s t : BaseSystem) (e : Option BaseEvent)
      (rule : rules.rule name s e t) : SysStep s e t
  /-- The security group's extension point. -/
  | secStep (rules : GroupRules) (name : BName) (s t : BaseSystem) (e : Option BaseEvent)
      (rule : rules.rule name s e t) : SysStep s e t
  /-- An error step is an event; it changes no state, so it cannot hide an effect from `Ref`. -/
  | error (s : BaseSystem) (kind : ErrorKind) : SysStep s (some (.error kind)) s

/-- The events of a run; `none` marks a step invisible to `Ref`. -/
abbrev SysEvents := List (Option BaseEvent)

/-- A run is any interleaving of system steps for every context. -/
inductive SysRun : BaseSystem → SysEvents → BaseSystem → Prop where
  | nil (s : BaseSystem) : SysRun s [] s
  | cons {s t u : BaseSystem} {e : Option BaseEvent} {es : SysEvents}
      (step : SysStep s e t) (run : SysRun t es u) : SysRun s (e :: es) u

end Gabbro.Core.Base.Impl
