module

public import Core.Sicherheit.Base.Impl.Step
public import Core.Sicherheit.Base.Impl.System.Shared

/-
  A system is one `BaseConfig` per context plus its domain and scheduling status, all over one
  `Shared`. Core steps only rewrite a context; group steps are the only way to change `Shared`.
  The `status` field is the scheduling status visible outside the configuration: a core step keeps
  it, while a group step may change it.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A run of the base machine: several contexts over one shared state. -/
structure BaseSystem where
  contexts : Ref.Ctx → Option BaseConfig
  domain : Ref.Ctx → Ref.Domain
  status : Ref.Ctx → BStatus
  shared : Shared

/-- The configuration of a context, if the context exists. -/
def BaseSystem.config (s : BaseSystem) (c : Ref.Ctx) : Option BaseConfig := s.contexts c

/-- Replace the configuration of one context, leaving the rest of the system untouched. -/
def BaseSystem.withContext (s : BaseSystem) (c : Ref.Ctx) (cfg : BaseConfig) : BaseSystem :=
  { s with contexts := Ref.upd s.contexts c (some cfg) }

/-- The system with no contexts and empty shared state. -/
def BaseSystem.empty (coreOf : Ref.Ctx → Nat) : BaseSystem where
  contexts := fun _ => none
  domain := fun c => c
  status := fun _ => .running
  shared := Shared.empty coreOf

end Gabbro.Core.Base.Impl
