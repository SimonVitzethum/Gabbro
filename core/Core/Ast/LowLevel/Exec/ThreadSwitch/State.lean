module

public import Core.Ast.LowLevel.Exec.ThreadSwitch.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ThreadSwitch

/-- The saved extended state of one thread, as carried by the generated frame. -/
structure ThreadContext where
  pc : Nat := 0
  cycles : Nat := 0
  deriving DecidableEq

/-- The neutral per-core thread table. Authority is held per thread and is never
    copied by a switch; the domain and the declared transitions decide which
    switch is admitted. `live` is the context currently executing on the core. -/
structure ThreadState where
  current : Nat := 0
  contexts : List (Nat × ThreadContext) := []
  authority : List (Nat × Nat) := []
  domains : List (Nat × Nat) := []
  transitions : List (Nat × Nat) := []
  live : ThreadContext := {}
  deriving DecidableEq

def hasThread (s : ThreadState) (thread : Nat) : Bool :=
  s.contexts.any (fun p => p.1 == thread)

def contextAt (s : ThreadState) (thread : Nat) : ThreadContext :=
  match s.contexts.find? (fun p => p.1 == thread) with
  | some p => p.2
  | none => {}

def threadDomain (s : ThreadState) (thread : Nat) : Option Nat :=
  (s.domains.find? (fun p => p.1 == thread)).map Prod.snd

/-- A switch stays inside one domain unless the program declared a transition
    between the two named threads. Domains come from the platform, never from a
    number written by the program. -/
def sameDomainOrDeclared (s : ThreadState) (source target : Nat) : Bool :=
  match threadDomain s source, threadDomain s target with
  | some fromDomain, some toDomain =>
      fromDomain == toDomain ||
        s.transitions.any (fun p => p.1 == source && p.2 == target)
  | _, _ => false

/-- The checker decision: both threads are held by the core and the domain rule
    admits the switch. -/
def switchAdmissible (s : ThreadState) (source target : Nat) : Bool :=
  hasThread s source && hasThread s target && sameDomainOrDeclared s source target

theorem switchAdmissible_iff (s : ThreadState) (source target : Nat) :
    switchAdmissible s source target = true ↔
      hasThread s source = true ∧ hasThread s target = true ∧
        sameDomainOrDeclared s source target = true := by
  unfold switchAdmissible
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    exact ⟨ha, hb, hc⟩
  · rintro ⟨ha, hb, hc⟩
    exact ⟨⟨ha, hb⟩, hc⟩

/-- Two threads of the same domain admit a switch; a cross-domain switch without
    a declared transition is refused. -/
theorem sameDomainAdmits (s : ThreadState) (source target domain : Nat)
    (hs : threadDomain s source = some domain) (ht : threadDomain s target = some domain) :
    sameDomainOrDeclared s source target = true := by
  unfold sameDomainOrDeclared
  simp only [hs, ht, beq_self_eq_true, Bool.true_or]

theorem crossDomainRefused (s : ThreadState) (source target fromDomain toDomain : Nat)
    (hs : threadDomain s source = some fromDomain) (ht : threadDomain s target = some toDomain)
    (hne : fromDomain ≠ toDomain)
    (htrans : s.transitions.any (fun p => p.1 == source && p.2 == target) = false) :
    sameDomainOrDeclared s source target = false := by
  unfold sameDomainOrDeclared
  simp only [hs, ht, beq_eq_false_iff_ne.mpr hne, Bool.false_or, htrans]

end Gabbro.Core.Ast.LowLevel.ThreadSwitch
