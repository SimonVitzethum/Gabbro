module

public import Core.Ast.LowLevel.Exec.World.Syntax
public import Core.Katalog.Seiten

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog

/-- The saved context of a monitor call. `resume world` may only return through a checked
    transformation of this record, never to an arbitrary code item. -/
structure SavedContext where
  pc : Nat
  entry : Identifier
  deriving DecidableEq

/-- The execution state the world forms read and write. The physical partition is a list of named
    region bindings; the checker admits a protection only when its span is clear of every span bound
    to a different world. `contracts` are the contracts already proved inside the verified image:
    a provided environment needs no in-image checker and no environment assumption for its services. -/
structure WorldState where
  declarations : List (Identifier × WorldKind) := []
  entry : Option (Identifier × WorldKind) := none
  active : WorldKind := .secure
  inMonitor : Bool := false
  saved : Option SavedContext := none
  regions : List (Identifier × WorldKind × Strecke) := []
  protected : List (Identifier × WorldKind × Strecke) := []
  environments : List (Identifier × Identifier) := []
  contracts : List Identifier := []
  deriving DecidableEq

def WorldState.hasState (s : WorldState) (w : WorldKind) : Bool :=
  s.declarations.any (fun declaration => decide (declaration.2 = w))

def WorldState.hasEntry (s : WorldState) (name : Identifier) : Bool :=
  match s.entry with
  | some (declared, _) => declared.val == name.val
  | none => false

def WorldState.contractProved (s : WorldState) (contract : Identifier) : Bool :=
  s.contracts.any (fun proved => proved.val == contract.val)

def WorldState.regionBinding (s : WorldState) (region : Identifier) : Option (WorldKind × Strecke) :=
  (s.regions.find? (fun binding => binding.1.val == region.val)).map
    (fun binding => (binding.2.1, binding.2.2))

/-- A span is clear when every binding of another world is disjoint from it. Implemented as a total
    Bool recursion so the checker decides it without a quantified Decidable instance. -/
def WorldState.spansClear : List (Identifier × WorldKind × Strecke) → Strecke → WorldKind → Bool
  | [], _, _ => true
  | (_, boundWorld, span) :: rest, candidate, world =>
      (decide (boundWorld = world) || decide (span.getrennt candidate)) &&
        WorldState.spansClear rest candidate world

theorem WorldState.spansClear_other_disjoint {regions : List (Identifier × WorldKind × Strecke)}
    {candidate span : Strecke} {world : WorldKind}
    (hclear : WorldState.spansClear regions candidate world = true) :
    ∀ region boundWorld boundSpan, (region, boundWorld, boundSpan) ∈ regions →
      boundWorld ≠ world → boundSpan.getrennt candidate := by
  induction regions with
  | nil => simp only [WorldState.spansClear, List.not_mem_nil, false_implies, forall_const] at hclear ⊢
  | cons binding rest ih =>
      rcases binding with ⟨region, boundWorld, boundSpan⟩
      simp only [WorldState.spansClear, Bool.and_eq_true] at hclear
      intro region2 world2 span2 membership different
      simp only [List.mem_cons] at membership
      rcases membership with same | tail
      · cases same
        have headClear : (decide (boundWorld = world) || decide (boundSpan.getrennt candidate)) = true := hclear.1
        by_cases boundEq : boundWorld = world
        · exact (different boundEq).elim
        · simp [boundEq] at headClear
          exact of_decide_eq_true headClear
      · exact ih hclear.2 region2 world2 span2 tail different

/-- A protection is admitted only for a held region already bound to that same world and clear of all
    other worlds' spans. A missing or conflicting binding is refused, with the conflicting region as
    the counterexample. -/
def WorldState.protectAdmitted (s : WorldState) (region : Identifier) (world : WorldKind) : Bool :=
  match s.regionBinding region with
  | none => false
  | some (boundWorld, span) =>
      decide (boundWorld = world) &&
        WorldState.spansClear (s.regions.filter (fun binding => binding.1.val != region.val)) span world

theorem WorldState.protectAdmitted_disjoint {s : WorldState} {region : Identifier} {world : WorldKind}
    (admitted : s.protectAdmitted region world = true) :
    ∃ span, s.regionBinding region = some (world, span) ∧
      ∀ other otherWorld otherSpan, (other, otherWorld, otherSpan) ∈ s.regions →
        other.val != region.val → otherWorld ≠ world → otherSpan.getrennt span := by
  unfold WorldState.protectAdmitted at admitted
  cases bound : s.regionBinding region with
  | none => simp only [bound, Bool.false_eq_true] at admitted
  | some pair =>
      rcases pair with ⟨boundWorld, span⟩
      simp only [bound, Bool.and_eq_true] at admitted
      have worldEq : boundWorld = world := of_decide_eq_true admitted.1
      cases worldEq
      refine ⟨span, bound, ?_⟩
      have clear := WorldState.spansClear_other_disjoint admitted.2
      intro other otherWorld otherSpan member otherName different
      apply clear other otherWorld otherSpan
      · simp only [List.mem_filter]
        exact ⟨member, otherName⟩
      · exact different

/-- The result of a successful world form. Every form that touches hardware or firmware answers
    through `none` on a missing declaration or a refused answer, never by halting. -/
inductive WorldResult where
  | stateDeclared (name : Identifier) (world : WorldKind)
  | callAccepted (entry : Identifier) (world : WorldKind)
  | worldEntered (world : WorldKind) (target : Identifier)
  | worldResumed (world : WorldKind) (saved : SavedContext)
  | memoryProtected (region : Identifier) (world : WorldKind) (span : Strecke)
  | environmentProvided (name : Identifier) (contract : Identifier)
  deriving DecidableEq

end Gabbro.Core.Ast.LowLevel
