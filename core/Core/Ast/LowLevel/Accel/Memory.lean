module

public import Core.Ast.LowLevel.Accel.Index

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Ast Katalog

/-- L19.4. The four memory spaces a kernel declares. `global` names mapped lent regions,
    `group` is shared by one workgroup, `private` belongs to one lane and `constant` is
    read-only. The three catalogue classes come from the selected row. -/
inductive AccelMemClass where
  | global
  | group
  | private
  | constant
  deriving DecidableEq, Repr

def accelSpaceClass : AccelMemClass → AccelSpaceClass
  | .global => .global
  | .group => .shared
  | .private => .perLane
  | .constant => .global

/-- Only `global` and `group` are written by more than one lane; writes to other spaces are
    private by construction. -/
def accelSharedWrite : AccelMemClass → Bool
  | .global => true
  | .group => true
  | .private => false
  | .constant => false

/-- A kernel memory region. `cleared` records that the group-end erasure step has overwritten
    its secret contents. -/
structure AccelRegion where
  space : AccelMemClass
  extent : Strecke
  secret : Bool
  cleared : Bool := false
  deriving DecidableEq, Repr

/-- One static write site of a kernel: its index expression, the region it addresses and the
    number of cells it writes. -/
structure AccelWrite where
  lane : Nat
  index : AccelIndexExpr
  region : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- A write instance is a static write site in one lane's context. -/
structure AccelWriteInstance where
  context : LaneContext
  write : AccelWrite
  deriving DecidableEq, Repr

def accelWriteSpan (base : Nat) (instance : AccelWriteInstance) : Strecke :=
  let place := accelIndexValue instance.write.index instance.context
  ⟨base + place, base + place + instance.write.width⟩

/-- The checker's write decision. A shared write is admitted only for a lane-indexed affine
    expression with a stride at least as wide as the write, a positive width and a bound region.
    The pairwise disjointness of the resulting spans is part of the same decision. -/
def accelWritesSafe (regions : List AccelRegion) : List AccelWriteInstance → Prop
  | [] => True
  | instance :: rest =>
      0 < instance.write.width ∧
      (instance.write.index.kind = .grid ∨ instance.write.index.kind = .lane) ∧
      instance.write.width ≤ instance.write.index.scale ∧
      (regions[instance.write.region]?).isSome = true ∧
      (∀ other ∈ rest, other.context.grid ≠ instance.context.grid →
        match regions[instance.write.region]?, regions[other.write.region]? with
        | some first, some second =>
            accelSharedWrite first.space = true ∧ accelSharedWrite second.space = true ∧
            Strecke.getrennt (accelWriteSpan first.extent.von instance)
              (accelWriteSpan second.extent.von other)
        | _, _ => False) ∧
      accelWritesSafe regions rest

inductive AccelAccessDecision where
  | admitted
  | refused

def accelAccessDecision (regions : List AccelRegion) (instances : List AccelWriteInstance) :
    AccelAccessDecision :=
  if accelWritesSafe regions instances then .admitted else .refused

/-- An expression with a positive stride is injective in the lane or grid index, so different
    lanes cannot produce the same write index. -/
def AccelWriteIndexInjectiveAussage : Prop :=
  ∀ (expr : AccelIndexExpr), 0 < expr.scale →
    (expr.kind = .grid ∨ expr.kind = .lane) →
    Function.Injective (fun lane => accelIndexValue expr ⟨lane, 0, 0, lane⟩)

theorem accelWriteIndexInjective : AccelWriteIndexInjectiveAussage := by
  intro expr positive kind first second equal
  simp only [accelIndexValue] at equal
  have scaled : expr.scale * first = expr.scale * second := Nat.add_right_cancel equal
  exact Nat.eq_of_mul_eq_mul_left positive scaled

/-- Every pair of distinct lanes admitted by the checker writes disjoint places. -/
def AccelWriteDisjointAussage : Prop :=
  ∀ (regions : List AccelRegion) (instances : List AccelWriteInstance),
    accelWritesSafe regions instances →
    ∀ first second, first ∈ instances → second ∈ instances →
      first.context.grid ≠ second.context.grid →
      match regions[first.write.region]?, regions[second.write.region]? with
      | some r₁, some r₂ =>
          accelSharedWrite r₁.space = true ∧ accelSharedWrite r₂.space = true ∧
          Strecke.getrennt (accelWriteSpan r₁.extent.von first)
            (accelWriteSpan r₂.extent.von second)
      | _, _ => False

theorem accelWriteDisjoint : AccelWriteDisjointAussage := by
  intro regions instances safe
  induction instances with
  | nil => intro first second firstMem; cases firstMem
  | cons instance rest ih =>
      simp only [accelWritesSafe] at safe
      rcases safe with ⟨width, kind, stride, bound, pairs, restSafe⟩
      intro first second firstMem secondMem different
      simp only [List.mem_cons] at firstMem secondMem
      rcases firstMem with rfl | firstRest
      · rcases secondMem with rfl | secondRest
        · exact (different rfl).elim
        · exact pairs second secondRest different
      · rcases secondMem with rfl | secondRest
        · have swapped : second.context.grid ≠ instance.context.grid := by
            intro equal
            exact different equal.symm
          have found := pairs first firstRest swapped
          cases hfirst : regions[first.write.region]? with
          | none => cases found
          | some r₁ =>
              cases hsecond : regions[instance.write.region]? with
              | none => cases found
              | some r₂ =>
                  simp only [hfirst, hsecond] at found ⊢
                  exact ⟨found.1, found.2.1, found.2.2.getrennt_symm⟩
        · exact ih restSafe first second firstRest secondRest different

/-- A refused write decision is exactly the negation of the safety predicate. -/
def AccelWriteRefusalAussage : Prop :=
  ∀ regions instances,
    accelAccessDecision regions instances = .refused ↔ ¬ accelWritesSafe regions instances

theorem accelWriteRefusal : AccelWriteRefusalAussage := by
  intro regions instances
  simp only [accelAccessDecision]
  by_cases safe : accelWritesSafe regions instances
  · simp only [safe, if_true]
    exact ⟨fun refused => by cases refused, fun impossible => (impossible safe).elim⟩
  · simp only [safe, if_false]
    exact ⟨fun _ => safe, fun _ => rfl⟩

/-- The GPU row names all four classes through its catalogue classes. -/
def AccelRowSpaceAussage : Prop :=
  ∀ cls : AccelMemClass, AcceleratorRow.m2Gpu.capability (.memory (accelSpaceClass cls))

theorem accelRowSpace : AccelRowSpaceAussage := by
  intro cls
  cases cls <;> simp only [accelSpaceClass, AcceleratorRow.capability,
    AcceleratorRow.m2Gpu, List.mem_cons, List.mem_nil, or_true, true_or]

/-- One erasure step at the end of a group overwrites secret group and private regions. A
    region outside those spaces, or without a secret, keeps its extent and its cleared flag. -/
def eraseGroupEnd (regions : List AccelRegion) : List AccelRegion :=
  regions.map fun region =>
    if region.secret ∧ (region.space = .group ∨ region.space = .private) then
      { region with extent := ⟨region.extent.von, region.extent.von⟩, cleared := true }
    else region

def AccelErasureAussage : Prop :=
  ∀ (regions : List AccelRegion) (index : Nat) (region : AccelRegion),
    regions[index]? = some region → region.secret = true →
    (region.space = .group ∨ region.space = .private) →
    let erased := (eraseGroupEnd regions)[index]?
    erased = some { region with extent := ⟨region.extent.von, region.extent.von⟩, cleared := true }

theorem accelErasure : AccelErasureAussage := by
  intro regions index region found secret space
  simp only [eraseGroupEnd, List.getElem?_map, found, if_pos ⟨secret, space⟩]

/-- A region not requiring erasure is unchanged by the same step. -/
def AccelErasureKeepsAussage : Prop :=
  ∀ (regions : List AccelRegion) (index : Nat) (region : AccelRegion),
    regions[index]? = some region →
    (region.secret = false ∨ (region.space ≠ .group ∧ region.space ≠ .private)) →
    (eraseGroupEnd regions)[index]? = some region

theorem accelErasureKeeps : AccelErasureKeepsAussage := by
  intro regions index region found keeps
  simp only [eraseGroupEnd, List.getElem?_map, found]
  split
  · rename_i condition
    rcases condition with ⟨secret, space⟩
    subst secret
    rcases keeps with impossible | other
    · cases impossible
    · exact (other space).elim
  · rfl

private def groupRegion : AccelRegion := ⟨.group, ⟨0, 64⟩, true, false⟩
private def globalRegion : AccelRegion := ⟨.global, ⟨0, 256⟩, false, false⟩
private def groupWrite : AccelWriteInstance :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, ⟨.lane, 4, 0⟩, 0, 4⟩⟩
private def otherWrite : AccelWriteInstance :=
  ⟨⟨2, 0, 0, 2⟩, ⟨2, ⟨.lane, 4, 0⟩, 0, 4⟩⟩

/-- Satisfiability of the admitted write decision: two lanes write disjoint cells of one
    group region. -/
def AccelWriteSatisfiableAussage : Prop :=
  ∃ (regions : List AccelRegion) (instances : List AccelWriteInstance),
    accelWritesSafe regions instances ∧
    accelAccessDecision regions instances = .admitted ∧
    Strecke.getrennt (accelWriteSpan (groupRegion.extent.von) groupWrite)
      (accelWriteSpan (groupRegion.extent.von) otherWrite)

theorem accelWrite_satisfiable : AccelWriteSatisfiableAussage := by
  let regions : List AccelRegion := [groupRegion]
  let instances : List AccelWriteInstance := [groupWrite, otherWrite]
  refine ⟨regions, instances, ?_, ?_, ?_⟩
  · simp only [accelWritesSafe, instances, regions, groupWrite, otherWrite,
      groupRegion, accelSharedWrite, accelWriteSpan, accelIndexValue, accelIndexBase,
      Strecke.getrennt, Nat.reduceLT, Nat.reduceLE, Nat.reduceAdd, Nat.reduceMul,
      Option.isSome_some, true_and]
    omega
  · rw [accelAccessDecision]
    simp only [if_pos (by
      simp only [accelWritesSafe, instances, regions, groupWrite, otherWrite,
        groupRegion, accelSharedWrite, accelWriteSpan, accelIndexValue, accelIndexBase,
        Strecke.getrennt, Nat.reduceLT, Nat.reduceLE, Nat.reduceAdd, Nat.reduceMul,
        Option.isSome_some, true_and]
      omega)]
  · simp only [accelWriteSpan, groupWrite, otherWrite, groupRegion,
      accelIndexValue, accelIndexBase, Strecke.getrennt]
    omega

/-- Satisfiability of the erasure step: a secret group region is cleared in one step. -/
def AccelErasureSatisfiableAussage : Prop :=
  ∃ (regions : List AccelRegion),
    (eraseGroupEnd regions)[0]? = some
      { groupRegion with extent := ⟨0, 0⟩, cleared := true } ∧
    groupRegion.secret = true

theorem accelErasure_satisfiable : AccelErasureSatisfiableAussage := by
  let regions : List AccelRegion := [groupRegion, globalRegion]
  refine ⟨regions, ?_, rfl⟩
  simp only [eraseGroupEnd, groupRegion, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, if_pos]

def AccelMemoryAussage : Prop :=
  AccelWriteIndexInjectiveAussage ∧ AccelWriteDisjointAussage ∧ AccelWriteRefusalAussage ∧
    AccelRowSpaceAussage ∧ AccelErasureAussage ∧ AccelErasureKeepsAussage ∧
    AccelWriteSatisfiableAussage ∧ AccelErasureSatisfiableAussage

theorem accelMemory_aussage : AccelMemoryAussage :=
  ⟨accelWriteIndexInjective, accelWriteDisjoint, accelWriteRefusal, accelRowSpace,
    accelErasure, accelErasureKeeps, accelWrite_satisfiable, accelErasure_satisfiable⟩

end Gabbro.Core.Ast.LowLevel
