module

public import Core.Ast.LowLevel.Accel.Index

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Ast Katalog

/-- L19.4. The four memory spaces a kernel declares. `global` names mapped lent regions,
    `group` is shared by one workgroup, `private` is per lane and `constant` is read-only. The
    three catalogue classes come from the selected row. -/
inductive AccelMemClass where
  | global
  | group
  | «private»
  | constant
  deriving DecidableEq, Repr

def accelSpaceClass : AccelMemClass → AccelSpaceClass
  | .global => .global
  | .group => .shared
  | AccelMemClass.«private» => .perLane
  | .constant => .global

/-- Only `global` and `group` are written by more than one lane; writes to other spaces are
    private by construction. -/
def accelSharedWrite : AccelMemClass → Bool
  | .global => true
  | .group => true
  | AccelMemClass.«private» => false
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

def accelWriteSpan (base : Nat) (site : AccelWriteInstance) : Strecke :=
  let place := accelIndexValue site.write.index site.context
  ⟨base + place, base + place + site.write.width⟩

/-- The checker's write predicate. A shared write is admitted only for a lane-indexed affine
    expression with a stride at least as wide as the write, a positive width and a bound region.
    The pairwise disjointness of the resulting spans is part of the same predicate. Its shape is
    a closed propositional combination of decidable comparisons, so the checker decides it. -/
def accelWritesSafe (regions : List AccelRegion) : List AccelWriteInstance → Prop
  | [] => True
  | site :: rest =>
      0 < site.write.width ∧
      (site.write.index.kind = .grid ∨ site.write.index.kind = .lane) ∧
      site.write.width ≤ site.write.index.scale ∧
      (regions[site.write.region]?).isSome = true ∧
      (∀ other ∈ rest, other.context.grid ≠ site.context.grid →
        match regions[site.write.region]?, regions[other.write.region]? with
        | some first, some second =>
            accelSharedWrite first.space = true ∧ accelSharedWrite second.space = true ∧
            Strecke.getrennt (accelWriteSpan first.extent.von site)
              (accelWriteSpan second.extent.von other)
        | _, _ => False) ∧
      accelWritesSafe regions rest

/-- The decision value carries the reason: an admitted decision holds the safety proof, a
    refused decision holds its negation. There is no undecided or halting answer. -/
inductive AccelAccessDecision (regions : List AccelRegion) (sites : List AccelWriteInstance) where
  | admitted (safe : accelWritesSafe regions sites)
  | refused (notSafe : ¬ accelWritesSafe regions sites)

def AccelAccessDecision.isRefused {regions : List AccelRegion} {sites : List AccelWriteInstance} :
    AccelAccessDecision regions sites → Bool
  | .admitted _ => false
  | .refused _ => true

/-- An expression with a positive stride is injective in the lane or grid index, so different
    lanes cannot produce the same write index. -/
def AccelWriteIndexInjectiveAussage : Prop :=
  ∀ (expr : AccelIndexExpr), 0 < expr.scale →
    (expr.kind = .grid ∨ expr.kind = .lane) →
    Function.Injective (fun lane => accelIndexValue expr ⟨lane, 0, 0, lane⟩)

theorem accelWriteIndexInjective : AccelWriteIndexInjectiveAussage := by
  intro expr positive kind laneFirst laneSecond equal
  rcases expr with ⟨kindValue, scale, offset⟩
  dsimp only at positive equal ⊢
  rcases kind with kindEq | kindEq
  · change kindValue = AccelIndexKind.grid at kindEq
    subst kindValue
    simp only [accelIndexValue, accelIndexBase] at equal
    have scaled : scale * laneFirst = scale * laneSecond := Nat.add_right_cancel equal
    exact Nat.eq_of_mul_eq_mul_left positive scaled
  · change kindValue = AccelIndexKind.lane at kindEq
    subst kindValue
    simp only [accelIndexValue, accelIndexBase] at equal
    have scaled : scale * laneFirst = scale * laneSecond := Nat.add_right_cancel equal
    exact Nat.eq_of_mul_eq_mul_left positive scaled

/-- Every pair of distinct lanes admitted by the checker writes disjoint places. -/
def AccelWriteDisjointAussage : Prop :=
  ∀ (regions : List AccelRegion) (sites : List AccelWriteInstance),
    accelWritesSafe regions sites →
    ∀ first second, first ∈ sites → second ∈ sites →
      first.context.grid ≠ second.context.grid →
      match regions[first.write.region]?, regions[second.write.region]? with
      | some r₁, some r₂ =>
          accelSharedWrite r₁.space = true ∧ accelSharedWrite r₂.space = true ∧
          Strecke.getrennt (accelWriteSpan r₁.extent.von first)
            (accelWriteSpan r₂.extent.von second)
      | _, _ => False

theorem accelWriteDisjoint : AccelWriteDisjointAussage := by
  intro regions sites
  induction sites with
  | nil =>
      intro safe first second firstMem
      cases firstMem
  | cons site rest ih =>
      intro safe first second firstMem secondMem different
      simp only [accelWritesSafe] at safe
      rcases safe with ⟨width, kind, stride, bound, pairs, restSafe⟩
      simp only [List.mem_cons] at firstMem secondMem
      rcases firstMem with rfl | firstRest
      · rcases secondMem with rfl | secondRest
        · exact (different rfl).elim
        · have swapped : second.context.grid ≠ first.context.grid := by
            intro equal
            exact different equal.symm
          exact pairs second secondRest swapped
      · rcases secondMem with rfl | secondRest
        · have found := pairs first firstRest different
          cases hfirst : regions[first.write.region]? with
          | none =>
              cases hsecond : regions[second.write.region]? with
              | none =>
                  simp only [hfirst, hsecond] at found
              | some _ =>
                  simp only [hfirst, hsecond] at found
          | some r₁ =>
              cases hsecond : regions[second.write.region]? with
              | none =>
                  simp only [hsecond] at found
              | some r₂ =>
                  simp only [hfirst, hsecond] at found ⊢
                  exact ⟨found.2.1, found.1, Strecke.getrennt_symm found.2.2⟩
        · exact ih restSafe first second firstRest secondRest different

/-- A kernel whose writes are not decided disjoint takes the refused decision. -/
def AccelWriteRefusalAussage : Prop :=
  ∀ (regions : List AccelRegion) (sites : List AccelWriteInstance),
    ∀ notSafe : ¬ accelWritesSafe regions sites,
      (AccelAccessDecision.refused (regions := regions) (sites := sites) notSafe).isRefused = true

theorem accelWriteRefusal : AccelWriteRefusalAussage := by
  intro regions sites notSafe
  rfl

/-- An admitted kernel writes exist, so the admitted decision is not vacuous. -/
def AccelWriteAdmittedErfuellbarAussage : Prop :=
  ∃ (regions : List AccelRegion) (sites : List AccelWriteInstance) (safe : accelWritesSafe regions sites),
    (AccelAccessDecision.admitted (regions := regions) (sites := sites) safe).isRefused = false

/-- The GPU row names all four classes through its catalogue classes. -/
def AccelRowSpaceAussage : Prop :=
  ∀ cls : AccelMemClass, AcceleratorRow.m2Gpu.capability (.memory (accelSpaceClass cls))

theorem accelRowSpace : AccelRowSpaceAussage := by
  intro cls
  cases cls <;> simp only [accelSpaceClass, AcceleratorRow.capability,
    AcceleratorRow.m2Gpu, List.mem_cons, List.mem_singleton,
    reduceCtorEq, false_or, true_or, or_true]

/-- One erasure step at the end of a group overwrites secret group and private regions. A
    region outside those spaces, or without a secret, keeps its extent and its cleared flag. -/
def eraseGroupEnd (regions : List AccelRegion) : List AccelRegion :=
  regions.map fun region =>
    if region.secret ∧ (region.space = .group ∨ region.space = AccelMemClass.«private») then
      { region with extent := ⟨region.extent.von, region.extent.von⟩, cleared := true }
    else region

def AccelErasureAussage : Prop :=
  ∀ (regions : List AccelRegion) (index : Nat) (region : AccelRegion),
    regions[index]? = some region → region.secret = true →
    (region.space = .group ∨ region.space = AccelMemClass.«private») →
    let erased := (eraseGroupEnd regions)[index]?
    erased = some { region with extent := ⟨region.extent.von, region.extent.von⟩, cleared := true }

theorem accelErasure : AccelErasureAussage := by
  intro regions index region found secret space
  rw [eraseGroupEnd, List.getElem?_map, found, Option.map_some]
  rw [if_pos ⟨secret, space⟩]

/-- A region not requiring erasure is unchanged by the same step. -/
def AccelErasureKeepsAussage : Prop :=
  ∀ (regions : List AccelRegion) (index : Nat) (region : AccelRegion),
    regions[index]? = some region →
    (region.secret = false ∨
      (region.space ≠ .group ∧ region.space ≠ AccelMemClass.«private»)) →
    (eraseGroupEnd regions)[index]? = some region

theorem accelErasureKeeps : AccelErasureKeepsAussage := by
  intro regions index region found keeps
  rw [eraseGroupEnd, List.getElem?_map, found, Option.map_some]
  split
  · rename_i condition
    rcases condition with ⟨secret, space⟩
    rcases keeps with falseSecret | otherSpace
    · rw [falseSecret] at secret
      cases secret
    · rcases space with group | privateSpace
      · exact (otherSpace.1 group).elim
      · exact (otherSpace.2 privateSpace).elim
  · rfl

def accelWitnessGroupRegion : AccelRegion := ⟨.group, ⟨0, 64⟩, true, false⟩
def accelWitnessGlobalRegion : AccelRegion := ⟨.global, ⟨0, 256⟩, false, false⟩
def accelWitnessGroupWrite : AccelWriteInstance :=
  ⟨⟨0, 0, 0, 0⟩, ⟨0, ⟨.lane, 4, 0⟩, 0, 4⟩⟩
def accelWitnessOtherWrite : AccelWriteInstance :=
  ⟨⟨2, 0, 0, 2⟩, ⟨2, ⟨.lane, 4, 0⟩, 0, 4⟩⟩

/-- Satisfiability of the admitted write decision: two lanes write disjoint cells of one
    group region. -/
def AccelWriteSatisfiableAussage : Prop :=
  ∃ (regions : List AccelRegion) (sites : List AccelWriteInstance),
    accelWritesSafe regions sites ∧
    ∃ safe : accelWritesSafe regions sites,
      (AccelAccessDecision.admitted (regions := regions) (sites := sites) safe).isRefused = false ∧
    Strecke.getrennt (accelWriteSpan accelWitnessGroupRegion.extent.von accelWitnessGroupWrite)
      (accelWriteSpan accelWitnessGroupRegion.extent.von accelWitnessOtherWrite)

theorem accelWitnessWritesSafe :
    accelWritesSafe [accelWitnessGroupRegion]
      [accelWitnessGroupWrite, accelWitnessOtherWrite] := by
  simp only [accelWritesSafe]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [accelWitnessGroupWrite]
    omega
  · exact Or.inr rfl
  · simp only [accelWitnessGroupWrite]
    omega
  · rfl
  · intro other member different
    have otherEq : other = accelWitnessOtherWrite := by
      simpa only [List.mem_singleton] using member
    subst other
    simp only [accelWitnessGroupRegion, accelWitnessGroupWrite, accelWitnessOtherWrite,
      accelSharedWrite, accelWriteSpan, accelIndexValue, accelIndexBase, Strecke.getrennt,
      List.getElem?_cons_zero, List.getElem?_nil,
      Nat.reduceAdd, Nat.reduceMul]
    exact ⟨True.intro, True.intro, Or.inl (by omega)⟩
  · simp only [accelWritesSafe]
    refine ⟨?_, ?_, ?_, ?_, ?_, True.intro⟩
    · simp only [accelWitnessOtherWrite]
      omega
    · exact Or.inr rfl
    · simp only [accelWitnessOtherWrite]
      omega
    · rfl
    · intro other member different
      cases member

theorem accelWrite_satisfiable : AccelWriteSatisfiableAussage := by
  let regions : List AccelRegion := [accelWitnessGroupRegion]
  let sites : List AccelWriteInstance := [accelWitnessGroupWrite, accelWitnessOtherWrite]
  have safe : accelWritesSafe regions sites := by
    exact accelWitnessWritesSafe
  refine ⟨regions, sites, safe, safe, rfl, ?_⟩
  simp only [accelWriteSpan, accelWitnessGroupWrite, accelWitnessOtherWrite,
    accelWitnessGroupRegion, accelIndexValue, accelIndexBase, Strecke.getrennt,
    Nat.reduceAdd, Nat.reduceMul]
  exact Or.inl (by omega)

/-- Satisfiability of the erasure step: a secret group region is cleared in one step. -/
def AccelErasureSatisfiableAussage : Prop :=
  ∃ (regions : List AccelRegion),
    (eraseGroupEnd regions)[0]? = some
      { accelWitnessGroupRegion with extent := ⟨0, 0⟩, cleared := true } ∧
    accelWitnessGroupRegion.secret = true

theorem accelErasure_satisfiable : AccelErasureSatisfiableAussage := by
  let regions : List AccelRegion := [accelWitnessGroupRegion, accelWitnessGlobalRegion]
  refine ⟨regions, ?_, rfl⟩
  simp only [eraseGroupEnd, regions, List.map_cons, List.map_nil,
    List.getElem?_cons_zero, Option.map_some]
  rw [if_pos]
  · rfl
  · exact ⟨rfl, Or.inl rfl⟩

def AccelMemoryAussage : Prop :=
  AccelWriteIndexInjectiveAussage ∧ AccelWriteDisjointAussage ∧ AccelWriteRefusalAussage ∧
    AccelWriteAdmittedErfuellbarAussage ∧ AccelRowSpaceAussage ∧ AccelErasureAussage ∧
    AccelErasureKeepsAussage ∧ AccelWriteSatisfiableAussage ∧ AccelErasureSatisfiableAussage

theorem accelMemory_aussage : AccelMemoryAussage := by
  let regions : List AccelRegion := [accelWitnessGroupRegion]
  let sites : List AccelWriteInstance := [accelWitnessGroupWrite, accelWitnessOtherWrite]
  have safe : accelWritesSafe regions sites := by
    exact accelWitnessWritesSafe
  exact ⟨accelWriteIndexInjective, accelWriteDisjoint, accelWriteRefusal,
    ⟨regions, sites, safe, rfl⟩, accelRowSpace, accelErasure, accelErasureKeeps,
    accelWrite_satisfiable, accelErasure_satisfiable⟩

end Gabbro.Core.Ast.LowLevel
