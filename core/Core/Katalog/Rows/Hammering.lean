module

public import Mathlib.Data.Nat.Dist

@[expose] public section

namespace Gabbro.Core.Katalog.Rows

/-- A DRAM location: the bank and the row within it. Channel and rank are folded into the bank
    index, so no vendor-specific addressing is named. -/
structure DramLocation where
  bank : Nat
  row : Nat
  deriving DecidableEq, Repr

/-- The abstract map a memory row names: a physical address goes to a bank and a row. The model
    never computes this map; the selected row supplies it. -/
structure DramMapping where
  location : Nat → DramLocation

/-- A frame is a physical page identified by its physical address; a domain is a finite tag. -/
abbrev Domain := Nat
abbrev Frame := Nat
abbrev HammerRadius := Nat

/-- The defence a memory row can select. A row with no defence is not hammer-safe. -/
inductive MemoryDefence where
  | hardware
  | guardRows (n : Nat)
  deriving DecidableEq, Repr

/-- A memory row names its mapping, its blast radius and the defence it selects. The default
    defence is none, which does not make the row hammer-safe. -/
structure HammerRow where
  mapping : DramMapping
  radius : HammerRadius
  defence : Option MemoryDefence := none

/-- A mapping is well formed when distinct physical addresses name distinct DRAM locations. -/
def DramMappingWellFormedAussage (m : DramMapping) : Prop :=
  Function.Injective m.location

/-- A row holds what was written only with the hardware defence, or with guard rows at least as
    wide as the blast radius. A row without a defence fails this predicate. -/
def MemoryRowSoundAussage (row : HammerRow) : Prop :=
  match row.defence with
  | none => False
  | some .hardware => True
  | some (.guardRows n) => row.radius ≤ n

/-- One row can hammer another when both lie in one bank and their row indices are no farther apart
    than the blast radius. This is the only cross-domain step the guard rows must exclude. -/
def HammerReachAussage (row : HammerRow) (a b : Frame) : Prop :=
  (row.mapping.location a).bank = (row.mapping.location b).bank ∧
    Nat.dist (row.mapping.location a).row (row.mapping.location b).row ≤ row.radius

/-- Two frames of one bank have guard rows between them when their row indices differ by more than
    n. Frames in different banks are separated without a row gap. -/
abbrev RowsSeparatedAussage (m : DramMapping) (n : Nat) (a b : Frame) : Prop :=
  (m.location a).bank = (m.location b).bank →
    (m.location a).row + n < (m.location b).row ∨
    (m.location b).row + n < (m.location a).row

/-- The allocator's guard condition: every pair of frames of distinct domains among the listed
    domains is separated by at least n rows in its bank. Frames of one domain need no gap. -/
abbrev GuardRowsBetweenAussage (m : DramMapping) (alloc : Domain → List Frame)
    (domains : List Domain) (n : Nat) : Prop :=
  ∀ d ∈ domains, ∀ e ∈ domains, d = e ∨
    ∀ a ∈ alloc d, ∀ b ∈ alloc e, RowsSeparatedAussage m n a b

/-- The checker's decision of the allocator condition over the finite domain and frame lists. -/
def guardRowsBetween (m : DramMapping) (alloc : Domain → List Frame)
    (domains : List Domain) (n : Nat) : Bool :=
  decide (GuardRowsBetweenAussage m alloc domains n)

/-- No access of a listed domain can hammer a frame of another listed domain. -/
def NoCrossDomainHammerAussage (row : HammerRow) (alloc : Domain → List Frame)
    (domains : List Domain) : Prop :=
  ∀ d ∈ domains, ∀ e ∈ domains, d ≠ e →
    ∀ a ∈ alloc d, ∀ b ∈ alloc e, ¬ HammerReachAussage row a b

/-- The example mapping: bank 0, row equal to the physical address. -/
def linearMapping : DramMapping := ⟨fun a => ⟨0, a⟩⟩

/-- Two domains whose frames are five rows apart. -/
def exampleAlloc : Domain → List Frame
  | 0 => [0]
  | 1 => [5]
  | _ => []

/-- Two domains whose frames are only two rows apart. -/
def closeAlloc : Domain → List Frame
  | 0 => [0]
  | 1 => [2]
  | _ => []

/-- The two domains checked by the examples. -/
def exampleDomains : List Domain := [0, 1]

/-- The concrete guard-row row: radius two, two guard rows. -/
def exampleHammerRow : HammerRow := ⟨linearMapping, 2, some (.guardRows 2)⟩

theorem exampleRadius : exampleHammerRow.radius ≤ 2 := by
  simp only [exampleHammerRow, le_refl]

theorem linearMapping_wellFormed : DramMappingWellFormedAussage linearMapping := by
  intro a b h
  exact congrArg DramLocation.row h

theorem dramMappingWellFormed_satisfiable :
    ∃ m : DramMapping, DramMappingWellFormedAussage m :=
  ⟨linearMapping, linearMapping_wellFormed⟩

theorem dramMappingWellFormed_nonTrivial :
    ∃ m : DramMapping, ¬ DramMappingWellFormedAussage m := by
  let m : DramMapping := ⟨fun _ => ⟨0, 0⟩⟩
  refine ⟨m, ?_⟩
  intro h
  have heq : m.location 0 = m.location 1 := by rfl
  have bad : 0 = 1 := h heq
  omega

theorem memoryRowSound_hardware (row : HammerRow) (h : row.defence = some .hardware) :
    MemoryRowSoundAussage row := by
  simp only [MemoryRowSoundAussage, h]

theorem memoryRowSound_guardRows (row : HammerRow) (n : Nat)
    (h : row.defence = some (.guardRows n)) (hr : row.radius ≤ n) :
    MemoryRowSoundAussage row := by
  simp only [MemoryRowSoundAussage, h, hr]

theorem memoryRowSound_noDefence (row : HammerRow) (h : row.defence = none) :
    ¬ MemoryRowSoundAussage row := by
  simp only [MemoryRowSoundAussage, h, not_false_eq_true]

theorem memoryRowSound_satisfiable : ∃ row, MemoryRowSoundAussage row := by
  refine ⟨exampleHammerRow, ?_⟩
  exact memoryRowSound_guardRows exampleHammerRow 2 rfl exampleRadius

theorem memoryRowSound_nonTrivial : ∃ row, ¬ MemoryRowSoundAussage row := by
  refine ⟨⟨linearMapping, 2, none⟩, ?_⟩
  simp only [MemoryRowSoundAussage, not_false_eq_true]

/-- The reachability premise bundle is jointly satisfiable: a frame reaches itself. -/
theorem HammerReachAussage.erfuellbar : ∃ row a b, HammerReachAussage row a b := by
  refine ⟨exampleHammerRow, 0, 2, ?_⟩
  simp only [HammerReachAussage, exampleHammerRow, linearMapping, Nat.dist,
    Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, reduceCtorEq, true_and, le_refl]

/-- Reachability is not vacuous: frames a hundred rows apart are out of blast radius two. -/
theorem HammerReachAussage.nichtTrivial : ∃ row a b, ¬ HammerReachAussage row a b := by
  refine ⟨exampleHammerRow, 0, 100, ?_⟩
  intro h
  have hdist := h.2
  have r0 : (exampleHammerRow.mapping.location 0).row = 0 := rfl
  have r100 : (exampleHammerRow.mapping.location 100).row = 100 := rfl
  have hrad : exampleHammerRow.radius = 2 := rfl
  have hdist100 : Nat.dist 0 100 = 100 := by decide
  rw [r0, r100, hrad, hdist100] at hdist
  omega

/-- The decision agrees with the allocator condition. -/
theorem guardRowsBetween_iff (m : DramMapping) (alloc : Domain → List Frame)
    (domains : List Domain) (n : Nat) :
    guardRowsBetween m alloc domains n = true ↔ GuardRowsBetweenAussage m alloc domains n := by
  simp only [guardRowsBetween, decide_eq_true_eq]

theorem exampleGuard :
    GuardRowsBetweenAussage exampleHammerRow.mapping exampleAlloc exampleDomains 2 := by
  intro d hd e he
  simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
    reduceCtorEq, false_or, true_or, or_false] at hd he
  rcases hd with rfl | rfl
  · rcases he with rfl | rfl
    · left
      rfl
    · right
      intro a ha b hb
      simp only [exampleAlloc, List.mem_singleton] at ha hb
      subst a
      subst b
      simp only [RowsSeparatedAussage, exampleHammerRow, linearMapping, reduceCtorEq,
        Nat.reduceAdd, Nat.reduceLT, true_implies, true_or, false_or]
  · rcases he with rfl | rfl
    · right
      intro a ha b hb
      simp only [exampleAlloc, List.mem_singleton] at ha hb
      subst a
      subst b
      simp only [RowsSeparatedAussage, exampleHammerRow, linearMapping, reduceCtorEq,
        Nat.reduceAdd, Nat.reduceLT, true_implies, true_or, false_or]
    · left
      rfl

/-- With guard rows at least as wide as the radius and a separating allocator, an access of one
    domain cannot hammer a frame of another domain. -/
theorem noCrossDomainHammer (row : HammerRow) (alloc : Domain → List Frame)
    (domains : List Domain) (n : Nat)
    (hdef : row.defence = some (.guardRows n)) (hr : row.radius ≤ n)
    (hg : GuardRowsBetweenAussage row.mapping alloc domains n) :
    NoCrossDomainHammerAussage row alloc domains := by
  intro d hd e he hne a ha b hb hreach
  have hsep : RowsSeparatedAussage row.mapping n a b := by
    rcases hg d hd e he with hde | hsep
    · exact (hne hde).elim
    · exact hsep a ha b hb
  simp only [HammerReachAussage] at hreach
  rcases hreach with ⟨hbank, hdist⟩
  have hrow := hsep hbank
  rcases hrow with hlt | hlt
  · have hle : (row.mapping.location a).row ≤ (row.mapping.location b).row := by omega
    rw [Nat.dist_eq_sub_of_le hle] at hdist
    have hlarge : n < (row.mapping.location b).row - (row.mapping.location a).row := by
      exact (Nat.lt_sub_iff_add_lt').2 hlt
    exact (not_lt_of_ge (le_trans hdist hr)) hlarge
  · have hle : (row.mapping.location b).row ≤ (row.mapping.location a).row := by omega
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hle] at hdist
    have hlarge : n < (row.mapping.location a).row - (row.mapping.location b).row := by
      exact (Nat.lt_sub_iff_add_lt').2 hlt
    exact (not_lt_of_ge (le_trans hdist hr)) hlarge

theorem noCrossDomainHammer_erfuellbar :
    ∃ row : HammerRow, ∃ alloc : Domain → List Frame, ∃ domains : List Domain, ∃ n : Nat,
      row.defence = some (.guardRows n) ∧ row.radius ≤ n ∧
      GuardRowsBetweenAussage row.mapping alloc domains n := by
  refine ⟨exampleHammerRow, exampleAlloc, exampleDomains, 2, ?_, ?_, ?_⟩
  · rfl
  · exact exampleRadius
  · exact exampleGuard

theorem noCrossDomainHammer_satisfiable :
    ∃ row : HammerRow, ∃ alloc : Domain → List Frame, ∃ domains : List Domain, ∃ n : Nat,
      row.defence = some (.guardRows n) ∧ row.radius ≤ n ∧
      GuardRowsBetweenAussage row.mapping alloc domains n ∧
      (∃ d ∈ domains, ∃ e ∈ domains, d ≠ e ∧
        ∃ a ∈ alloc d, ∃ b ∈ alloc e, True) ∧
      NoCrossDomainHammerAussage row alloc domains := by
  refine ⟨exampleHammerRow, exampleAlloc, exampleDomains, 2, rfl, exampleRadius, exampleGuard,
    ?_, ?_⟩
  · refine ⟨0, ?_, 1, ?_, ?_, 0, ?_, 5, ?_, True.intro⟩
    · simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        reduceCtorEq, false_or, true_or, or_false]
    · simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        reduceCtorEq, false_or, true_or, or_false]
    · intro h
      cases h
    · simp only [exampleAlloc, List.mem_singleton, reduceCtorEq]
    · simp only [exampleAlloc, List.mem_singleton, reduceCtorEq]
  · exact noCrossDomainHammer exampleHammerRow exampleAlloc exampleDomains 2 rfl exampleRadius
      exampleGuard

theorem noCrossDomainHammer_nonTrivial :
    ∃ row : HammerRow, ∃ alloc : Domain → List Frame, ∃ domains : List Domain, ∃ n : Nat,
      row.defence = some (.guardRows n) ∧ row.radius ≤ n ∧
      ¬ GuardRowsBetweenAussage row.mapping alloc domains n ∧
      ∃ d ∈ domains, ∃ e ∈ domains, d ≠ e ∧
        ∃ a ∈ alloc d, ∃ b ∈ alloc e, HammerReachAussage row a b := by
  refine ⟨exampleHammerRow, closeAlloc, exampleDomains, 2, rfl, exampleRadius, ?_, ?_⟩
  · intro h
    have hd0 : 0 ∈ exampleDomains := by
      simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        reduceCtorEq, false_or, true_or, or_false]
    have hd1 : 1 ∈ exampleDomains := by
      simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        reduceCtorEq, false_or, true_or, or_false]
    have hpair := h 0 hd0 1 hd1
    rcases hpair with h01 | hsep
    · cases h01
    · have ha0 : 0 ∈ closeAlloc 0 := by
        simp only [closeAlloc, List.mem_singleton, reduceCtorEq]
      have hb2 : 2 ∈ closeAlloc 1 := by
        simp only [closeAlloc, List.mem_singleton, reduceCtorEq]
      have hs := hsep 0 ha0 2 hb2
      have hs' : False := by
        simpa only [RowsSeparatedAussage, exampleHammerRow, linearMapping, reduceCtorEq,
          Nat.reduceAdd, Nat.reduceLT, true_implies, false_or] using hs
      exact hs'
  · refine ⟨0, ?_, 1, ?_, ?_, 0, ?_, 2, ?_, ?_⟩
    · simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        reduceCtorEq, false_or, true_or, or_false]
    · simp only [exampleDomains, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
        reduceCtorEq, false_or, true_or, or_false]
    · intro h
      cases h
    · simp only [closeAlloc, List.mem_singleton, reduceCtorEq]
    · simp only [closeAlloc, List.mem_singleton, reduceCtorEq]
    · simp only [HammerReachAussage, exampleHammerRow, linearMapping, Nat.dist,
        Nat.reduceSub, Nat.reduceAdd, Nat.reduceLT, reduceCtorEq, true_and, le_refl]

end Gabbro.Core.Katalog.Rows
