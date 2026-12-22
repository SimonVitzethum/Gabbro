module

public import Core.Trusted.Properties
public import Core.Trusted.Code
public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Axiomatic.Thread

@[expose] public section

namespace Gabbro.Core.Ref

/-!
  After `protect`, the protected handle is read-only in the register as in the held list
  (`Ctl.protectNext` in A, `TCtl.protectNext` in B): a read through it is memory-safe, a
  write through it is not. On A the transition itself (`Exec.protect` on a concrete
  control with the writable handle in two registers, and the read-only corner: protecting
  a register that already holds the read-only copy steps a writable sibling copy of the
  same cell to read-only too) and both directions after it are realized below; on B the
  access component of `SpatialAccess` is stated as a component
  pair and realized on the concrete executions `typedWitnessCreator` (free clause) and
  `typedWitnessProtect` (access clauses after a protect event).
-/

/-- The live cell of the protect pair, at base `0` with generation `0`. -/
def protectCell : Cell where
  size := 1
  owner := 0
  gen := 0
  label := 0
  kind := Kind.data
  purpose := 0
  state := CellState.live
  layout := fun _ => some (0, 1)
  exec := false

/-- The read-only handle of the protect pair, held by context `1`. -/
def protectCap : Cap where
  loc := 0
  gen := 0
  write := false

/-- The state after the protect: the cell is live, the read-only copy is held. -/
def protectState : State :=
  { (State.empty fun _ => 0) with
    cells := upd (fun _ => none) 0 (some protectCell)
    held := upd (fun _ => []) 1 [protectCap] }

/-- A read event at the cell word. -/
def protectReadEv : Event where
  ctx := 1
  kind := AccessKind.read
  loc := 0
  order := Order.sc
  value := 0
  rf := none
  width := 1
  ty := 0

/-- A write event at the cell word. -/
def protectWriteEv : Event where
  ctx := 1
  kind := AccessKind.write
  loc := 0
  order := Order.sc
  value := 0
  rf := none
  width := 1
  ty := 0

theorem protectState_usable : Usable protectState 1 protectCap :=
  ⟨List.mem_cons_self, protectCell, rfl, rfl, rfl⟩

/-- After the protect, a read through the read-only register handle is memory-safe in A. -/
theorem protectState_read_memorySafeAt :
    memorySafeAt protectState (.access 1 protectCap protectReadEv none 0) := by
  refine ⟨protectState_usable, Nat.one_le_pow 64 2 (by omega), protectCell, rfl, Nat.le_refl _,
    Nat.zero_lt_one, ?_, rfl, ?_, Nat.le_refl _, ?_⟩
  · intro h
    cases h
  · intro h
    cases h
  · intro vp ps sz hm
    cases hm

/-- After the protect, a write through the read-only register handle is not memory-safe in A. -/
theorem protectState_write_not_memorySafeAt :
    ¬ memorySafeAt protectState (.access 1 protectCap protectWriteEv none 0) := by
  rintro ⟨-, -, -, -, -, -, hw, -, -, -, -⟩
  have h1 := hw rfl
  cases h1

/-- An erase by the read-only creator is still not memory-safe in A: an erase
    keeps the write right. -/
theorem protectState_erase_not_memorySafeAt :
    ¬ memorySafeAt protectState (.erase 1 protectCap) := by
  rintro ⟨-, hw⟩
  cases hw

/-- The writable handle before the protect. -/
def protectCapW : Cap where
  loc := 0
  gen := 0
  write := true

/-- The state before the protect: the cell is live, the writable handle is held. -/
def protectBeforeState : State :=
  { (State.empty fun _ => 0) with
    cells := upd (fun _ => none) 0 (some protectCell)
    held := upd (fun _ => []) 1 [protectCapW] }

/-- A control holding the writable handle in registers `1` and `2`. -/
def protectCtl : Ctl where
  pc := 0
  reg := fun _ => 0
  cap := upd (upd (fun _ => noCap) 1 protectCapW) 2 protectCapW
  msg := fun _ => none
  lab := fun _ => 0
  rel := fun _ => false

/-- The protect transition itself: `Exec.protect 1` on `protectCtl` steps both register
    copies to the read-only handle, and at the successor state a read through register
    `1` is memory-safe while a write is not. -/
theorem protect_transition {hw : Hw} :
    ∃ l', Exec hw protectBeforeState 1 protectCtl 0 [] (.protect 1)
        (some (.protect 1 protectCapW 0)) l' ∧
      l'.cap 1 = protectCap ∧ l'.cap 2 = protectCap ∧
      memorySafeAt (Step.apply protectBeforeState (.protect 1 protectCapW 0))
        (.access 1 (l'.cap 1) protectReadEv none 0) ∧
      ¬ memorySafeAt (Step.apply protectBeforeState (.protect 1 protectCapW 0))
        (.access 1 (l'.cap 1) protectWriteEv none 0) :=
  ⟨protectCtl.protectNext 1,
    Exec.protect (hw := hw) (s := protectBeforeState) (c := 1) (l := protectCtl) (d := 0)
      (tl := []) 1, rfl, rfl, protectState_read_memorySafeAt,
    protectState_write_not_memorySafeAt⟩

/-- A control holding the writable handle in register `1` and its read-only copy in
    register `2`. -/
def protectCtlRO : Ctl where
  pc := 0
  reg := fun _ => 0
  cap := upd (upd (fun _ => noCap) 1 protectCapW) 2 protectCap
  msg := fun _ => none
  lab := fun _ => 0
  rel := fun _ => false

/-- The read-only corner on A: protecting register `2`, which already holds the read-only
    copy, steps the writable sibling copy of the same cell in register `1` to read-only
    too, and at the successor state a read through register `1` is memory-safe while a
    write is not. -/
theorem protectRO_transition {hw : Hw} :
    ∃ l', Exec hw protectBeforeState 1 protectCtlRO 0 [] (.protect 2)
        (some (.protect 1 protectCap 0)) l' ∧
      l'.cap 1 = protectCap ∧ l'.cap 2 = protectCap ∧
      memorySafeAt (Step.apply protectBeforeState (.protect 1 protectCap 0))
        (.access 1 (l'.cap 1) protectReadEv none 0) ∧
      ¬ memorySafeAt (Step.apply protectBeforeState (.protect 1 protectCap 0))
        (.access 1 (l'.cap 1) protectWriteEv none 0) :=
  ⟨protectCtlRO.protectNext 2,
    Exec.protect (hw := hw) (s := protectBeforeState) (c := 1) (l := protectCtlRO) (d := 0)
      (tl := []) 2, rfl, rfl, protectState_read_memorySafeAt,
    protectState_write_not_memorySafeAt⟩

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- After the protect, a read through the read-only handle satisfies the access
    component of B's spatial safety. -/
theorem spatialAccess_read_component {x : Execution} {i : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat} (hw : e.kind.writes = false) (hloc : e.loc < 2 ^ 64)
    (hcr : ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) :
    (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
        (e.kind.writes = true → kind ≠ .code) :=
  ⟨(fun h1 => by rw [hw] at h1; cases h1), hloc, hcr⟩

/-- After the protect, a write through the read-only handle does not satisfy the access
    component of B's spatial safety. -/
theorem not_spatialAccess_write_component {x : Execution} {i : Nat} {h : Handle} {e : Event}
    (hwr : h.write = false) (hw : e.kind.writes = true) :
    ¬ ((e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
        (e.kind.writes = true → kind ≠ .code)) := by
  rintro ⟨hc, -, -⟩
  have h1 := hc hw
  rw [hwr] at h1
  cases h1

/-- The creator-witness execution: allocation by context `1`, then its free
    through the read-only handle. -/
def typedWitnessCreator : Execution :=
  Execution.ofList [.alloc 1 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .free 1 ⟨0, 0, false⟩ 0 0] (fun _ => 0) none

/-- The before-witness execution: the free precedes the allocation. -/
def typedWitnessBefore : Execution :=
  Execution.ofList [.free 1 ⟨0, 0, false⟩ 0 0,
    .alloc 1 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0] (fun _ => 0) none

/-- The non-creator-witness execution: allocation by context `2`, free by `1`. -/
def typedWitnessOther : Execution :=
  Execution.ofList [.alloc 2 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .free 1 ⟨0, 0, false⟩ 0 0] (fun _ => 0) none

/-- Happens-before in an event-list execution goes forward in the index: program order
    and the canonical hand-over do by definition, and every synchronisation clause carries
    its index bound. -/
theorem typedWitness_hb_forward {evs : List Ev} {dom0 : Ctx → Nat} :
    ∀ i j, Hb (Execution.ofList evs dom0 none) i j → i < j := by
  intro i j h
  induction h with
  | po h => exact h.1
  | sw h =>
    rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hij⟩ | h | ⟨_, _, _, _, hij, _, _, _, _⟩ |
      ⟨_, _, _, _, _, hij⟩ | ⟨hij, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ | ⟨_, _, _, hpdr, _⟩ | ⟨_, _, _, _, _, hpdr⟩ |
      ⟨_, _, _, _, _, _, _, _, hij, _⟩
    · exact hij
    · exact h.1
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hij
    · exact hpdr.2.2.2.1
    · exact hpdr.2.2.2.1
    · exact hij
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- On the creator witness, the free clause of `Typed` holds: that allocation happens
    before the free in happens-before, no crash lies between, and every end of the cell
    is at or after the free. -/
theorem typedFree_creator_witness :
    ∀ i c h d shp, typedWitnessCreator.event i = some (.free c h d shp) →
      h.write = true ∨ ∃ a size owner label kind purpose dur ly shp,
        typedWitnessCreator.event a =
          some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧
        Hb typedWitnessCreator a i ∧ ¬ typedWitnessCreator.CrashBetween a i ∧
        (∀ f, typedWitnessCreator.Ends f h.base h.gen → f = i ∨ Hb typedWitnessCreator i f) := by
  intro i c h d shp he
  have he0 : typedWitnessCreator.event 0 =
      some (.alloc 1 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
  have he1 : typedWitnessCreator.event 1 = some (.free 1 ⟨0, 0, false⟩ 0 0) := rfl
  have hen : ∀ k, 2 ≤ k → typedWitnessCreator.event k = none := by
    intro k hk
    show ([.alloc 1 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
      .free 1 ⟨0, 0, false⟩ 0 0] : List Ev)[k]? = none
    rw [List.getElem?_eq_none_iff]
    exact hk
  cases i with
  | zero =>
    rw [he0] at he
    cases he
  | succ i =>
    cases i with
    | zero =>
      rw [he1] at he
      cases he
      refine Or.inr ⟨0, 1, 0, 0, .data, 0, 0, (fun _ => some (0, 1)), 0, he0, ?_, ?_, ?_⟩
      · exact Hb.po ⟨by omega, .alloc 1 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
          .free 1 ⟨0, 0, false⟩ 0 0, he0, he1, rfl, rfl, rfl⟩
      · rintro ⟨k, hk, -, -⟩
        cases k with
        | zero =>
          rw [he0] at hk
          rcases hk with hk | hk <;> cases hk
        | succ k =>
          cases k with
          | zero =>
            rw [he1] at hk
            rcases hk with hk | hk <;> cases hk
          | succ k =>
            rw [hen (k + 1 + 1) (by omega)] at hk
            rcases hk with hk | hk <;> cases hk
      · intro f hf
        rcases hf with ⟨c', h', d', shp', hev, -, -⟩ | ⟨c', h', _shp, hev, -, -⟩ | ⟨c', h', _shp, hev, -, -⟩
        all_goals
          cases f with
          | zero =>
            rw [he0] at hev
            cases hev
          | succ f =>
            cases f with
            | zero => exact Or.inl rfl
            | succ f =>
              rw [hen (f + 1 + 1) (by omega)] at hev
              cases hev
    | succ i =>
      rw [hen (i + 1 + 1) (by omega)] at he
      cases he

/-- On the before-witness, the free clause of `Typed` fails: no allocation
    precedes the free. -/
theorem not_typedFree_before_alloc :
    ¬ ∀ i c h d shp, typedWitnessBefore.event i = some (.free c h d shp) →
      h.write = true ∨ ∃ a size owner label kind purpose dur ly shp,
        typedWitnessBefore.event a =
          some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧
        Hb typedWitnessBefore a i ∧ ¬ typedWitnessBefore.CrashBetween a i ∧
        (∀ f, typedWitnessBefore.Ends f h.base h.gen → f = i ∨ Hb typedWitnessBefore i f) := by
  intro hall
  have h1 := hall 0 1 ⟨0, 0, false⟩ 0 0 rfl
  rcases h1 with hw | ⟨a, -, -, -, -, -, -, -, -, -, hb, -, -⟩
  · cases hw
  · have hlt : a < 0 := typedWitness_hb_forward a 0 hb
    omega

/-- On the non-creator witness, the free clause of `Typed` fails: the only
    allocation before the free is by another context. -/
theorem not_typedFree_noncreator :
    ¬ ∀ i c h d shp, typedWitnessOther.event i = some (.free c h d shp) →
      h.write = true ∨ ∃ a size owner label kind purpose dur ly shp,
        typedWitnessOther.event a =
          some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧
        Hb typedWitnessOther a i ∧ ¬ typedWitnessOther.CrashBetween a i ∧
        (∀ f, typedWitnessOther.Ends f h.base h.gen → f = i ∨ Hb typedWitnessOther i f) := by
  intro hall
  have h1 := hall 1 1 ⟨0, 0, false⟩ 0 0 rfl
  rcases h1 with hw | ⟨a, s1, s2, s3, s4, s5, s6, s7, s8, hev2, hb, -, -⟩
  · cases hw
  · have ha0 : a = 0 := by
      have hlt : a < 1 := typedWitness_hb_forward a 1 hb
      omega
    rw [ha0] at hev2
    have he0 : typedWitnessOther.event 0 =
        some (.alloc 2 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl
    rw [he0] at hev2
    simp only [Option.some.injEq, Ev.alloc.injEq] at hev2
    obtain ⟨h21, -⟩ := hev2
    exact absurd h21 (by decide)

/-- The execution with allocation, protect, then read and write accesses through the
    read-only handle. -/
def typedWitnessProtect : Execution :=
  Execution.ofList [.alloc 1 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .protect 1 ⟨0, 0, true⟩ 0, .access ⟨0, 0, false⟩ protectReadEv none 0,
    .access ⟨0, 0, false⟩ protectWriteEv none 0] (fun _ => 0) none

/-- A B control holding the writable handle in registers `1` and `2`. -/
def protectTCtl : TCtl where
  pc := 0
  reg := fun _ => 0
  cap := upd (upd (fun _ => noHandle) 1 ⟨0, 0, true⟩) 2 ⟨0, 0, true⟩
  msg := fun _ => none
  lab := fun _ => 0
  rel := fun _ => false
  owed := none

/-- The protect transition on B: `Emits.protect 1` steps both register copies to the
    read-only handle. -/
theorem emits_protect_transition {hw : Hw} {dur : Instr → Nat} :
    ∃ t', Emits typedWitnessProtect hw dur 1 1 protectTCtl (.protect 1)
        (.protect 1 ⟨0, 0, true⟩ 0) t' ∧ t'.cap 1 = ⟨0, 0, false⟩ ∧
      t'.cap 2 = ⟨0, 0, false⟩ :=
  ⟨protectTCtl.protectNext 1, Emits.protect 1, rfl, rfl⟩

/-- A B control holding the writable handle in register `1` and its read-only copy in
    register `2`. -/
def protectTCtlRO : TCtl where
  pc := 0
  reg := fun _ => 0
  cap := upd (upd (fun _ => noHandle) 1 ⟨0, 0, true⟩) 2 ⟨0, 0, false⟩
  msg := fun _ => none
  lab := fun _ => 0
  rel := fun _ => false
  owed := none

/-- The read-only corner on B: protecting register `2`, which already holds the read-only
    copy, steps the writable sibling copy of the same cell in register `1` to read-only
    too. -/
theorem emits_protectRO_transition {hw : Hw} {dur : Instr → Nat} :
    ∃ t', Emits typedWitnessProtect hw dur 1 1 protectTCtlRO (.protect 2)
        (.protect 1 ⟨0, 0, false⟩ 0) t' ∧ t'.cap 1 = ⟨0, 0, false⟩ ∧
      t'.cap 2 = ⟨0, 0, false⟩ :=
  ⟨protectTCtlRO.protectNext 2, Emits.protect 2, rfl, rfl⟩

/-- After the protect, the read access on the witness satisfies the access component
    of `SpatialAccess`. -/
theorem typedWitnessProtect_read :
    (protectReadEv.kind.writes = true → (⟨0, 0, false⟩ : Handle).write = true) ∧
      protectReadEv.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose,
        typedWitnessProtect.Created n (⟨0, 0, false⟩ : Handle).base size (⟨0, 0, false⟩ : Handle).gen
          owner label kind purpose ∧
        (⟨0, 0, false⟩ : Handle).base ≤ protectReadEv.loc ∧
        protectReadEv.loc < (⟨0, 0, false⟩ : Handle).base + size ∧ n < 2 ∧
        (⟨0, 0, false⟩ : Handle).base + size ≤ 2 ^ 64 ∧
        (protectReadEv.kind.writes = true → kind ≠ .code) :=
  ⟨(fun h1 => by cases h1), Nat.one_le_pow 64 2 (by omega),
    ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨1, 0, (fun _ => some (0, 1)), 0, rfl⟩, Nat.le_refl _,
      Nat.zero_lt_one, by omega, Nat.one_le_pow 64 2 (by omega), fun h1 => by cases h1⟩⟩

/-- After the protect, the write access on the witness does not satisfy the access
    component of `SpatialAccess`. -/
theorem typedWitnessProtect_write_not :
    ¬ ((protectWriteEv.kind.writes = true → (⟨0, 0, false⟩ : Handle).write = true) ∧
      protectWriteEv.loc < 2 ^ 64 ∧
      ∃ n size owner label kind purpose,
        typedWitnessProtect.Created n (⟨0, 0, false⟩ : Handle).base size (⟨0, 0, false⟩ : Handle).gen
          owner label kind purpose ∧
        (⟨0, 0, false⟩ : Handle).base ≤ protectWriteEv.loc ∧
        protectWriteEv.loc < (⟨0, 0, false⟩ : Handle).base + size ∧ n < 3 ∧
        (⟨0, 0, false⟩ : Handle).base + size ≤ 2 ^ 64 ∧
        (protectWriteEv.kind.writes = true → kind ≠ .code)) := by
  rintro ⟨hc, -, -⟩
  have h1 := hc rfl
  cases h1

end Gabbro.Core.Axiomatic
