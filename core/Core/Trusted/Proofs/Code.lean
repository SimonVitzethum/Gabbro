module

public import Core.Trusted.Code

@[expose] public section

namespace Gabbro.Core.Ref

/-- The failure form is inhabited: one cell covering the whole address word admits no further allocation. -/
theorem Exec.allocFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec)) ((l.withCap k noCap).withCapLab k (joinLabel (l.lab size) l.ctlLab)) := by
  refine ⟨hwZero,
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Exec.allocFail 0 0 0 0 0 (fun _ => none) false ?_
  refine Or.inr ?_
  rintro ⟨base, -, hdisj, -, hle, -⟩
  have h1 := hdisj 0 ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ rfl (by decide)
  have h1' : 2 ^ 64 ≤ base ∨ base + 1 ≤ 0 := h1
  have hle' : base + 1 ≤ 2 ^ 64 := hle
  omega

/-- The success form is inhabited: in an empty address space the first word admits an allocation. -/
theorem Exec.allocS_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat),
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k (joinLabel (l.lab size) l.ctlLab)).set st 1 (joinLabel (1 <<< 64) l.ctlLab)) := by
  refine ⟨hwZero,
    State.empty (fun _ => 0) none,
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, 0, fun _ => none, false, 0, ?_⟩
  refine Exec.allocS 0 0 0 0 0 0 (fun _ => none) false 0 ?_ ?_ ?_ ?_ ?_ ?_
  · show (0 : Nat) < 1
    omega
  · intro _ h2
    exact absurd h2 (fun hmod => by change (1 : Nat) % 512 = 0 at hmod; omega)
  · intro b cell hcell _
    cases hcell
  · intro cell hcell
    cases hcell
  · show (0 : Nat) + 1 ≤ 2 ^ 64
    omega
  · intro b n h
    cases h

/-- The failure form of the reporting allocation is inhabited: one cell covering the whole address word
    admits no further allocation. -/
theorem Exec.allocSFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec))
        (((l.withCap k noCap).withCapLab k (joinLabel (l.lab size) l.ctlLab)).set st 0 (joinLabel (1 <<< 64) l.ctlLab)) := by
  refine ⟨hwZero,
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Exec.allocSFail 0 0 0 0 0 0 (fun _ => none) false ?_
  refine Or.inr ?_
  rintro ⟨base, -, hdisj, -, hle, -⟩
  have h1 := hdisj 0 ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ rfl (by decide)
  have h1' : 2 ^ 64 ≤ base ∨ base + 1 ≤ 0 := h1
  have hle' : base + 1 ≤ 2 ^ 64 := hle
  omega

/-- An allocation claiming size zero fails in A, with the empty handle, rather than creating a cell. -/
theorem Exec.allocFail_zero_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFail c 0 label (kindOf kind) purpose d layout exec)) ((l.withCap k noCap).withCapLab k (joinLabel (l.lab size) l.ctlLab)) ∧
      l.reg size = 0 := by
  refine ⟨hwZero, State.empty (fun _ => 0) none, 0,
    { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 0 }, 0, [],
    0, 0, 0, 0, 0, fun _ => none, false, ?_, rfl⟩
  exact Exec.allocFail 0 0 0 0 0 (fun _ => none) false (Or.inl rfl)

/-- The forced exit is inhabited: in the empty state the victim holds no lock and no ticket. -/
theorem Exec.preempt_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (r : Reg),
      Exec hw s c l d tl (.preempt r) (some (.preempt c (l.reg r)))
        (l.set r (distinct (s.held (l.reg r))).length (joinLabel (1 <<< 64) l.ctlLab)).next := by
  refine ⟨hwZero, { State.empty (fun _ => 0) none with started := fun _ => true }, 0,
    { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [], 0, ?_⟩
  refine Exec.preempt 0 ⟨by decide, rfl, rfl, fun l rk hl => ?_, fun l => rfl⟩
  change (none : Option (Ctx × Nat)) = some (1, rk) at hl
  cases hl

/-- The page allocation is inhabited: in an empty address space, on hardware with 512 words per page, one page at
    base zero admits it, and the cell it creates is not empty. -/
theorem Exec.allocP_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l l' : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st pages : Reg)
      (label purpose base : Nat),
      Exec hw s c l d tl (.allocP k st pages label purpose)
        (some (.alloc c base (l.reg pages * hw.pageWords) label .data purpose d
          (rawLayout (l.reg pages * hw.pageWords)) false)) l' ∧ 0 < l.reg pages * hw.pageWords := by
  have hx : ({ Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 } : Ctl).reg 0 *
      hwZero.pageWords = 512 := rfl
  refine ⟨hwZero, State.empty (fun _ => 0) none, 0,
    { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, _, 0, [],
    0, 0, 0, 0, 0, 0, Exec.allocP 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · show (0 : Nat) < 1
    omega
  · exact Nat.zero_mod _
  · intro b cell hcell _
    cases hcell
  · intro cell hcell
    cases hcell
  · rw [hx]
    omega
  · intro b n h
    cases h
  · rw [hx]
    omega

/-- The failure form of the page allocation is inhabited: one cell covering the whole address word admits no page. -/
theorem Exec.allocPFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l l' : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st pages : Reg)
      (label purpose : Nat),
      Exec hw s c l d tl (.allocP k st pages label purpose)
        (some (.allocFail c (l.reg pages * hw.pageWords) label .data purpose d
          (rawLayout (l.reg pages * hw.pageWords)) false)) l' := by
  have hx : ({ Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 } : Ctl).reg 0 *
      hwZero.pageWords = 512 := rfl
  refine ⟨hwZero,
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, _, 0, [],
    0, 0, 0, 0, 0, Exec.allocPFail 0 0 0 0 0 (Or.inr ?_)⟩
  rintro ⟨base, -, hdisj, -, hle, -⟩
  have h1 := hdisj 0 ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ rfl (by decide)
  rw [hx] at h1 hle
  have h1' : 2 ^ 64 ≤ base ∨ base + 512 ≤ 0 := h1
  omega

end Gabbro.Core.Ref
