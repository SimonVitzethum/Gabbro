module

public import Core.Trusted.Axiomatic.Thread

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The failure form is inhabited on B too: one allocation covering the whole address word blocks every
    later allocation. -/
theorem Emits.allocFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec)
        { t with cap := fun r => if r = k then noHandle else t.cap r, capLab := fun r => if r = k then joinLabel (t.lab size) t.ctlLab else t.capLab r, pc := t.pc + 1 } := by
  refine ⟨Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0),
    hwZero,
    fun _ => 0, 0, 1,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Emits.allocFail 0 0 0 0 0 (fun _ => none) false ?_
  refine Or.inr ?_
  rintro ⟨base, -, hle, hdisj, -, -⟩
  have h1 := hdisj 0 (2 ^ 64) 0 .live rfl (by decide)
  dsimp only at h1 hle
  omega

/-- The success form is inhabited on B too: in the empty execution the first word admits an allocation. -/
theorem Emits.allocS_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base gen owner : Nat),
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout)
        (({ t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r, capLab := fun r => if r = k then joinLabel (t.lab size) t.ctlLab else t.capLab r, pc := t.pc + 1 }).put st 1 (joinLabel (1 <<< 64) t.ctlLab)) := by
  refine ⟨Execution.ofList [] (fun _ => 0),
    hwZero,
    fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, 0, 0, 0, ?_⟩
  refine Emits.allocS 0 0 0 0 0 0 (fun _ => none) false 0 0 0 ?_ ?_ ?_ ?_ ?_ rfl
  · refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
    · intro s c0 d' he
      cases he
    · intro s c0 d' he
      cases he
  · show (0 : Nat) < 1
    omega
  · intro _ h2
    exact absurd h2 (fun hmod => by change (1 : Nat) % 512 = 0 at hmod; omega)
  · show (0 : Nat) + 1 ≤ 2 ^ 64
    omega
  · intro b n h
    cases h

/-- The failure form of the reporting allocation is inhabited on B too: one allocation covering the whole
    address word blocks every later one. -/
theorem Emits.allocSFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec)
        (({ t with cap := fun r => if r = k then noHandle else t.cap r, capLab := fun r => if r = k then joinLabel (t.lab size) t.ctlLab else t.capLab r, pc := t.pc + 1 }).put st 0 (joinLabel (1 <<< 64) t.ctlLab)) := by
  refine ⟨Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0),
    hwZero,
    fun _ => 0, 0, 1,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, ?_⟩
  refine Emits.allocSFail 0 0 0 0 0 0 (fun _ => none) false ?_
  refine Or.inr ?_
  rintro ⟨base, -, hle, hdisj, -, -⟩
  have h1 := hdisj 0 (2 ^ 64) 0 .live rfl (by decide)
  dsimp only at h1 hle
  omega

/-- An allocation claiming size zero fails in B, with the empty handle, rather than creating a cell. -/
theorem Emits.allocFail_zero_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c 0 label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec)
        { t with cap := fun r => if r = k then noHandle else t.cap r, capLab := fun r => if r = k then joinLabel (t.lab size) t.ctlLab else t.capLab r, pc := t.pc + 1 } ∧
      t.reg size = 0 := by
  refine ⟨Execution.ofList [] (fun _ => 0), hwZero, fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 0 },
    0, 0, 0, 0, 0, fun _ => none, false, ?_, rfl⟩
  exact Emits.allocFail 0 0 0 0 0 (fun _ => none) false (Or.inl rfl)

/-- The forced exit is inhabited on B too: after a spawn in the execution the victim holds no lock and no ticket. -/
theorem Emits.preempt_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (r : Reg),
      Emits x hw dur c i t (.preempt r) (.preempt c (t.reg r) (x.heldList (t.reg r) i))
        (t.put r (distinct (x.heldList (t.reg r) i)).length (joinLabel (1 <<< 64) t.ctlLab)).next := by
  refine ⟨Execution.ofList [.spawn 0 1 0] (fun _ => 0), hwZero, fun _ => 0, 0, 1,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, ?_⟩
  refine Emits.preempt 0 (by decide) (Or.inr ⟨0, 0, 0, rfl, by omega, fun k hk1 hk2 _ => by omega⟩)
    (fun e he hEnd => by
      have he0 : e = 0 := by omega
      subst he0
      have e0 : (Execution.ofList [Ev.spawn 0 1 0] (fun _ => 0)).event 0 =
          some (.spawn 0 1 0) := rfl
      rcases hEnd with h | h
      · rw [e0] at h
        cases h
      · obtain ⟨c0, hs, hsp⟩ := h
        rw [e0] at hsp
        cases hsp)
    ⟨fun l rk hl => ?_, fun l => rfl⟩
  change (none : Option (Ctx × Nat)) = some (1, rk) at hl
  cases hl

/-- The page allocation is inhabited on B: in the empty execution, on hardware with 512 words per page, one page at
    base zero admits it, and the cell it creates is not empty. -/
theorem Emits.allocP_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t t' : TCtl) (k st pages : Reg)
      (label purpose base gen owner : Nat),
      Emits x hw dur c i t (.allocP k st pages label purpose)
        (.alloc c base (t.reg pages * hw.pageWords) gen owner label ((cellKindOf 0).withExec false) purpose
          (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords))) t' ∧
      0 < t.reg pages * hw.pageWords := by
  have hx : ({ TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 } : TCtl).reg 0 *
      hwZero.pageWords = 512 := rfl
  refine ⟨Execution.ofList [] (fun _ => 0), hwZero, fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, _,
    0, 0, 0, 0, 0, 0, 0, 0, Emits.allocP 0 0 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ rfl, ?_⟩
  · refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
    · intro s c0 d' he
      cases he
    · intro s c0 d' he
      cases he
  · show (0 : Nat) < 1
    omega
  · exact Nat.zero_mod _
  · rw [hx]
    omega
  · intro b n h
    cases h
  · rw [hx]
    omega

/-- The failure form of the page allocation is inhabited on B: one allocation covering the whole address word blocks
    every page. -/
theorem Emits.allocPFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t t' : TCtl) (k st pages : Reg)
      (label purpose : Nat),
      Emits x hw dur c i t (.allocP k st pages label purpose)
        (.allocFail c (t.reg pages * hw.pageWords) label ((cellKindOf 0).withExec false) purpose
          (dur (.allocP k st pages label purpose)) (rawLayout (t.reg pages * hw.pageWords)) false) t' := by
  have hx : ({ TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 } : TCtl).reg 0 *
      hwZero.pageWords = 512 := rfl
  refine ⟨Execution.ofList [.alloc 0 0 (2 ^ 64) 0 0 0 .data 0 0 (fun _ => none)] (fun _ => 0), hwZero,
    fun _ => 0, 0, 1, { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, _,
    0, 0, 0, 0, 0, Emits.allocPFail 0 0 0 0 0 (Or.inr ?_)⟩
  rintro ⟨base, -, hle, hdisj, -, -⟩
  have h1 := hdisj 0 (2 ^ 64) 0 .live rfl (by decide)
  rw [hx] at h1 hle
  dsimp only at h1
  omega

end Gabbro.Core.Axiomatic
