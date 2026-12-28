module

public import Core.Trusted.Axiomatic.Thread

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The failure form is inhabited on B too: the provider may refuse an allocation. -/
theorem Emits.allocFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k size : Reg)
      (label kind purpose owner : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        { t with cap := fun r => if r = k then noHandle else t.cap r,
                 capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else
                   t.capLab r, pc := t.pc + 1 } := by
  refine ⟨Execution.ofList [] (fun _ => 0),
    hwZero,
    fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, Emits.allocFail 0 0 0 0 0 (fun _ => none) false 0 ?_ nofun⟩
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s c0 d' _shp he
    cases he
  · intro s c0 d' he
    cases he

/-- Both outcomes of a start are inhabited on B too, from the same control. -/
theorem Emits.spawn_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t t₁ t₀ : TCtl) (st r : Reg) (d : Nat),
      Emits x hw dur c i t (.spawn st r d) (.spawn c (t.reg r) d) t₁ ∧ t₁.reg st = 1 ∧
      Emits x hw dur c i t (.spawn st r d) (.spawnFail c (t.reg r) d) t₀ ∧ t₀.reg st = 0 :=
  ⟨Execution.ofList [] (fun _ => 0), hwZero, fun _ => 0, 0, 0,
    TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0, _, _, 0, 1, 0, .spawn 0 1 0, rfl, .spawnFail 0 1 0, rfl⟩

/-- The success form is inhabited on B too: in the empty execution the first word admits an allocation. -/
theorem Emits.allocS_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st size : Reg)
      (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base gen owner : Nat),
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout
          (joinLabel (t.lab size) t.ctlLab))
        (({ t with cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
                   capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else
                     t.capLab r, pc := t.pc + 1 }).put st 1 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw
                     i))) := by
  refine ⟨Execution.ofList [] (fun _ => 0),
    hwZero,
    fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, 0, 0, 0, ?_⟩
  refine Emits.allocS 0 0 0 0 0 0 (fun _ => none) false 0 0 0 ?_ ?_ ?_ ?_ ?_ nofun rfl
  · refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
    · intro s c0 d' _shp he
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

/-- The failure form of the reporting allocation is inhabited on B too: the provider may refuse it. -/
theorem Emits.allocSFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st size : Reg)
      (label kind purpose owner : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
        (.allocFail c (t.reg size) label ((cellKindOf kind).withExec exec) purpose
          (dur (.allocS k st size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        (({ t with cap := fun r => if r = k then noHandle else t.cap r,
                   capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else
                     t.capLab r, pc := t.pc + 1 }).put st 0 (joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw
                     i))) := by
  refine ⟨Execution.ofList [] (fun _ => 0),
    hwZero,
    fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, 0, fun _ => none, false, Emits.allocSFail 0 0 0 0 0 0 (fun _ => none) false 0 ?_ nofun⟩
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s c0 d' _shp he
    cases he
  · intro s c0 d' he
    cases he

/-- An allocation claiming size zero fails in B, with the empty handle, rather than creating a cell. -/
theorem Emits.allocFail_zero_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k size : Reg)
      (label kind purpose owner : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Emits x hw dur c i t (.alloc k size label kind purpose layout exec)
        (.allocFail c 0 label ((cellKindOf kind).withExec exec) purpose
          (dur (.alloc k size label kind purpose layout exec)) layout exec owner
          (joinLabel (t.lab size) t.ctlLab))
        { t with cap := fun r => if r = k then noHandle else t.cap r,
                 capLab := fun r => if r = k then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else
                   t.capLab r, pc := t.pc + 1 } ∧
      t.reg size = 0 := by
  refine ⟨Execution.ofList [] (fun _ => 0), hwZero, fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 0 },
    0, 0, 0, 0, 0, 0, fun _ => none, false, ?_, rfl⟩
  refine Emits.allocFail 0 0 0 0 0 (fun _ => none) false 0 ?_ nofun
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s c0 d' _shp he
    cases he
  · intro s c0 d' he
    cases he

/-- The forced exit is inhabited on B too: after a spawn in the execution the victim holds no lock and no ticket. -/
theorem Emits.preempt_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (r : Reg),
      Emits x hw dur c i t (.preempt r) (.preempt c (t.reg r) (x.heldList (t.reg r) i)
        (joinLabel (joinLabel ((x.heldList (t.reg r) i).foldl
          (fun a h => joinLabel a (x.createdLabelAt h i)) 0) (t.lab r)) t.ctlLab))
        (t.put r (distinct (x.heldList (t.reg r) i)).length (joinLabel (joinLabel (joinLabel (hw.domLevel (x.domainAtDet c i)) (x.shapeAt i)) (joinLabel
          ((x.heldList (t.reg r) i).foldl (fun a h => joinLabel a (x.createdLabelAt h i)) 0) (t.lab r))) t.ctlLab)).next := by
  refine ⟨Execution.ofList [.spawn 0 1 0] (fun _ => 0), hwZero, fun _ => 0, 0, 1,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, ?_⟩
  refine Emits.preempt 0 (by decide) (Or.inr ⟨0, 0, 0, rfl, by omega, fun k hk1 hk2 => ⟨fun _ => by omega, fun _ => by omega⟩⟩)
    (fun e he hEnd => by
      have he0 : e = 0 := by omega
      subst he0
      have e0 : (Execution.ofList [Ev.spawn 0 1 0] (fun _ => 0)).event 0 =
          some (.spawn 0 1 0) := rfl
      rcases hEnd with ⟨_shp, h⟩ | ⟨c0, hs, _shp, h⟩
      · rw [e0] at h
        cases h
      · rw [e0] at h
        cases h)
    ⟨fun l rk hl => ?_, fun l => rfl⟩
  change (none : Option (Ctx × Nat)) = some (1, rk) at hl
  cases hl

/-- The page allocation is inhabited on B: in the empty execution, on hardware with 512 words per page, one page at
    base zero admits it, and the cell it creates is not empty. -/
theorem Emits.allocP_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st pages : Reg)
      (label base gen owner : Nat) (use : PageUse),
      Emits x hw dur c i t (.allocP k st pages label use)
        (.alloc c base (t.reg pages * hw.pageWords) gen owner label ((cellKindOf use.kind).withExec false) use.purpose
          (dur (.allocP k st pages label use)) (rawLayout (t.reg pages * hw.pageWords))
          (joinLabel (t.lab pages) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then ⟨base, gen, true⟩ else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 1
          (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i))) ∧
      0 < t.reg pages * hw.pageWords := by
  have hx : ({ TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 } : TCtl).reg 0 *
      hwZero.pageWords = 512 := rfl
  refine ⟨Execution.ofList [] (fun _ => 0), hwZero, fun _ => 0, 0, 0,
    { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, 0, 0, Emits.allocP 0 0 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ nofun rfl, ?_⟩
  · refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
    · intro s c0 d' _shp he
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

/-- The failure form of the page allocation is inhabited on B: the provider may refuse it. -/
theorem Emits.allocPFail_erfuellbar :
    ∃ (x : Execution) (hw : Hw) (dur : Instr → Nat) (c i : Nat) (t : TCtl) (k st pages : Reg)
      (label owner : Nat) (use : PageUse),
      Emits x hw dur c i t (.allocP k st pages label use)
        (.allocFail c (t.reg pages * hw.pageWords) label ((cellKindOf use.kind).withExec false) use.purpose
          (dur (.allocP k st pages label use)) (rawLayout (t.reg pages * hw.pageWords)) false owner
          (joinLabel (t.lab pages) t.ctlLab))
        (({ t with
          cap := fun r => if r = k then noHandle else t.cap r,
          capLab := fun r => if r = k then joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i) else t.capLab r,
          pc := t.pc + 1 }).put st 0
          (joinLabel (joinLabel (t.lab pages) t.ctlLab) (x.shapeAt i))) := by
  refine ⟨Execution.ofList [] (fun _ => 0), hwZero,
    fun _ => 0, 0, 0, { TCtl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 },
    0, 0, 0, 0, 0, 0, Emits.allocPFail 0 0 0 0 0 0 ?_⟩
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s c0 d' _shp he
    cases he
  · intro s c0 d' he
    cases he

/-- Counterprobe on B: under empty open control, a size of label `0` and an empty memory shape before the event, a
    successful reporting allocation writes its status register with label `0`. -/
theorem Emits.allocS_lab_status_zero {x : Execution} {hw : Hw} {dur : Instr → Nat} {c i : Nat} {t t' : TCtl}
    {k st size : Reg} {label kind purpose base gen owner : Nat}
    {layout : Nat → Option (Nat × Nat)} {exec : Bool}
    (hctl : t.ctlLab = 0) (hlab : t.lab size = 0) (hshape : x.roomAt hw i = 0)
    (h : Emits x hw dur c i t (.allocS k st size label kind purpose layout exec)
      (.alloc c base (t.reg size) gen owner label ((cellKindOf kind).withExec exec) purpose
        (dur (.allocS k st size label kind purpose layout exec)) layout
        (joinLabel (t.lab size) t.ctlLab)) t') :
    t'.lab st = 0 := by
  cases h
  show (if st = st then joinLabel (joinLabel (t.lab size) t.ctlLab) (x.roomAt hw i) else t.lab st) = 0
  rw [if_pos rfl, hctl, hlab, hshape]
  rfl

theorem Execution.roomAt_none {hw : Hw} (h : hw.pool = none) (x : Execution) (i : Nat) :
    x.roomAt hw i = x.shapeAt i := by
  rw [Execution.roomAt, h]
  rfl

end Gabbro.Core.Axiomatic
