module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient

@[expose] public section

namespace Gabbro.Core.Ref

/-- The failure form is inhabited: the provider may refuse an allocation. -/
theorem Exec.allocFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec (s.dom c)
          (joinLabel (l.lab size) l.ctlLab))) ((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)) := by
  refine ⟨hwZero,
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, fun _ => none, false, Exec.allocFail 0 0 0 0 0 (fun _ => none) false nofun⟩

/-- Both outcomes of a start are inhabited, from the same state: the environment decides between them. -/
theorem Exec.spawn_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l l₁ l₀ : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (st r : Reg) (dom : Nat),
      Exec hw s c l d tl (.spawn st r dom) (some (.spawn c (l.reg r) dom)) l₁ ∧ l₁.reg st = 1 ∧
      Exec hw s c l d tl (.spawn st r dom) (some (.spawnFail c (l.reg r) dom)) l₀ ∧ l₀.reg st = 0 :=
  ⟨hwZero, State.empty (fun _ => 0) none, 0, Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0, _, _, 0, [],
    0, 1, 0, .spawn 0 1 0, rfl, .spawnFail 0 1 0, rfl⟩

/-- The success form is inhabited: in an empty address space the first word admits an allocation. -/
theorem Exec.allocS_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat),
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec
          (joinLabel (l.lab size) l.ctlLab)))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 1 (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)) := by
  refine ⟨hwZero,
    State.empty (fun _ => 0) none,
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, 0, fun _ => none, false, 0, ?_⟩
  refine Exec.allocS 0 0 0 0 0 0 (fun _ => none) false 0 ?_ ?_ ?_ ?_ ?_ ?_ nofun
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

/-- The failure form of the reporting allocation is inhabited: the provider may refuse it. -/
theorem Exec.allocSFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
        (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec (s.dom c)
          (joinLabel (l.lab size) l.ctlLab)))
        (((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 0 (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)) := by
  refine ⟨hwZero,
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, 0, fun _ => none, false, Exec.allocSFail 0 0 0 0 0 0 (fun _ => none) false nofun⟩

/-- An allocation claiming size zero fails in A, with the empty handle, rather than creating a cell. -/
theorem Exec.allocFail_zero_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k size : Reg) (label kind purpose : Nat)
      (layout : Nat → Option (Nat × Nat)) (exec : Bool),
      Exec hw s c l d tl (.alloc k size label kind purpose layout exec)
        (some (.allocFail c 0 label (kindOf kind) purpose d layout exec (s.dom c)
          (joinLabel (l.lab size) l.ctlLab))) ((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)) ∧
      l.reg size = 0 := by
  refine ⟨hwZero, State.empty (fun _ => 0) none, 0,
    { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 0 }, 0, [],
    0, 0, 0, 0, 0, fun _ => none, false, ?_, rfl⟩
  exact Exec.allocFail 0 0 0 0 0 (fun _ => none) false nofun

/-- The forced exit is inhabited: in the empty state the victim holds no lock and no ticket. -/
theorem Exec.preempt_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (r : Reg),
      Exec hw s c l d tl (.preempt r) (some (.preempt c (l.reg r)
        (joinLabel (joinLabel ((s.held (l.reg r)).foldl (fun a h => joinLabel a (cellLabel s h)) 0) (l.lab r))
          l.ctlLab)))
        (l.set r (distinct (s.held (l.reg r))).length (joinLabel (joinLabel (joinLabel (hw.domLevel (s.dom c)) s.shapeLab) (joinLabel
          ((s.held (l.reg r)).foldl (fun a h => joinLabel a (cellLabel s h)) 0) (l.lab r))) l.ctlLab)).next := by
  refine ⟨hwZero, { State.empty (fun _ => 0) none with started := fun _ => true }, 0,
    { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [], 0, ?_⟩
  refine Exec.preempt 0 ⟨by decide, rfl, rfl, fun l rk hl => ?_, fun l => rfl⟩
  change (none : Option (Ctx × Nat)) = some (1, rk) at hl
  cases hl

/-- The page allocation is inhabited: in an empty address space, on hardware with 512 words per page, one page at
    base zero admits it, and the cell it creates is not empty. -/
theorem Exec.allocP_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st pages : Reg)
      (label base : Nat) (use : PageUse),
      Exec hw s c l d tl (.allocP k st pages label use)
        (some (.alloc c base (l.reg pages * hw.pageWords) label (kindOf use.kind) use.purpose d
          (rawLayout (l.reg pages * hw.pageWords)) false (joinLabel (l.lab pages) l.ctlLab)))
        (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 1
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)) ∧ 0 < l.reg pages * hw.pageWords := by
  have hx : ({ Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 } : Ctl).reg 0 *
      hwZero.pageWords = 512 := rfl
  refine ⟨hwZero, State.empty (fun _ => 0) none, 0,
    { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, 0, Exec.allocP 0 0 0 0 0 0 ?_ ?_ ?_ ?_ ?_ ?_ nofun, ?_⟩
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

/-- The failure form of the page allocation is inhabited: the provider may refuse it. -/
theorem Exec.allocPFail_erfuellbar :
    ∃ (hw : Hw) (s : State) (c : Ctx) (l : Ctl) (d : Nat) (tl : List (Ctx × Nat)) (k st pages : Reg)
      (label : Nat) (use : PageUse),
      Exec hw s c l d tl (.allocP k st pages label use)
        (some (.allocFail c (l.reg pages * hw.pageWords) label (kindOf use.kind) use.purpose d
          (rawLayout (l.reg pages * hw.pageWords)) false (s.dom c) (joinLabel (l.lab pages) l.ctlLab)))
        (((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)).set st 0
          (joinLabel (joinLabel (l.lab pages) l.ctlLab) s.shapeLab)) := by
  refine ⟨hwZero,
    { State.empty (fun _ => 0) none with
        cells := fun b => if b = 0 then some ⟨2 ^ 64, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none },
    0, { Ctl.init { instr := fun _ => none, entry := fun _ => 0 } 0 with reg := fun _ => 1 }, 0, [],
    0, 0, 0, 0, 0, Exec.allocPFail 0 0 0 0 0⟩

/-- Counterprobe: under empty open control, a size of label `0` and a public room before it, a successful
    reporting allocation writes its status register with label `0`. -/
theorem Exec.allocS_lab_status_zero {hw : Hw} {s : State} {c : Ctx} {l l' : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {k st size : Reg} {label kind purpose base : Nat}
    {layout : Nat → Option (Nat × Nat)} {exec : Bool}
    (hctl : l.ctlLab = 0) (hlab : l.lab size = 0) (hshape : s.room hw = 0)
    (h : Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
      (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec
        (joinLabel (l.lab size) l.ctlLab))) l') :
    l'.lab st = 0 := by
  cases h
  simp only [Ctl.set, upd, hctl, hlab, hshape, joinLabel, if_true]
  rfl

/-- The undeclared register-read step is inhabited: hardware without row 24, the
    register's own value. -/
theorem CStep.undRegRead_erfuellbar (code : Code) (decl : Decl) :
    ∃ (hw : Hw) (u : CSys) (c : Ctx) (r : Reg) (v : Nat),
      hw.noUndeclaredAccess = false ∧ v < 2 ^ 64 ∧ v = (u.ctl c).reg r ∧
        CStep code decl hw u (some (.undRegRead c r v)) u := by
  refine ⟨{ hwZero with noUndeclaredAccess := false }, codeInit code (fun _ => 0), 0, 0,
    ((codeInit code (fun _ => 0)).ctl 0).reg 0, rfl, Nat.two_pow_pos 64, rfl, ?_⟩
  exact CStep.undRegRead rfl (Nat.two_pow_pos 64) rfl

/-- The physical control-flow trace step is inhabited: hardware without row 26, any
    context at its own address, any next address below the word bound. -/
theorem CStep.physObsCF_erfuellbar (code : Code) (decl : Decl) :
    ∃ (hw : Hw) (u : CSys) (c : Ctx) (pc nxt : Nat),
      hw.noPhysicalObservation = false ∧ pc = (u.ctl c).pc ∧
        nxt < 2 ^ 64 ∧ CStep code decl hw u (some (.physObsCF c pc nxt)) u := by
  refine ⟨{ hwZero with noPhysicalObservation := false }, codeInit code (fun _ => 0), 0,
    ((codeInit code (fun _ => 0)).ctl 0).pc, 0, rfl, rfl, Nat.two_pow_pos 64, ?_⟩
  exact CStep.physObsCF rfl rfl (Nat.two_pow_pos 64)

/-- The outside-step form of the register read is inhabited: hardware without row 24 and
    any value below the word bound (the started premise is gone; the read needs no start). -/
theorem outsideStep_undRegRead_erfuellbar (decl : Decl) :
    ∃ (hw : Hw) (s : State) (c : Ctx) (r : Reg) (v : Nat),
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.undRegRead c r v) := by
  refine ⟨{ hwZero with noUndeclaredAccess := false }, State.empty (fun _ => 0) none, 0, 0, 0,
    rfl, by omega⟩

/-- The outside-step form of the control-flow trace is inhabited: hardware without row 26
    and any next address below the word bound. -/
theorem outsideStep_physObsCF_erfuellbar (decl : Decl) :
    ∃ (hw : Hw) (s : State) (c : Ctx) (pc nxt : Nat),
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.physObsCF c pc nxt) := by
  refine ⟨{ hwZero with noPhysicalObservation := false }, State.empty (fun _ => 0) none, 0, 0, 0,
    rfl, by omega⟩

/-- The host aliasing step's outside gate is inhabited: hardware without row 25, two distinct
    addresses and a positive extent inside the word. -/
theorem outsideStep_aliasPage_erfuellbar (decl : Decl) :
    ∃ (hw : Hw) (s : State) (virt phys size : Nat),
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.aliasPage virt phys size) := by
  refine ⟨{ hwZero with residentPrivate := false }, State.empty (fun _ => 0) none, 0, 1, 4096,
    rfl, by decide, by omega, by omega, by omega⟩

/-- The outside-step form of a firmware flip of a row field is inhabited: hardware without
    row 29 (`stableHw`), any field and value. -/
theorem outsideStep_hwFlip_erfuellbar (decl : Decl) :
    ∃ (hw : Hw) (s : State) (k v : Nat),
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.hwFlip k v) :=
  ⟨{ hwZero with stableHw := false }, State.empty (fun _ => 0) none, 0, 0, .inl rfl⟩

/-- The outside-step form of a snapshot fork is inhabited: hardware without row 27
    (`noRestore`), any snapshot. -/
theorem outsideStep_fork_erfuellbar (decl : Decl) :
    ∃ (hw : Hw) (s : State) (snap : Snap),
      OutsideStep decl hw hw.confined hw.faults hw.crashes s (.fork snap) :=
  ⟨{ hwZero with noRestore := false }, State.empty (fun _ => 0) none,
    Snap.ofState (State.empty (fun _ => 0) none) (fun c => Ctl.init ⟨fun _ => none, fun _ => 0⟩ c)
      (fun _ => 0), rfl⟩

/-- The address-setting glitch step is inhabited: hardware that faults compute, a started,
    unended program context at its own address, a word-bounded next address. -/
theorem CStep.glitchPc_erfuellbar (code : Code) (decl : Decl) (hc : decl.outside 0 = false) :
    ∃ (hw : Hw) (u u' : CSys),
      hw.cpuFaults = true ∧
        CStep code decl hw u (some (.glitchPc 0 (u.ctl 0).pc 0 0 noCap 0)) u' := by
  exact ⟨{ hwZero with cpuFaults := true }, codeInit code (fun _ => 0), _, rfl,
    CStep.glitchPc (by
      intro hfin
      have hend := hfin 0 rfl hc
      change false = true at hend
      cases hend) (Or.inl rfl) hc rfl rfl (by omega)⟩

/-! ### Without a pool of sizes -/

theorem State.room_none {hw : Hw} (h : hw.pool = none) (s : State) : s.room hw = s.shapeLab := by
  rw [State.room, h]
  rfl

theorem Hw.inPool_none {hw : Hw} (h : hw.pool = none) {dur : Option (Nat × Nat)} {used : Nat → Option Nat}
    {base size : Nat} : hw.InPool dur used base size := fun _ hp => nomatch h.symm.trans hp

theorem Hw.refuses_none {hw : Hw} (h : hw.pool = none) {dur : Option (Nat × Nat)} {used : Nat → Option Nat}
    {size : Nat} : hw.Refuses dur used size := fun _ hp => nomatch h.symm.trans hp

theorem Hw.offPool_none {hw : Hw} (h : hw.pool = none) {base size : Nat} : hw.OffPool base size :=
  fun _ hp => nomatch h.symm.trans hp

/-- An allocation on hardware without a pool, its labels as they are there. -/
theorem Exec.allocS_none {hw : Hw} (h : hw.pool = none) {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)}
    (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat)) (exec : Bool) (base : Nat)
    (h1 : 0 < l.reg size) (h2 : 0 < l.reg size → l.reg size % hw.pageWords = 0 → base % hw.pageWords = 0)
    (h3 : ∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + l.reg size ≤ b)
    (h4 : ∀ cell, s.cells base = some cell → cell.state = .freed) (h5 : base + l.reg size ≤ 2 ^ 64)
    (h6 : ∀ b n, s.durRegion = some (b, n) → base + l.reg size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ l.reg size = n)) :
    Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
      (some (.alloc c base (l.reg size) label (kindOf kind) purpose d layout exec
        (joinLabel (l.lab size) l.ctlLab)))
      (((l.withCap k ⟨base, (s.cells base).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab k
        (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 1
        (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)) := by
  have h7 := Exec.allocS (tl := tl) (c := c) (d := d) k st size label kind purpose layout exec base h1 h2 h3 h4 h5 h6
    (Hw.inPool_none h)
  rwa [State.room_none h] at h7

/-- A failed allocation on hardware without a pool, its labels as they are there. -/
theorem Exec.allocSFail_none {hw : Hw} (h : hw.pool = none) {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} (k st size : Reg) (label kind purpose : Nat) (layout : Nat → Option (Nat × Nat))
    (exec : Bool) :
    Exec hw s c l d tl (.allocS k st size label kind purpose layout exec)
      (some (.allocFail c (l.reg size) label (kindOf kind) purpose d layout exec (s.dom c)
        (joinLabel (l.lab size) l.ctlLab)))
      (((l.withCap k noCap).withCapLab k (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)).set st 0
        (joinLabel (joinLabel (l.lab size) l.ctlLab) s.shapeLab)) := by
  have h7 := Exec.allocSFail (s := s) (l := l) (tl := tl) (c := c) (d := d) k st size label kind purpose layout exec
    (Hw.refuses_none h)
  rwa [State.room_none h] at h7

end Gabbro.Core.Ref
