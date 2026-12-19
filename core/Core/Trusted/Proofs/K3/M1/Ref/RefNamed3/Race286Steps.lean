module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286Text

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The generic `CStep` steps of the race text `r286race` (NV:286): one acting successor
  with unit duration, touch `0` and timing cell `0`, the steps and successor controls
  of its eight instruction forms in the successor operations `CStep.act` takes, and the
  `joinAt` fact for its only branch (its two sides end in stops and never rejoin, so
  `atJoin` filters nothing there).
-/

/-- One acting successor with unit duration, touch `0` and timing cell `0`. -/
noncomputable def r286raceSucc (u : CSys) (c : Ctx) (r : Option Step)
    (l : Ctl) : CSys :=
  { ref := Step.apply (applyOpt u.ref r) (.tick c 1 false), ctl := upd u.ctl c l,
    uarch := upd u.uarch 0 0,
    timeline := u.timeline ++ [(c, (applyOpt u.ref r).dom c, 1)] }

/-- The load step of `r286race` from a state `u` by context `c`. -/
noncomputable def r286raceLoadStep (M : CodeModel) (u : CSys) (c : Ctx) : Step :=
  let l := (u.ctl c).atJoin (M.code r286race)
  .access c (l.cap 0)
    ⟨c, .read, l.addr 0 2, .rlx, u.ref.word (l.addr 0 2),
      readsFrom u.ref (l.addr 0 2), 8, 0, 0⟩ none 1

/-- The control after the load of `r286race`. -/
noncomputable def r286raceLoadCtl (M : CodeModel) (u : CSys) (c : Ctx) : Ctl :=
  let l := (u.ctl c).atJoin (M.code r286race)
  (l.set 1 (u.ref.word (l.addr 0 2))
    (joinLabel (joinLabel (cellLabel u.ref (l.cap 0)) (l.lab 2))
      (joinLabel (l.capLab 0) l.ctlLab))).next

/-- The store step of `r286race` from a state `u` by context `c`. -/
noncomputable def r286raceStoreStep (M : CodeModel) (u : CSys) (c : Ctx) : Step :=
  let l := (u.ctl c).atJoin (M.code r286race)
  .access c (l.cap 0)
    ⟨c, .write, l.addr 0 2, .rlx, l.reg 0, none, 8, 0,
      joinLabel (joinLabel (l.lab 0) (l.lab 2)) (joinLabel (l.capLab 0) l.ctlLab)⟩ none 1

/-- The spawn step of `r286race` from a state `u` by context `c`. -/
noncomputable def r286raceSpawnStep (M : CodeModel) (u : CSys) (c : Ctx) : Step :=
  .spawn c (((u.ctl c).atJoin (M.code r286race)).reg 0) 0

/-- The send step of `r286race` from a state `u` by context `c`. -/
noncomputable def r286raceSendStep (M : CodeModel) (u : CSys) (c : Ctx) : Step :=
  let l := (u.ctl c).atJoin (M.code r286race)
  .send c ⟨l.reg 3,
      joinLabel (joinLabel (joinLabel 0 (l.lab 3))
        (if false && l.rel 1 then 0 else l.lab 1)) l.ctlLab,
      l.reg 1⟩ 0 (false && l.rel 1) none

/-- The control after the constant of `r286race`. -/
noncomputable def r286raceConstCtl (M : CodeModel) (u : CSys) (c : Ctx) : Ctl :=
  let l := (u.ctl c).atJoin (M.code r286race)
  (l.set 0 1 l.ctlLab).next

/-- A started, not ended context is not final in `r286race`. -/
theorem r286race_notFinal {M : CodeModel} {u : CSys} {c : Ctx}
    (hs : u.ref.started c = true) (he : u.ref.ended c = false) :
    ¬ CodeFinal (M.decl r286race) u := by
  intro hfin
  have hcont := hfin c hs (r286race_outside c)
  rw [he] at hcont
  cases hcont

/-- The constant step of `r286race` (an invisible step). -/
theorem r286race_step_const {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc = some (.const 0 1)) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c none false 1 0 0 false))
      (r286raceSucc u c none (r286raceConstCtl M u c)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.const 0 1) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.const 0 1)))
      u.wallTimeline (.const 0 1) r l :=
    ⟨_, _, Exec.const 0 1⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | const r v =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The load step of `r286race`. -/
theorem r286race_step_load {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc = some (.load 1 0 2 .rlx 0 8)) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c (some (r286raceLoadStep M u c)) true 1 0 0 false))
      (r286raceSucc u c (some (r286raceLoadStep M u c)) (r286raceLoadCtl M u c)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.load 1 0 2 .rlx 0 8) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.load 1 0 2 .rlx 0 8)))
      u.wallTimeline (.load 1 0 2 .rlx 0 8) r l :=
    ⟨_, _, Exec.load 1 0 2 .rlx 0 8⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | load r k off order ty width =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, Order.atomic,
      Bool.true_or] at hstep0
    exact hstep0

/-- The store step of `r286race`. -/
theorem r286race_step_store {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc =
      some (.store 0 2 0 .rlx 0 8 none)) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c (some (r286raceStoreStep M u c)) true 1 0 0 false))
      (r286raceSucc u c (some (r286raceStoreStep M u c))
        (((u.ctl c).atJoin (M.code r286race)).next)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.store 0 2 0 .rlx 0 8 none) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.store 0 2 0 .rlx 0 8 none)))
      u.wallTimeline (.store 0 2 0 .rlx 0 8 none) r l :=
    ⟨_, _, Exec.store 0 2 0 .rlx 0 8 none⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | store k off v order ty width auth =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, authMsg,
      Order.atomic, Bool.true_or] at hstep0
    exact hstep0

/-- The spawn step of `r286race`. -/
theorem r286race_step_spawn {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc = some (.spawn 0 0)) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c (some (r286raceSpawnStep M u c)) true 1 0 0 false))
      (r286raceSucc u c (some (r286raceSpawnStep M u c))
        (((u.ctl c).atJoin (M.code r286race)).next)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.spawn 0 0) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.spawn 0 0)))
      u.wallTimeline (.spawn 0 0) r l :=
    ⟨_, _, Exec.spawn 0 0⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | spawn r dom =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The send step of `r286race`. -/
theorem r286race_step_send {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc =
      some (.send 3 1 0 0 false none)) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c (some (r286raceSendStep M u c)) true 1 0 0 false))
      (r286raceSucc u c (some (r286raceSendStep M u c))
        (((u.ctl c).atJoin (M.code r286race)).next)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.send 3 1 0 0 false none) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.send 3 1 0 0 false none)))
      u.wallTimeline (.send 3 1 0 0 false none) r l :=
    ⟨_, _, Exec.send 3 1 0 0 false none⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | send qid payload label channel released auth =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival, authMsg,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hstep0
    exact hstep0

/-- The stop step of `r286race`. -/
theorem r286race_step_stop {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc = some .stop) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c (some (.endCtx c (((u.ctl c).atJoin (M.code r286race)).ctlLab))) true 1 0 0 false))
      (r286raceSucc u c (some (.endCtx c (((u.ctl c).atJoin (M.code r286race)).ctlLab))) ((u.ctl c).atJoin (M.code r286race))) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur .stop (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) .stop))
      u.wallTimeline .stop r l :=
    ⟨_, _, Exec.stop⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | stop =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0

/-- The fall-through branch step of `r286race` (register `1` is `0`). -/
theorem r286race_step_branchNext {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc = some (.branch 1 9))
    (hreg : ((u.ctl c).atJoin (M.code r286race)).reg 1 = 0) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c none false 1 0 0 false))
      (r286raceSucc u c none
        (((u.ctl c).atJoin (M.code r286race)).branched 1
          (((u.ctl c).atJoin (M.code r286race)).pc + 1))) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.branch 1 9) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.branch 1 9)))
      u.wallTimeline (.branch 1 9) r l :=
    ⟨_, _, Exec.branchNext 1 9 hreg⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | branchNext r t hr =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0
  | branchTaken r t hr => exact (hr hreg).elim

/-- The taken branch step of `r286race` (register `1` is not `0`). -/
theorem r286race_step_branchTaken {M : CodeModel} {h : Hw}
    (hdurEq : h.dur = fun _ _ _ => 1) (htouchEq : h.touch = fun _ _ _ => 0)
    (htcellEq : h.timingCell = fun _ => 0) {u : CSys} {c : Ctx}
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : (M.code r286race).instr (u.ctl c).pc = some (.branch 1 9))
    (hreg : ((u.ctl c).atJoin (M.code r286race)).reg 1 ≠ 0) :
    CStep (M.code r286race) (M.decl r286race) h u
      (some (.act c none false 1 0 0 false))
      (r286raceSucc u c none
        (((u.ctl c).atJoin (M.code r286race)).branched 1 9)) := by
  obtain ⟨r0, l0, hexec⟩ : ∃ r l, Exec h u.ref c ((u.ctl c).atJoin (M.code r286race))
      (h.dur (.branch 1 9) (u.uarch (h.timingCell (u.ref.dom c)))
        (ctlView (u.ctl c) (.branch 1 9)))
      u.wallTimeline (.branch 1 9) r l :=
    ⟨_, _, Exec.branchTaken 1 9 hreg⟩
  have hstep0 := CStep.act (r286race_notFinal (M := M) hstart hend) (r286race_outside (M := M) c) hstart
    hend hinstr hexec
  cases hexec with
  | branchTaken r t hr =>
    simp only [hdurEq, htcellEq, htouchEq, visibleTo, Instr.readsArrival] at hstep0
    exact hstep0
  | branchNext r t hr => exact (hreg hr).elim

/-- One `AllReach` step forward: the address is the target, or the next address reaches it. -/
theorem r286race_allReach_next {code : Code} {j pc q : Nat} {i : Instr}
    (h : code.AllReach j pc) (hi : code.instr pc = some i) (hq : q ∈ i.succs pc) :
    pc = j ∨ code.AllReach j q := by
  cases h with
  | here => exact Or.inl rfl
  | step _ hi' _ hall =>
    rw [hi] at hi'
    have hii : i = i := rfl
    cases hi'
    exact Or.inr (hall q hq)

/-- Reaching from the taken load at `9` ends at `9`, `10` or the stop at `11`. -/
theorem r286race_allReach9 {M : CodeModel} (hE : M.elaborate = elaborateText) {j : Nat}
    (h : (M.code r286race).AllReach j 9) : j = 9 ∨ j = 10 ∨ j = 11 := by
  have hi9 : (M.code r286race).instr 9 = some (.load 1 0 2 .rlx 0 8) := by
    rw [r286race_code hE]
    simp only [show ¬ ((9 : Nat) = 1) by omega, show ¬ ((9 : Nat) = 2) by omega,
      show ¬ ((9 : Nat) = 3) by omega, show ¬ ((9 : Nat) = 4) by omega,
      show ¬ ((9 : Nat) = 5) by omega, show ¬ ((9 : Nat) = 6) by omega,
      show ¬ ((9 : Nat) = 7) by omega, show ¬ ((9 : Nat) = 8) by omega, ↓reduceIte]
  have hi10 : (M.code r286race).instr 10 = some (.send 3 1 0 0 false none) := by
    rw [r286race_code hE]
    simp only [show ¬ ((10 : Nat) = 1) by omega, show ¬ ((10 : Nat) = 2) by omega,
      show ¬ ((10 : Nat) = 3) by omega, show ¬ ((10 : Nat) = 4) by omega,
      show ¬ ((10 : Nat) = 5) by omega, show ¬ ((10 : Nat) = 6) by omega,
      show ¬ ((10 : Nat) = 7) by omega, show ¬ ((10 : Nat) = 8) by omega,
      show ¬ ((10 : Nat) = 9) by omega, ↓reduceIte]
  have hi11 : (M.code r286race).instr 11 = some .stop := by
    rw [r286race_code hE]
    simp only [show ¬ ((11 : Nat) = 1) by omega, show ¬ ((11 : Nat) = 2) by omega,
      show ¬ ((11 : Nat) = 3) by omega, show ¬ ((11 : Nat) = 4) by omega,
      show ¬ ((11 : Nat) = 5) by omega, show ¬ ((11 : Nat) = 6) by omega,
      show ¬ ((11 : Nat) = 7) by omega, show ¬ ((11 : Nat) = 8) by omega,
      show ¬ ((11 : Nat) = 9) by omega, show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte]
  rcases r286race_allReach_next h hi9 (List.mem_singleton_self 10) with h9 | h10
  · exact Or.inl h9.symm
  · rcases r286race_allReach_next h10 hi10 (List.mem_singleton_self 11) with h10' | h11
    · exact Or.inr (Or.inl h10'.symm)
    · cases h11 with
      | here => exact Or.inr (Or.inr rfl)
      | step _ hi11s hsucc _ =>
        rw [hi11] at hi11s
        cases hi11s
        exact (hsucc rfl).elim

/-- Reaching from the fall-through spawn at `4` ends at `4` to `8`. -/
theorem r286race_allReach4 {M : CodeModel} (hE : M.elaborate = elaborateText) {j : Nat}
    (h : (M.code r286race).AllReach j 4) :
    j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
  have hi4 : (M.code r286race).instr 4 = some (.spawn 0 0) := by
    rw [r286race_code hE]
    simp only [show ¬ ((4 : Nat) = 1) by omega, show ¬ ((4 : Nat) = 2) by omega,
      show ¬ ((4 : Nat) = 3) by omega, ↓reduceIte]
  have hi5 : (M.code r286race).instr 5 = some (.store 0 2 0 .rlx 0 8 none) := by
    rw [r286race_code hE]
    simp only [show ¬ ((5 : Nat) = 1) by omega, show ¬ ((5 : Nat) = 2) by omega,
      show ¬ ((5 : Nat) = 3) by omega, show ¬ ((5 : Nat) = 4) by omega, ↓reduceIte]
  have hi6 : (M.code r286race).instr 6 = some (.load 1 0 2 .rlx 0 8) := by
    rw [r286race_code hE]
    simp only [show ¬ ((6 : Nat) = 1) by omega, show ¬ ((6 : Nat) = 2) by omega,
      show ¬ ((6 : Nat) = 3) by omega, show ¬ ((6 : Nat) = 4) by omega,
      show ¬ ((6 : Nat) = 5) by omega, ↓reduceIte]
  have hi7 : (M.code r286race).instr 7 = some (.send 3 1 0 0 false none) := by
    rw [r286race_code hE]
    simp only [show ¬ ((7 : Nat) = 1) by omega, show ¬ ((7 : Nat) = 2) by omega,
      show ¬ ((7 : Nat) = 3) by omega, show ¬ ((7 : Nat) = 4) by omega,
      show ¬ ((7 : Nat) = 5) by omega, show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte]
  have hi8 : (M.code r286race).instr 8 = some .stop := by
    rw [r286race_code hE]
    simp only [show ¬ ((8 : Nat) = 1) by omega, show ¬ ((8 : Nat) = 2) by omega,
      show ¬ ((8 : Nat) = 3) by omega, show ¬ ((8 : Nat) = 4) by omega,
      show ¬ ((8 : Nat) = 5) by omega, show ¬ ((8 : Nat) = 6) by omega,
      show ¬ ((8 : Nat) = 7) by omega, ↓reduceIte]
  rcases r286race_allReach_next h hi4 (List.mem_singleton_self 5) with h4 | h5
  · exact Or.inl h4.symm
  · rcases r286race_allReach_next h5 hi5 (List.mem_singleton_self 6) with h5' | h6
    · exact Or.inr (Or.inl h5'.symm)
    · rcases r286race_allReach_next h6 hi6 (List.mem_singleton_self 7) with h6' | h7
      · exact Or.inr (Or.inr (Or.inl h6'.symm))
      · rcases r286race_allReach_next h7 hi7 (List.mem_singleton_self 8) with h7' | h8
        · exact Or.inr (Or.inr (Or.inr (Or.inl h7'.symm)))
        · cases h8 with
          | here => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
          | step _ hi8s hsucc _ =>
            rw [hi8] at hi8s
            cases hi8s
            exact (hsucc rfl).elim

/-- The branch of `r286race` at `3` has no join: its sides end in different stops. -/
theorem r286race_joinAt_none {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (M.code r286race).joinAt 3 = none := by
  have hnot : ¬ ∃ j, (M.code r286race).IsJoin 3 j := by
    rintro ⟨j, ⟨hjoins, -⟩⟩
    obtain ⟨-, i, hi, hall⟩ := hjoins
    have hi3 : (M.code r286race).instr 3 = some (.branch 1 9) := by
      rw [r286race_code hE]
      simp only [show ¬ ((3 : Nat) = 1) by omega, show ¬ ((3 : Nat) = 2) by omega,
        ↓reduceIte]
    rw [hi3] at hi
    cases hi
    have h9m : 9 ∈ Instr.succs 3 (.branch 1 9) := by
      simp only [Instr.succs, List.mem_cons, List.mem_singleton]
      tauto
    have h4m : 4 ∈ Instr.succs 3 (.branch 1 9) := by
      simp only [Instr.succs, List.mem_cons, List.mem_singleton]
      tauto
    have h9 := hall 9 h9m
    have h4 := hall 4 h4m
    have e9 := r286race_allReach9 hE h9
    have e4 := r286race_allReach4 hE h4
    rcases e9 with rfl | rfl | rfl <;> rcases e4 with h | h | h | h | h <;> omega
  simp only [Code.joinAt, dif_neg hnot]

end Gabbro.Core.Goal.M1.RefNamed
