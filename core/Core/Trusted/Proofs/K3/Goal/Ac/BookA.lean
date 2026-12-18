module

public import Core.Trusted.Proofs.K3.Goal.Ac.InitA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Label bookkeeping at a free start: every label field is `0`, no branch label is open
  with a nonzero entry, and message register `1` (the only one the programs take into)
  holds at most an answer of label `0`. The admissible controls have this bookkeeping,
  joins and the instructions of the five texts preserve it (received answers carry
  label `0` in a core state), and the entry control has it.
-/

/-- Canonical label bookkeeping of a control. -/
def CtlBook (l : Ctl) : Prop :=
  (∀ r, l.lab r = 0) ∧ (∀ r, l.capLab r = 0) ∧ (∀ r, l.msgLab r = 0) ∧
  (∀ r, l.rel r = false) ∧ (∀ e ∈ l.ctl, e.1 = 0) ∧
  (∀ r, r ≠ 1 → l.msg r = none) ∧ ∀ m, l.msg 1 = some m → m.label = 0

/-- A fold of bitwise-or over entries of label `0` is the initial value. -/
theorem foldl_or_zero {xs : List (Nat × Nat)} (hx : ∀ e ∈ xs, e.1 = 0) (a : Nat) :
    xs.foldl (fun a e => a ||| e.1) a = a := by
  induction xs generalizing a with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.foldl_cons]
    rw [hx e (List.mem_cons_self : e ∈ e :: xs), Nat.or_zero]
    exact ih (fun e' he' => hx e' (List.mem_cons_of_mem e he')) a

/-- The open-control label of a booked control is `0`. -/
theorem ctlLab_zero_of_book {l : Ctl} (hl : CtlBook l) : l.ctlLab = 0 := by
  show l.ctl.foldl (fun a e => a ||| e.1) 0 = 0
  exact foldl_or_zero hl.2.2.2.2.1 0

/-- Bookkeeping at the entry control. -/
theorem ctlBook_init (code : Code) (c : Ctx) : CtlBook (Ctl.init code c) := by
  refine ⟨fun r => rfl, fun r => rfl, fun r => rfl, fun r => rfl, ?_, fun r _ => rfl, ?_⟩
  · intro e he
    cases he
  · intro m hm
    cases hm

/-- Bookkeeping of an admissible control. -/
theorem ctlBook_of_admissible {code : Code} {ctl : Ctx → Ctl}
    (hctl : AdmissibleCtl code ctl) (c : Ctx) : CtlBook (ctl c) := by
  obtain ⟨-, hfields, hctlList⟩ := hctl c
  refine ⟨fun r => (hfields r).1, fun r => (hfields r).2.1, fun r => (hfields r).2.2.1,
    fun r => (hfields r).2.2.2.1, ?_, fun r _ => (hfields r).2.2.2.2.1, ?_⟩
  · intro e he
    rw [hctlList] at he
    cases he
  · intro m hm
    rw [(hfields 1).2.2.2.2.1] at hm
    cases hm

/-- A booked control stays booked at its join: only the open branches are filtered. -/
theorem ctlBook_atJoin {code : Code} {l : Ctl} (hl : CtlBook l) :
    CtlBook (l.atJoin code) := by
  obtain ⟨hlab, hcapLab, hmsgLab, hrel, hctlEntries, hmsgOther, hmsg1⟩ := hl
  refine ⟨hlab, hcapLab, hmsgLab, hrel, ?_, hmsgOther, hmsg1⟩
  intro e he
  exact hctlEntries e (List.mem_filter.mp he).1

/-- The join of a booked control has open-control label `0`. -/
theorem ctlLab_atJoin_zero {code : Code} {l : Ctl} (hl : CtlBook l) :
    (l.atJoin code).ctlLab = 0 :=
  ctlLab_zero_of_book (ctlBook_atJoin hl)

/-- Advancing the address keeps the bookkeeping. -/
theorem ctlBook_next {l : Ctl} (hl : CtlBook l) : CtlBook l.next := hl

/-- Setting a register at label `0` keeps the bookkeeping. -/
theorem ctlBook_set_next {l : Ctl} (hl : CtlBook l) {r : Reg} {v lb : Nat} (hlb : lb = 0) :
    CtlBook (l.set r v lb).next := by
  obtain ⟨hlab, hcapLab, hmsgLab, hrel, hctlEntries, hmsgOther, hmsg1⟩ := hl
  refine ⟨?_, hcapLab, hmsgLab, ?_, hctlEntries, hmsgOther, hmsg1⟩
  · intro x
    show upd l.lab r lb x = 0
    by_cases hx : x = r
    · rw [hx, updAtSelf, hlb]
    · rw [updAtOther _ _ hx]
      exact hlab x
  · intro x
    show upd l.rel r false x = false
    by_cases hx : x = r
    · rw [hx, updAtSelf]
    · rw [updAtOther _ _ hx]
      exact hrel x

/-- Taking an answer of label `0` into register `1` keeps the bookkeeping. -/
theorem ctlBook_take {l : Ctl} (hl : CtlBook l) {s : State} {c : Ctx} {q : Reg}
    (hnew : ∀ m, newestReceived s c (l.reg q) = some m → m.label = 0) :
    CtlBook { l with
      msg := upd l.msg 1 (newestReceived s c (l.reg q)),
      msgLab := upd l.msgLab 1 (joinLabel (joinLabel (l.lab q)
        ((newestReceived s c (l.reg q)).elim 0 Msg.label)) l.ctlLab),
      taken := upd l.taken 1 s.received.length,
      pc := l.pc + 1 } := by
  have hctlLab : l.ctlLab = 0 := ctlLab_zero_of_book hl
  obtain ⟨hlab, hcapLab, hmsgLab, hrel, hctlEntries, hmsgOther, hmsg1⟩ := hl
  have hlabq : l.lab q = 0 := hlab q
  have helim : ((newestReceived s c (l.reg q)).elim 0 Msg.label) = 0 := by
    cases hnew' : newestReceived s c (l.reg q) with
    | none => rfl
    | some m => exact hnew m hnew'
  refine ⟨hlab, hcapLab, ?_, hrel, hctlEntries, ?_, ?_⟩
  · intro x
    show upd l.msgLab 1 (joinLabel (joinLabel (l.lab q)
      ((newestReceived s c (l.reg q)).elim 0 Msg.label)) l.ctlLab) x = 0
    by_cases hx : x = 1
    · rw [hx, updAtSelf]
      simp only [hlabq, helim, hctlLab, joinLabel]
      rfl
    · rw [updAtOther _ _ hx]
      exact hmsgLab x
  · intro r hr
    show upd l.msg 1 (newestReceived s c (l.reg q)) r = none
    rw [updAtOther _ _ hr]
    exact hmsgOther r hr
  · intro m hm
    change upd l.msg 1 (newestReceived s c (l.reg q)) 1 = some m at hm
    rw [updAtSelf] at hm
    exact hnew m hm

/-- Opening a branch on a booked control keeps the bookkeeping: the new entry has
    label `0`. -/
theorem ctlBook_branched {l : Ctl} (hl : CtlBook l) {r : Reg} {t : Nat} :
    CtlBook (l.branched r t) := by
  obtain ⟨hlab, hcapLab, hmsgLab, hrel, hctlEntries, hmsgOther, hmsg1⟩ := hl
  refine ⟨hlab, hcapLab, hmsgLab, hrel, ?_, hmsgOther, hmsg1⟩
  intro e he
  change e ∈ (l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0, l.pc) ::
    l.ctl.filter (fun e => e.2 != l.pc) at he
  simp only [List.mem_cons] at he
  rcases he with rfl | he
  · show l.lab r ||| ((l.ctl.find? fun e => e.2 == l.pc).map Prod.fst).getD 0 = 0
    rw [hlab r]
    cases hfind : l.ctl.find? (fun e => e.2 == l.pc) with
    | none => rfl
    | some e' =>
      have hmem : e' ∈ l.ctl := List.mem_of_find?_eq_some hfind
      simp only [Option.map_some, Option.getD_some, hctlEntries e' hmem]
      rfl
  · exact hctlEntries e (List.mem_filter.mp he).1

/-- The register set by `set` holds the value modulo `2 ^ 64`. -/
theorem set_reg_self {l : Ctl} {r : Reg} {v lb : Nat} :
    ((l.set r v lb).next).reg r = v % 2 ^ 64 := by
  show upd l.reg r (v % 2 ^ 64) r = v % 2 ^ 64
  rw [updAtSelf]

/-- A register other than the set one is unchanged by `set`. -/
theorem set_reg_other {l : Ctl} {r x : Reg} {v lb : Nat} (hx : x ≠ r) :
    ((l.set r v lb).next).reg x = l.reg x := by
  show upd l.reg r (v % 2 ^ 64) x = l.reg x
  rw [updAtOther _ _ hx]

/-- The join does not change registers. -/
theorem atJoin_reg {code : Code} {l : Ctl} (r : Reg) :
    (l.atJoin code).reg r = l.reg r := rfl

/-- Every step of a run satisfying a per-step predicate at every allowed step satisfies
    it in the run. -/
theorem allSteps_allowed_gen {init : State} {run : Run} {P : Step → Prop}
    (hallowed : ∀ r ∈ run, P r) {Pc : State → Step → Prop}
    (hPc : ∀ s r, P r → Pc s r) : AllSteps init run Pc := by
  intro k st hk
  exact hPc _ st (hallowed st (List.mem_of_getElem? hk))

/-- No allowed step creates a cell from a cell-free state: after any allowed run every
    cell is still absent. -/
theorem cells_none_after_gen {init : State} {run : Run} {P : Step → Prop}
    (hinit : ∀ l, init.cells l = none)
    (hpres : ∀ s r, P r → (∀ l, s.cells l = none) → ∀ l, (r.apply s).cells l = none)
    (hallowed : ∀ r ∈ run, P r) : ∀ l, (init.after run).cells l = none := by
  induction run generalizing init with
  | nil => exact hinit
  | cons r run ih =>
    intro l
    have hr := hallowed r List.mem_cons_self
    have hcells' : ∀ x, (r.apply init).cells x = none := hpres init r hr hinit
    exact ih hcells' (fun r' hr' => hallowed r' (List.mem_cons_of_mem _ hr')) l

end Gabbro.Core.Goal.M1.Ac
