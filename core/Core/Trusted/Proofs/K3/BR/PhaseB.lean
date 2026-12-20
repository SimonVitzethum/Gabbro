module

public import Core.Trusted.Proofs.K3.B.MidB
public import Core.Trusted.Proofs.K3.B.RunsB
public import Core.Trusted.Proofs.Ideal.LawfulB
public import Core.Trusted.Proofs.K3.RefinesAPos

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Phases for the positive B leg of `RefinesIdeal` at `p0` (assignment K3-PB): the list phase of a
  prefix of machine B (where context `0` stands in its send/jump loop), the matching phase of a
  thread control, the execution set of the goal conjunct read with outside `false` and no durable
  region, and the label computations of `implB` on the event forms of `p0`. After the repair K3-R6
  a tick is visible exactly when its instruction reads; the send and the jump do not read, so every
  tick at `p0` is invisible, and `openInstr` stays open after the first effect until a crash.
-/

/-- The execution set of the implB conjunct at `p0` under hardware `h` (isolated off, any wall). -/
def EB0 (h : Hw) : Execution → Prop :=
  fun x => ∃ w, M0.execsB p0 { h with isolated := fun _ => false, wall := w } x

/-- Machine B at `p0` under hardware `h`, outside `false` and no durable region: the conjunct's
    machine once `outside` and the durable region are rewritten at `p0`. -/
noncomputable def MB0 (h : Hw) : IdealRun.Impl := implB (M0.code p0) (EB0 h) (fun _ => false) none

/-- A prefix list of machine B is valid under `h` when some execution of the set starts with it
    untimedly. -/
def PrefixOk (h : Hw) (s : List Ev) : Prop := ∃ x, EB0 h x ∧ x.StartsWithUntimed s

/-- `b_class` with the fault hypotheses explicit, for the changed hardware of `EB0`: every event
    of an execution of `p0` under fault-free hardware has the classified form. -/
theorem b_class0 {hw : Hw} (hf : hw.faults = false) (hc : hw.cpuFaults = false) {x : Execution}
    (hx : M0.execsB p0 hw x) : ∀ i e, x.event i = some e → BEventForm e := by
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨-, -, -, hfaultExec, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hout : ∀ c, (M0.decl p0).outside c = false := p0_declAt.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlabel⟩ :=
    p0_decl
  have hspawn : ∀ (s : Nat) (c₀ c' d : Nat), x.event s ≠ some (.spawn c₀ c' d) := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs :=
      hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hform := thread_p0_class hc (hcInfo.1 (hout c₀)).1 (bInv_init c₀)
      (s, .spawn c₀ c' d) hmem
    rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
      ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact absurd (hfaultExec i _ _ hi) (by rw [hf]; exact Bool.false_ne_true)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hform := thread_p0_class hc (hcInfo.1 (hout e.ctx)).1 (bInv_init e.ctx)
      (i, e) hmem
    by_cases hc0 : e.ctx = 0
    · rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .send e.ctx ⟨0, 0, 0⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl ⟨dd, _rd, rfl⟩)
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
      · have hh' : e = .recv e.ctx m := hh
        have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
        rw [hh', hc0]
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩)))
        · rw [hlab, hlabel]
        · exact (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl,
          hpc⟩)))))
    · by_cases hcr : e = .crash
      · rw [hcr]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · obtain ⟨s, c₀, d, hs, -, -⟩ :=
          (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
        exact absurd hs (hspawn s c₀ e.ctx d)

/-- The phase of context `0` in a prefix of machine B at `p0`: before the write (`p0`), the
    write and its tick/touch (`p0` covers the write owed states), at the send (`ps0` folded
    into `p0` after the write's touch), after the send before its tick (`ps1`) and touch (`ps2`),
    after the send's touch with the jump outstanding (`pj1`), after the jump's tick (`pj2`).
    A crash resets to `p0`; answers, transient runs, noise and write-backs do not change the phase. -/
inductive BPhaseL where
  | p0 | ps1 | ps2 | pj1 | pj2 | pc1 | pc2 | ps0

/-- One step of the list phase: a crash resets, the send of context `0` starts the sending
    instruction, its tick (not reading) and touch advance it, and the silent jump's tick and touch
    close it; every other event leaves the phase. -/
def phaseStep : BPhaseL → Ev → BPhaseL
  | _, .crash => .p0
  | .p0, .tick c _ false => if c = 0 then .pc2 else .p0
  | .pc1, .tick c _ false => if c = 0 then .pc2 else .pc1
  | .pc1, .touch c _ _ => if c = 0 then .pc2 else .pc1
  | .pc2, .touch c _ _ => if c = 0 then .ps0 else .pc2
  | .ps0, .send c _ _ _ _ => if c = 0 then .ps1 else .ps0
  | .p0, .send c _ _ _ _ => if c = 0 then .ps1 else .p0
  | .ps1, .tick c _ false => if c = 0 then .ps2 else .ps1
  | .ps2, .touch c _ _ => if c = 0 then .pj1 else .ps2
  | .pj1, .tick c _ false => if c = 0 then .pj2 else .pj1
  | .pj2, .touch c _ _ => if c = 0 then .p0 else .pj2
  | φ, _ => φ

/-- The phase of a prefix list, folded from the start. -/
def phaseOf (s : List Ev) : BPhaseL := s.foldl phaseStep .p0

/-- Appending one event advances the phase by one step. -/
theorem phaseOf_append_one (s : List Ev) (e : Ev) :
    phaseOf (s ++ [e]) = phaseStep (phaseOf s) e := by
  simp only [phaseOf, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The phase of the empty prefix is `p0`. -/
theorem phaseOf_nil : phaseOf [] = .p0 := rfl

/-- A crash resets the phase. -/
theorem phaseStep_crash (φ : BPhaseL) : phaseStep φ .crash = .p0 := by
  cases φ <;> rfl

/-- An answer, transient run, noise or write-back does not change the phase. -/
theorem phaseStep_stay (φ : BPhaseL) {c : Nat} {m : Message} {pc n cell w : Nat}
    {sc : List TChoice} {ds l : Nat} :
    phaseStep φ (.recv c m) = φ ∧ phaseStep φ (.spec c pc n cell w sc ds) = φ ∧
    phaseStep φ (.noise cell w) = φ ∧ phaseStep φ (.writeBack l) = φ := by
  cases φ <;> refine ⟨rfl, rfl, rfl, rfl⟩

/-- After the send of context `0` at phase `p0` the phase is `ps1`. -/
theorem phaseStep_send_p0 {ch : Nat} {m : Message} {rel : Bool} {auth : Option Nat} :
    phaseStep .p0 (.send 0 m ch rel auth) = .ps1 := rfl

/-- The tick of context `0` at phase `p0` is the write's tick (the silent write stands before it):
    it advances to `pc2`, the ticked write. -/
theorem phaseStep_tick_p0 {d : Nat} : phaseStep .p0 (.tick 0 d false) = .pc2 := rfl

/-- The tick of context `0` after the write advances `pc1` to `pc2`. -/
theorem phaseStep_tick_pc1 {d : Nat} : phaseStep .pc1 (.tick 0 d false) = .pc2 := rfl

/-- The touch of context `0` after the write's tick advances `pc1` to `pc2`. -/
theorem phaseStep_touch_pc1 {cell w : Nat} : phaseStep .pc1 (.touch 0 cell w) = .pc2 := rfl

/-- The touch of context `0` after the write's touch stands at the send (`ps0`). -/
theorem phaseStep_touch_pc2 {cell w : Nat} : phaseStep .pc2 (.touch 0 cell w) = .ps0 := rfl

/-- After the write's touch, the send of context `0` advances `ps0` to `ps1`. -/
theorem phaseStep_send_ps0 {ch : Nat} {m : Message} {rel : Bool} {auth : Option Nat} :
    phaseStep .ps0 (.send 0 m ch rel auth) = .ps1 := rfl

/-- The tick of context `0` after the send advances `ps1` to `ps2` (the tick does not read). -/
theorem phaseStep_tick_ps1 {d : Nat} : phaseStep .ps1 (.tick 0 d false) = .ps2 := rfl

/-- The touch of context `0` after the send's tick advances `ps2` to `pj1`. -/
theorem phaseStep_touch_ps2 {cell w : Nat} : phaseStep .ps2 (.touch 0 cell w) = .pj1 := rfl

/-- The tick of context `0` with the jump outstanding advances `pj1` to `pj2`. -/
theorem phaseStep_tick_pj1 {d : Nat} : phaseStep .pj1 (.tick 0 d false) = .pj2 := rfl

/-- The touch of context `0` after the jump's tick closes the instruction at `p0`. -/
theorem phaseStep_touch_pj2 {cell w : Nat} : phaseStep .pj2 (.touch 0 cell w) = .p0 := rfl

/-- The fields of an invariant thread control at `p0` apart from its phase. -/
def BCore (t : TCtl) : Prop :=
  (∀ r, t.reg r = 0) ∧ (∀ r, t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.cap r = noHandle) ∧ (∀ r, t.capLab r = 0) ∧
  (∀ r, t.msg r = none) ∧ (∀ r, t.msgLab r = 0) ∧ t.ctl = []

/-- The phase of a thread control at `p0`: the core fields and the exact owed/program-counter
    shape of the phase. `pj1` covers both the control after the send's touch (nothing owed at `1`)
    and the one after the silent jump (the jump owed unticked at `0`). -/
def BPhaseOf (t : TCtl) : BPhaseL → Prop
  | .p0 => BCore t ∧ t.owed = none ∧ t.pc = 3
  | .ps1 => BCore t ∧ ∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧
      p.ticked = false ∧ t.pc = 5
  | .ps2 => BCore t ∧ ∃ p, t.owed = some p ∧ p.ins = .send 0 0 0 0 false none ∧
      p.ticked = true ∧ t.pc = 5
  | .pc1 => BCore t ∧ ∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧
      p.ticked = false ∧ t.pc = 4
  | .pc2 => BCore t ∧ ∃ p, t.owed = some p ∧ p.ins = .const 0 0 ∧
      p.ticked = true ∧ t.pc = 4
  | .ps0 => BCore t ∧ t.owed = none ∧ t.pc = 4
  | .pj1 => BCore t ∧ ((t.owed = none ∧ t.pc = 5) ∨
      ∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = false ∧ t.pc = 3)
  | .pj2 => BCore t ∧ ∃ p, t.owed = some p ∧ p.ins = .jump 3 ∧ p.ticked = true ∧ t.pc = 3

/-- A control in a phase keeps the invariant `BInv`. -/
theorem bPhaseOf_bInv {t : TCtl} {φ : BPhaseL} (h : BPhaseOf t φ) : BInv t := by
  cases φ with
  | p0 =>
    obtain ⟨hcore, hown, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨hown, Or.inl hpc⟩⟩
  | ps1 =>
    obtain ⟨hcore, p, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inr (Or.inl ⟨p, hp, hins, htk, hpc⟩)⟩
  | ps2 =>
    obtain ⟨hcore, p, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inl ⟨p, hp, hins, htk, hpc⟩))⟩
  | pc1 =>
    obtain ⟨hcore, p, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hins, htk, hpc⟩)))))⟩
  | pj1 =>
    obtain ⟨hcore, hrest⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    rcases hrest with ⟨hown, hpc⟩ | ⟨p, hp, hins, htk, hpc⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨hown, Or.inr (Or.inr hpc)⟩⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hins, htk, hpc⟩)))⟩
  | pj2 =>
    obtain ⟨hcore, p, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hins, htk, hpc⟩))))⟩
  | pc2 =>
    obtain ⟨hcore, p, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hins, htk, hpc⟩)))))⟩
  | ps0 =>
    obtain ⟨hcore, hown, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨hown, Or.inr (Or.inl hpc)⟩⟩

/-- The starting control of a context at `p0` stands in phase `p0`. -/
theorem bPhaseOf_init (c : Ctx) : BPhaseOf (TCtl.init (M0.code p0) c) .p0 := by
  refine ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl⟩, rfl, ?_⟩
  exact p0_code_entry c

/-- The actor of a step label at machine B is the context of the untimed event, unless the event
    is the environment's. -/
theorem actor_label {code : Code} {E : Execution → Prop} {outside : Ctx → Bool}
    {dur : Option (Nat × Nat)} {s : List Ev} {e : Ev} {b : Bool} :
    (implB code E outside dur).actor s (some (e.untimed, b)) =
      if e.ofEnv outside then none else some e.ctx := by
  change (if e.untimed.ofEnv outside then none else some e.untimed.ctx) =
    if e.ofEnv outside then none else some e.ctx
  rw [ofEnv_untimed, ctx_untimed]

/-- The shown flag of the send at `p0` is true at every prefix. -/
theorem shown_send (s : List Ev) :
    (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none s = true := rfl

/-- The shown flag of a not-reading tick at `p0` is false at every prefix. -/
theorem shown_tick_false (s : List Ev) (d : Nat) :
    (Ev.tick 0 d false).shown (fun _ => false) none s = false := rfl

/-- The shown flag of a touch at `p0` is false at every prefix. -/
theorem shown_touch (s : List Ev) (cell w : Nat) :
    (Ev.touch 0 cell w).shown (fun _ => false) none s = false := rfl

/-- The shown flag of an answer at `p0` is true at every prefix. -/
theorem shown_recv (s : List Ev) (m : Message) :
    (Ev.recv 0 m).shown (fun _ => false) none s = true := rfl

/-- The shown flag of a transient run is false at every prefix. -/
theorem shown_spec (s : List Ev) (pc n cell w : Nat) (sc : List TChoice) (ds : Nat) :
    (Ev.spec 0 pc n cell w sc ds).shown (fun _ => false) none s = false := rfl

/-- The shown flag of a crash is true at every prefix. -/
theorem shown_crash (s : List Ev) :
    Ev.crash.shown (fun _ => false) none s = true := rfl

/-- The shown flag of noise is true at every prefix. -/
theorem shown_noise (s : List Ev) (cell w : Nat) :
    (Ev.noise cell w).shown (fun _ => false) none s = true := rfl

/-- The shown flag of a write-back is true at every prefix. -/
theorem shown_writeBack (s : List Ev) (l : Nat) :
    (Ev.writeBack l).shown (fun _ => false) none s = true := rfl

/-- A crash-free list folded from `true` by the `openInstr` step stays `true`: only a crash
    closes the instruction, every other step keeps or opens it. -/
theorem foldl_openInstr_true : ∀ (l : List Ev), (∀ e ∈ l, e ≠ .crash) →
    l.foldl (fun st e => match e with
      | .touch .. => st
      | .tick c' _ _ => if c' == 0 && !((fun _ => false) 0) then true else st
      | .crash => false
      | .recv .. | .spec .. | .glitch .. | .fault .. | .noise .. | .writeBack .. => st
      | _ => if e.ctx == 0 && !e.ofEnv (fun _ => false) then true else st) true = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons e l ih =>
    intro hcrash
    have he : e ≠ .crash := hcrash e List.mem_cons_self
    have hl : ∀ e' ∈ l, e' ≠ .crash :=
      fun e' hm => hcrash e' (List.mem_cons_of_mem e hm)
    simp only [List.foldl_cons]
    convert ih hl using 2
    by_cases heq : e = .crash
    · exact absurd heq he
    · cases e <;> first
        | exact absurd rfl heq
        | rfl
        | (split <;> first | rfl | contradiction | (split <;> rfl))

/-- Appending a list continues the `openInstr` fold from the open state of the prefix. -/
theorem openInstr_append (outside : Ctx → Bool) (c : Ctx) (s t : List Ev) :
    openInstr outside (s ++ t) c =
      t.foldl (fun st e => match e with
        | .touch .. => st
        | .tick c' _ _ => if c' == c && !outside c then true else st
        | .crash => false
        | .recv .. | .spec .. | .glitch .. | .fault .. | .noise .. | .writeBack .. => st
        | _ => if e.ctx == c && !e.ofEnv outside then true else st) (openInstr outside s c) := by
  unfold openInstr
  rw [List.foldl_append] <;> rfl

/-- A list with a crash-free tail after a send of context `0` keeps the instruction open: the
    fold stands at `true` from the send on. -/
theorem openInstr_append_send {s0 rest : List Ev}
    (hcrash : ∀ e ∈ rest, e ≠ .crash) :
    openInstr (fun _ => false) (s0 ++ [Ev.send 0 ⟨0, 0, 0⟩ 0 false none] ++ rest) 0 = true := by
  rw [openInstr_append, openInstr_append]
  simp only [List.foldl_cons, List.foldl_nil]
  exact foldl_openInstr_true rest hcrash

end Gabbro.Core.Goal
