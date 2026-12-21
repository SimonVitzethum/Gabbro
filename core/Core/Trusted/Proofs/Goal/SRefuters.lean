module

public import Core.Trusted.Goal.StatementNonVacuous3
public import Core.Trusted.Platform.S.Machine

/- Satisfiability of the S conjuncts added for the R13S repairs (`Goal.StatementNonVacuous3`):
   the memory-trap refuter (a load outside every mapped range traps and breaks `MemSafe`), the
   signal-interrupt and `-EFAULT` occurrences, and the S image-closure refuter — each on a dummy
   model whose image is the one or two instructions the step needs, as in `Goal.Lengths`. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- A dummy model whose S image is the template `tmpl` at address `0` (and nothing else). -/
def sDummy (tmpl : List (SInstr × Option SOp)) : CodeModel :=
  { elaborate := fun _ => ⟨fun _ => none, fun _ => 0⟩,
    accepts := fun _ => false, siteOf := fun _ _ => none,
    srules := ⟨fun _ => [""], fun _ => tmpl⟩ }

/-- Satisfiable: the memory-trap refuter — a load outside every mapped range traps (`SStep.memTrap`)
    and the one-step trace is not `MemSafe`. -/
theorem memTrap_refuter_erfuellbar :
    ∃ (M : CodeModel) (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k : Nat)
      (st : S.SState) (t : S.Thread) (o : S.Mem) (d : S.GReg),
      S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.trap k) ∧ st.threads k = some t ∧
      (M.simage p).code t.rip = some (.load d o) ∧ S.badAddr st (t.addr o) ∧
      ¬ S.MemSafe tr (M.simage p) := by
  set M : CodeModel := sDummy [(.load .rax ⟨.rax, 0⟩, none)] with hM
  have hbad : badAddr (SState.start genericOs)
      ((Thread.start genericOs.startRegs genericOs.startFlags).addr ⟨.rax, 0⟩) :=
    Or.inr fun ⟨b, len, hb, hle, hlt⟩ => List.not_mem_nil hb
  have hstep : SStep (M.simage "").code genericOs shwZero (SState.start genericOs) (.trap 0)
      (let dm := drainAll 0 (Thread.start genericOs.startRegs genericOs.startFlags).buf
        (SState.start genericOs).mem (SState.start genericOs).stale
       ⟨fun j => ((SState.start genericOs).threads j).map fun u => { u with
          done := true, buf := if j = 0 then [] else u.buf,
          reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, (SState.start genericOs).durable,
         dm.2, (SState.start genericOs).starts, (0, 0), (SState.start genericOs).flushing,
         (SState.start genericOs).mapped, [], (SState.start genericOs).hist, [], []⟩) :=
    SStep.memTrap rfl rfl rfl rfl (Or.inl ⟨.rax, rfl⟩) hbad List.not_mem_nil
  refine ⟨M, "", genericOs, shwZero, [(SState.start genericOs, S.SEv.trap 0)], 0, 0,
    SState.start genericOs, Thread.start genericOs.startRegs genericOs.startFlags, ⟨.rax, 0⟩, .rax,
    ⟨⟨_, SRun.cons hstep (SRun.nil _)⟩, ?_⟩, rfl, rfl, rfl, hbad, ?_⟩
  · constructor
    · intro i s party a v h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h; cases h2
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
    · intro i s party a h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h; cases h2
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
  · intro h5
    exact h5.2.2.2.2.2.2.2.2.1 0 _ 0 rfl

/-- Satisfiable: a signal ends a blocking call — the first thread waits at the blocking input call
    and is then interrupted (`SStep.wait`, then `SStep.intr`), an occurrence in a run. -/
theorem intr_refuter_erfuellbar :
    ∃ (M : CodeModel) (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k : Nat)
      (st : S.SState),
      os.signals = true ∧ S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.intr k) := by
  set M : CodeModel := sDummy [(SInstr.syscall, none)] with hM
  set s1 : SState := { SState.start genericOs with
    threads := fun j => if j = 0 then
      some { Thread.start genericOs.startRegs genericOs.startFlags with blocked := true }
      else (SState.start genericOs).threads j } with hs1
  have hwait : SStep (M.simage "").code genericOs shwZero (SState.start genericOs) (.wait 0) s1 :=
    SStep.wait rfl rfl rfl rfl rfl List.not_mem_nil
  have hintr : SStep (M.simage "").code genericOs shwZero s1 (.intr 0)
      ⟨fun j => if j = 0 then some
        { (((Thread.start genericOs.startRegs genericOs.startFlags).set .rax
            (wordMod - 4)).set .rcx (shwZero.retAddr 1)).set .r11
            (shwZero.rflags genericOs.startFlags)).next with blocked := false } else s1.threads j,
        s1.mem, s1.durable, s1.stale, s1.starts, s1.quot, s1.flushing, s1.mapped,
        s1.offer.erase (0, 0), s1.hist, s1.stopping, s1.aliases⟩ :=
    SStep.intr rfl rfl rfl rfl rfl rfl List.not_mem_nil
  refine ⟨M, "", genericOs, shwZero, [(SState.start genericOs, S.SEv.wait 0), (s1, S.SEv.intr 0)],
    1, 0, s1, rfl, ⟨⟨_, SRun.cons hwait (SRun.cons hintr (SRun.nil _))⟩, ?_⟩, rfl⟩
  constructor
  · intro i s party a v h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h; cases h2
    | succ i =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h; cases h2
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h
        cases h
  · intro i s party a h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h; cases h2
    | succ i =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨-, h2⟩ := h; cases h2
      | succ i =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at h
        cases h

/-- Satisfiable: `-EFAULT` — a call reading a range outside every mapped range (none mapped) is
    answered `2 ^ 64 - 14` with no stores, an occurrence in a run. -/
theorem efault_refuter_erfuellbar :
    ∃ (M : CodeModel) (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i k n a len : Nat)
      (st : S.SState) (args : List Nat),
      S.Runs (M.simage p) os hw tr ∧
      tr[i]? = some (st, S.SEv.call k n args (2 ^ 64 - 14) []) ∧
      (M.simage p).io.reads n args = some (a, len) ∧ S.covered st.mapped a len = false := by
  set M : CodeModel := sDummy [(SInstr.syscall, none)] with hM
  set s1 : SState := { SState.start genericOs with
    threads := fun j => if j = 0 then
      some ((Thread.start genericOs.startRegs genericOs.startFlags).set .rax 1) else none } with hs1
  have hpos : (0 : Nat) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by omega) (Nat.le_self_pow (Nat.ne_of_gt (by omega : 64 > 0)) 2)
  have hcall : SStep (M.simage "").code genericOs shwZero s1
      (.call 0 1 [0, 0, 0, 0, 0, 0] (2 ^ 64 - 14) []) (callState genericOs shwZero s1 0
        ((Thread.start genericOs.startRegs genericOs.startFlags).set .rax 1) (2 ^ 64 - 14) []) := by
    refine @SStep.call _ genericOs shwZero _ 0 (2 ^ 64 - 14)
      ((Thread.start genericOs.startRegs genericOs.startFlags).set .rax 1) []
      rfl rfl rfl ?_ ?_ ?_ ?_ (Nat.sub_lt hpos (by decide)) ?_ ?_ List.not_mem_nil
    · show genericOs.stops 1 [0, 0, 0, 0, 0, 0] ≠ some 0
      change (if (1 : Nat) = 8 then some ([0, 0, 0, 0, 0, 0].getD 0 0) else none) ≠ some 0
      rw [if_neg (by decide : ¬ ((1 : Nat) = 8))]
      intro h; cases h
    · intro h
      change (if (1 : Nat) = 3 then some ([0, 0, 0, 0, 0, 0].getD 0 0, [0, 0, 0, 0, 0, 0].getD 1 0)
        else none).isSome = true at h
      rw [if_neg (by decide : ¬ ((1 : Nat) = 3))] at h; cases h
    · intro n h
      change (none : Option Nat) = some n at h; cases h
    · intro hb; change (false = true) at hb; cases hb
    · intro p hp; cases hp
    · refine ⟨rfl, ?_⟩
      rw [if_neg (by decide : ¬ ((1 : Nat) = 0)), if_pos rfl]
  refine ⟨M, "", genericOs, shwZero,
    [(s1, S.SEv.call 0 1 [0, 0, 0, 0, 0, 0] (2 ^ 64 - 14) [])], 0, 0, 1, 0, 0, s1,
    [0, 0, 0, 0, 0, 0], ⟨⟨_, SRun.cons hcall (SRun.nil _)⟩, ?_⟩, rfl, rfl, rfl⟩
  constructor
  · intro i s party a v h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h; cases h2
    | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
  · intro i s party a h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, h2⟩ := h; cases h2
    | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

/-- Satisfiable: S image closure is not vacuous — a one-instruction image whose reachable address
    `1` holds no code word is not closed. -/
theorem codeClosed_refuter_erfuellbar :
    ∃ (M : CodeModel) (p : String), ¬ M.accepts p ∧ ¬ S.codeClosed (M.simage p).code := by
  set M : CodeModel := sDummy [(.movRI .rax 0, none)] with hM
  refine ⟨M, "", by intro h; cases h, ?_⟩
  intro hclosed
  have hreach : Reachable (M.simage "").code 1 :=
    Reachable.step Reachable.start (by
      change (1 : Nat) ∈ SInstr.succs 0 (.movRI .rax 0)
      exact List.mem_cons_self 1 [])
  obtain ⟨i, hi, -⟩ := hclosed 1 hreach
  have hnone : (M.simage "").code 1 = none := by
    change (((M.srules.code "")[1]?).map Prod.fst) = none
    rfl
  rw [hnone] at hi; cases hi

end Gabbro.Core.Goal
