module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.DeclFacts
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The instructions the templates use: register moves with small immediates, arithmetic,
    comparison, jumps and the system call. -/
def RegInstr (i : S.SInstr) : Prop :=
  (∃ d n, n < 2 ^ 64 ∧ i = .movRI d n) ∨ (∃ d s, i = .movRR d s) ∨
  (∃ o d s, i = .alu o d s) ∨ (∃ a b, i = .cmp a b) ∨ (∃ t, i = .jmp t) ∨
  (∃ cc t, i = .jcc cc t) ∨ i = .syscall

/-- Every template instruction is encodable. -/
theorem regInstr_encodable {i : S.SInstr} (hi : RegInstr i) : i.encodable = true := by
  rcases hi with ⟨d, n, hn, rfl⟩ | ⟨d, s, rfl⟩ | ⟨o, d, s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨t, rfl⟩ |
    ⟨cc, t, rfl⟩ | rfl
  · simp only [S.SInstr.encodable, decide_eq_true_eq]
    exact hn
  all_goals rfl

/-- Executing a template instruction keeps the entry, buffer, done and blocked flags, and
    writes no memory. -/
theorem exec_props {hw : S.SHw} {st : Nat} {m : S.Bytes} {t t' : S.Thread} {i : S.SInstr}
    {m' : S.Bytes} (hi : RegInstr i) (h : S.Exec hw st m t i t' m') :
    t'.entry = t.entry ∧ t'.buf = t.buf ∧ t'.done = t.done ∧ t'.blocked = t.blocked ∧
    m' = m := by
  rcases hi with ⟨d, n, -, rfl⟩ | ⟨d, s, rfl⟩ | ⟨o, d, s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨t, rfl⟩ |
    ⟨cc, t, rfl⟩ | rfl
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h with
    | jccTaken _ hcc => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | jccNext hcc => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases h

/-- The thread after a call of thread `0` in a state with only thread `0`, at a call number
    `0`, `1` or `4`: the caller advances, ends exactly for the exit call, is unblocked, keeps
    every register but `rax`, `rcx`, `r11` and its flags, and no other thread appears. -/
theorem call_props {img : S.SImage} {os : S.Os} {hw : S.SHw} {s s' : S.SState}
    {t : S.Thread} {r : Nat} {ps : List S.Pending}
    (hos : S.OsOk S.genericContract os) (hio : img.io = S.genericContract.io)
    (honly : ∀ j, j ≠ 0 → s.threads j = none) (ht0 : s.threads 0 = some t)
    (hn : t.reg .rax = 0 ∨ t.reg .rax = 1 ∨ t.reg .rax = 4)
    (hcall : S.SStep img.code os hw s (.call 0 (t.reg .rax) t.args r ps) s') :
    ∃ t', s'.threads 0 = some t' ∧ t'.entry = t.entry ∧ t'.rip = t.rip + 1 ∧
      t'.done = decide (t.reg .rax = 4) ∧ t'.blocked = false ∧ t'.buf = t.buf ++ ps ∧
      t'.flags = t.flags ∧ t'.reg .rax = S.word r ∧
      (∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → t'.reg q = S.word (t.reg q)) ∧
      (∀ j, j ≠ 0 → s'.threads j = none) := by
  have hexits : os.exits (t.reg .rax) = decide (t.reg .rax = 4) := by
    by_cases h4 : t.reg .rax = 4
    · rw [h4]
      exact (hos.exits 4).mpr rfl
    · have hd : decide (t.reg .rax = 4) = false := by
        simp only [decide_eq_false_iff_not]
        exact h4
      rw [hd]
      cases he : os.exits (t.reg .rax) with
      | false => rfl
      | true => exact absurd ((hos.exits _).mp he) h4
  have hspn : os.spawn (t.reg .rax) t.args = none := by
    cases hsp : os.spawn (t.reg .rax) t.args with
    | none => rfl
    | some e =>
        obtain ⟨h1, -, -⟩ := hos.spawns (t.reg .rax) t.args e.1 e.2 (by rw [hsp])
        rcases hn with h | h | h <;> rw [h] at h1 <;> cases h1
  have hstop : os.stops (t.reg .rax) t.args = none := by
    cases hst : os.stops (t.reg .rax) t.args with
    | none => rfl
    | some j =>
        obtain ⟨h1, -⟩ := (hos.stops (t.reg .rax) t.args j).mp (by rw [hst])
        change decide (t.reg .rax = 8) = true at h1
        simp only [decide_eq_true_eq] at h1
        rcases hn with h | h | h <;> rw [h] at h1 <;> cases h1
  have hmaps : os.maps (t.reg .rax) t.args r = none := by
    rw [hos.mapsAgree]
    rcases hn with h | h | h <;> rw [h] <;> rfl
  have hkeeps : ∀ q, os.callRegs (t.reg .rax) t.args t.reg t.flags q = t.reg q :=
    fun q => hos.keepsRegs (t.reg .rax) t.args t.reg t.flags q rfl
  have hkeepsF : os.callFlags (t.reg .rax) t.args t.reg t.flags = t.flags :=
    hos.keepsFlags (t.reg .rax) t.args t.reg t.flags rfl
  generalize hgen : S.SEv.call 0 (t.reg .rax) t.args r ps = e at hcall
  cases hcall with
  | exec => cases hgen
  | drain => cases hgen
  | call hthread _ _ _ _ _ _ _ _ _ _ =>
      simp only [S.SEv.call.injEq] at hgen
      obtain ⟨rfl, -, -, rfl, rfl⟩ := hgen
      rw [ht0] at hthread
      cases hthread
      refine ⟨_, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl, fun q hq1 hq2 hq3 => ?_,
        fun j hj => ?_⟩
      · simp only [S.callState, hstop, hspn, hmaps, hexits, S.SState.stopped]
      · simp only [S.callState, hstop, hspn, hmaps, S.SState.stopped]
      · simp only [S.callState, hstop, hspn, hmaps, hkeepsF, S.SState.stopped, S.Thread.next,
          S.Thread.set]
      · simp only [S.callState, hstop, hspn, hmaps, hkeeps, S.SState.stopped, S.Thread.set,
          S.Thread.next, hq1, hq2, hq3, ↓reduceIte]
      · simp only [S.callState, hstop, hspn, hmaps, hkeeps, S.SState.stopped, S.Thread.set,
          hj, honly j hj, ↓reduceIte, Option.map_none]
  | flush => cases hgen
  | evict => cases hgen
  | crash => cases hgen
  | fault => cases hgen
  | glitch => cases hgen
  | spec => cases hgen
  | outside => cases hgen
  | outsideRead => cases hgen
  | sampled => cases hgen
  | trap => cases hgen
  | flushDone => cases hgen
  | wait => cases hgen
  | splitTrap => cases hgen
  | outsideOffer => cases hgen
  | udTrap => cases hgen
  | stopNow => cases hgen

/-- A template instruction is no flush, division or locked memory instruction. -/
theorem regInstr_not_mem {i : S.SInstr} (hi : RegInstr i) :
    (∀ o, i ≠ .clflush o) ∧ (∀ r, i ≠ .div r) ∧ (∀ o r, i ≠ .xchg o r) ∧
    (∀ o r, i ≠ .cmpxchg o r) := by
  rcases hi with ⟨d, n, -, rfl⟩ | ⟨d, s, rfl⟩ | ⟨o, d, s, rfl⟩ | ⟨a, b, rfl⟩ | ⟨t, rfl⟩ |
    ⟨cc, t, rfl⟩ | rfl <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | exact fun _ _ h => by cases h
      | exact fun _ h => by cases h

/-- The classification of one step from a state with only thread `0` at a template
    instruction: a thread step of thread `0` (execute, call or wait), a crash, or no change to
end Gabbro.Core.Goal.M1
