module

public import Core.Trusted.Proofs.K3.HardwareChoice
public import Core.Trusted.Platform.S.Rules
public import Core.Trusted.Platform.S.Relational
public import Core.Trusted.Platform.S.Live
public import Core.Trusted.Platform.S.Prob
public import Core.Trusted.Proofs.Ideal.Lawful

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The runs of machine S for the image of `p0` (assignment A8): the code and contract facts of the image,
  the reachable-state invariant under a hardware `hwOkS` admits and a host `OsOk` keeps, and the
  classification of every S step from such a state (`s_step_class`) and of every step of such a run
  (`s_run_class`). The only thread is thread `0`, at an address of the eight template instructions,
  with the argument registers the template has written on its way to the output call at address `6`;
  the buffer is always empty, no thread is blocked or done, no flush is outstanding and nothing is
  mapped. Faults and processor glitches are excluded by the hardware rows, traps and flushes by the
  code form, waits and offers because the call at address `6` is call `1`, which the generic contract
  does not block, and spawn, exit and stop calls because the only call ever made is call `1`. Outside
  writes and reads are steps of the machine, but no run along which the outside keeps its windows
  contains one: `p0` declares no outside party and no device.
-/

/-- The code of the image of `p0` on S, at every address: the six register moves, the output call and
    the jump back to the start, then nothing. -/
theorem p0_simage_code_table : ∀ a, (M0.simage p0).code a =
    if a = 0 then some (.movRI .rdx 0)
    else if a = 1 then some (.movRI .rdi 0)
    else if a = 2 then some (.movRI .rsi 0)
    else if a = 3 then some (.movRI .rcx 0)
    else if a = 4 then some (.movRI .r8 0)
    else if a = 5 then some (.movRI .rax 1)
    else if a = 6 then some .syscall
    else if a = 7 then some (.jmp 0)
    else none := by
  intro a
  by_cases h8 : 8 ≤ a
  · rw [p0_simage.2.2.2.1 a h8]
    simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega,
      show a ≠ 3 by omega, show a ≠ 4 by omega, show a ≠ 5 by omega, show a ≠ 6 by omega,
      show a ≠ 7 by omega, ↓reduceIte]
  · have ha : a < 8 := by omega
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [srules0_image_code] <;> rfl

/-- Every instruction of the image of `p0` is a move, the call or the jump back, at its address. -/
theorem p0_simage_code_cases : ∀ a i, (M0.simage p0).code a = some i →
    (a = 0 ∧ i = .movRI .rdx 0) ∨ (a = 1 ∧ i = .movRI .rdi 0) ∨
    (a = 2 ∧ i = .movRI .rsi 0) ∨ (a = 3 ∧ i = .movRI .rcx 0) ∨
    (a = 4 ∧ i = .movRI .r8 0) ∨ (a = 5 ∧ i = .movRI .rax 1) ∨
    (a = 6 ∧ i = .syscall) ∨ (a = 7 ∧ i = .jmp 0) := by
  intro a i hi
  rw [p0_simage_code_table] at hi
  by_cases h0 : a = 0
  · subst h0
    simp only [↓reduceIte, Option.some.injEq] at hi
    exact Or.inl ⟨rfl, hi.symm⟩
  · by_cases h1 : a = 1
    · subst h1
      simp only [h0, ↓reduceIte, Option.some.injEq] at hi
      exact Or.inr (Or.inl ⟨rfl, hi.symm⟩)
    · by_cases h2 : a = 2
      · subst h2
        simp only [h0, h1, ↓reduceIte, Option.some.injEq] at hi
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))
      · by_cases h3 : a = 3
        · subst h3
          simp only [h0, h1, h2, ↓reduceIte, Option.some.injEq] at hi
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))
        · by_cases h4 : a = 4
          · subst h4
            simp only [h0, h1, h2, h3, ↓reduceIte, Option.some.injEq] at hi
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))
          · by_cases h5 : a = 5
            · subst h5
              simp only [h0, h1, h2, h3, h4, ↓reduceIte, Option.some.injEq] at hi
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩)))))
            · by_cases h6 : a = 6
              · subst h6
                simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, Option.some.injEq] at hi
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hi.symm⟩))))))
              · by_cases h7 : a = 7
                · subst h7
                  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, Option.some.injEq] at hi
                  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hi.symm⟩))))))
                · simp only [h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte] at hi
                  cases hi

/-- The image of `p0` holds an instruction at every address up to `7`. -/
theorem p0_simage_code_some {a : Nat} (ha : a ≤ 7) : ∃ i, (M0.simage p0).code a = some i := by
  have hcases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have htab := p0_simage_code_table a
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, htab⟩

/-- The image of `p0` carries no marks: every annotation is `none`, so no step of a run realises an
    operation of the language. -/
theorem p0_simage_ann_none : ∀ a, (M0.simage p0).ann a = none := by
  intro a
  have hmem : ∀ x ∈ p0Template, x.2 = none := by
    intro x hx
    simp only [p0Template, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  show (((srules0.code p0)[a]?).bind Prod.snd) = none
  rw [srules0_code_p0]
  cases h : p0Template[a]? with
  | none => rfl
  | some x =>
      have hx : x ∈ p0Template := List.mem_iff_getElem?.2 ⟨a, h⟩
      show x.2 = none
      exact hmem x hx

/-- One is below `2 ^ 64`. -/
theorem one_lt_two_pow64 : (1 : Nat) < 2 ^ 64 := by
  have h63 : (0 : Nat) < 2 ^ 63 := pow_pos (show (0 : Nat) < 2 by omega) 63
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
  omega

/-- Every instruction of the image of `p0` has an encoding. -/
theorem p0_simage_encodable : ∀ a i, (M0.simage p0).code a = some i → i.encodable = true := by
  intro a i hi
  obtain (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) :=
    p0_simage_code_cases a i hi <;>
    simp only [SInstr.encodable, decide_eq_true_eq] <;>
    first
      | exact pow_pos (show (0 : Nat) < 2 by omega) 64
      | exact one_lt_two_pow64

/-- The word of `0` is `0`. -/
theorem word_zero : S.word 0 = 0 := Nat.zero_mod _

/-- The word of `1` is `1`. -/
theorem word_one : S.word 1 = 1 := by
  exact Nat.mod_eq_of_lt one_lt_two_pow64

/-- A hardware `hwOkS` admits for `p0` faults in neither memory nor the processor, holds a bounded
    store buffer, maps pages of `4096` bytes and confines no party. -/
theorem p0_hwOkS_facts {hw : S.SHw} (hhw : M0.hwOkS p0 hw) :
    hw.cpuFaults = false ∧ hw.faults = false ∧ (∃ n, hw.bufLimit = some n) ∧
    hw.pageBytes = 4096 ∧ ∀ c, hw.confined c = false := by
  obtain ⟨h, hrows, -, -, -, -, -, hpb, -, hfimpl, -, -, -, -, -, -, -, hcpu, -, -, hbuf, hconf, -⟩ := hhw
  have hcpuF : hw.cpuFaults = false :=
    hcpu ⟨7, by rw [p0_rowsOfS]; exact List.mem_cons_self, rfl⟩
  have h3 : h.faults = false := hrows 3 (by rw [p0_rowsOfS]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hfaults : hw.faults = false := by
    cases hf : hw.faults with
    | false => rfl
    | true =>
        have hcontra := hfimpl hf
        rw [h3] at hcontra
        change (false = true) at hcontra
        cases hcontra
  refine ⟨hcpuF, hfaults, hbuf, hpb, fun c => ?_⟩
  cases hc : hw.confined c with
  | false => rfl
  | true =>
      obtain ⟨i, hi, hm, -⟩ := (hconf c).1 hc
      rw [p0_rowsOfS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> omega

/-- The host classification of call `1` under the contract of `p0` is the generic output call. -/
theorem p0_io_one : (M0.simage p0).io.output 1 = (fun args => some (args.getD 0 0, args.getD 1 0,
    args.getD 2 0)) ∧ (M0.simage p0).io.input 1 = (fun _ => none) ∧
    (∀ args, (M0.simage p0).io.fills 1 args = none) ∧
    (∀ args, (M0.simage p0).io.blocks 1 args = false) ∧
    (∀ args, (M0.simage p0).io.grants 1 args = none) ∧
    (∀ args, (M0.simage p0).io.revokes 1 args = none) ∧
    (∀ args r, (M0.simage p0).io.maps 1 args r = none) ∧
    (∀ args, (M0.simage p0).io.reads 1 args = some (args.getD 3 0, args.getD 4 0)) ∧
    (M0.simage p0).io.payloadArg 1 = some 2 ∧ ∀ args, ¬ (M0.simage p0).io.mapsKind 1 args := by
  have hio : (M0.simage p0).io = S.genericContract.io := p0_scontract.1
  refine ⟨?_, ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_,
    ?_, ?_⟩ <;> rw [hio]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · intro args h
    rcases h with h | h <;> cases h

/-- A host keeping the contract of `p0` answers call `1` only with the empty list of stores: the
    contract's `fills` is nowhere. -/
theorem p0_os_call1_ps_nil {os : S.Os} (hos : S.OsOk (M0.scontract p0) os) :
    ∀ hist args view mapped r ps, os.answer hist 1 args view mapped r ps → ps = [] := by
  intro hist args view mapped r ps hans
  cases ps with
  | nil => rfl
  | cons p ps =>
      obtain ⟨-, -, a, len, hfills, -, -⟩ := hos.stores hist 1 args view mapped r (p :: ps) hans p (by
        simp only [List.mem_cons, eq_self_iff_true, true_or])
      have hio : (M0.scontract p0).io = S.genericContract.io := p0_scontract.1
      rw [hio] at hfills
      change (none : Option (Nat × Nat)) = some (a, len) at hfills
      cases hfills

/-- A host keeping the contract of `p0` neither starts a thread for call `1`, nor ends the calling
    thread, nor forces a thread out, nor blocks, nor maps. -/
theorem p0_os_call1 {os : S.Os} (hos : S.OsOk (M0.scontract p0) os) :
    (∀ args, os.spawn 1 args = none) ∧ (∀ args k, os.stops 1 args ≠ some k) ∧
    os.exits 1 = false ∧ (∀ args, os.blocks 1 args = false) ∧
    (∀ args r, os.maps 1 args r = none) := by
  have hio : (M0.scontract p0).io = S.genericContract.io := p0_scontract.1
  have hstop : (M0.scontract p0).io.stops 1 = false := by
    rw [hio]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro args
    cases hsp : os.spawn 1 args with
    | none => rfl
    | some e =>
        obtain ⟨e1, e2⟩ := e
        have h1 := hos.spawns 1 args e1 e2 hsp
        rw [p0_scontract.2.1] at h1
        cases h1.1
  · intro args k hk
    have h1a := ((hos.stops 1 args k).1 hk).1
    rw [hstop] at h1a
    cases h1a
  · cases he : os.exits 1 with
    | false => rfl
    | true =>
        have h1 := (hos.exits 1).1 he
        rw [p0_scontract.2.2.1] at h1
        change (1 = 4) at h1
        cases h1
  · intro args
    rw [hos.blocksAgree, hio]
    rfl
  · intro args r
    rw [hos.mapsAgree, hio]
    rfl

/-- The reachable-state invariant for runs of the image of `p0`: only thread `0` exists, not done, not
    blocked, with an empty buffer, at an address of the template, its argument registers as written on
    the way to the call (the return register `rcx` is free only past the call, at address `7`), no flush
    outstanding and nothing mapped. -/
def p0Inv (s : S.SState) : Prop :=
  (∀ j, j ≠ 0 → s.threads j = none) ∧
  (∀ t, s.threads 0 = some t → t.entry = 0 ∧ t.done = false ∧ t.blocked = false ∧ t.buf = [] ∧
    t.rip ≤ 7 ∧ (1 ≤ t.rip → t.reg .rdx = 0) ∧ (2 ≤ t.rip → t.reg .rdi = 0) ∧
    (3 ≤ t.rip → t.reg .rsi = 0) ∧ (4 ≤ t.rip → t.rip ≤ 6 → t.reg .rcx = 0) ∧
    (5 ≤ t.rip → t.reg .r8 = 0) ∧ (t.rip = 6 → t.reg .rax = 1)) ∧
  s.flushing = [] ∧ s.mapped = [] ∧ s.stopping = []

/-- The classification of a step from a state satisfying `p0Inv`: an execution of a move or of the jump
    back by thread `0`, the output call `1` of thread `0` with channel, question, payload and the last
    argument `0` and no stores, a transient run or a sample of thread `0`, a crash, a write or read of
    the outside, or an eviction. Every other form of step is excluded. -/
def sClassP0 (e : S.SEv) : Prop :=
  match e with
  | .exec k rip => k = 0 ∧ ((∃ d imm, (M0.simage p0).code rip = some (.movRI d imm)) ∨
      (rip = 7 ∧ (M0.simage p0).code rip = some (.jmp 0)))
  | .call k n args r ps => k = 0 ∧ n = 1 ∧ ps = [] ∧ args.getD 0 0 = 0 ∧ args.getD 1 0 = 0 ∧
      args.getD 2 0 = 0 ∧ args.getD 4 0 = 0
  | .spec k _ _ => k = 0
  | .sampled _ _ => True
  | .crash => True
  | .outside _ _ _ => True
  | .outsideRead _ _ => True
  | .evict _ => True
  | _ => False

/-- The start state satisfies the invariant. -/
theorem p0_inv_start (os : S.Os) : p0Inv (S.SState.start os) := by
  refine ⟨fun j hj => ?_, fun t ht => ?_, rfl, rfl, rfl⟩
  · show (if j = 0 then some (S.Thread.start os.startRegs os.startFlags) else none) = none
    rw [if_neg hj]
  · have ht0 : t = S.Thread.start os.startRegs os.startFlags := by
      have h0 : (S.SState.start os).threads 0 =
          some (S.Thread.start os.startRegs os.startFlags) := rfl
      rw [h0] at ht
      cases ht
      rfl
    subst ht0
    have hrip0 : (S.Thread.start os.startRegs os.startFlags).rip = 0 := rfl
    have hvac1 : ¬ (1 ≤ (S.Thread.start os.startRegs os.startFlags).rip) := by
      rw [hrip0]
      omega
    have hvac2 : ¬ (2 ≤ (S.Thread.start os.startRegs os.startFlags).rip) := by
      rw [hrip0]
      omega
    have hvac3 : ¬ (3 ≤ (S.Thread.start os.startRegs os.startFlags).rip) := by
      rw [hrip0]
      omega
    have hvac4 : ¬ (4 ≤ (S.Thread.start os.startRegs os.startFlags).rip) := by
      rw [hrip0]
      omega
    have hvac5 : ¬ (5 ≤ (S.Thread.start os.startRegs os.startFlags).rip) := by
      rw [hrip0]
      omega
    have hvac6 : ¬ ((S.Thread.start os.startRegs os.startFlags).rip = 6) := by
      rw [hrip0]
      omega
    exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le 7, fun h => absurd h hvac1, fun h => absurd h hvac2,
      fun h => absurd h hvac3, fun h _ => absurd h hvac4, fun h => absurd h hvac5,
      fun h => absurd h hvac6⟩


end Gabbro.Core.Goal
