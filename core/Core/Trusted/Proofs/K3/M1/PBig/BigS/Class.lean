module

public import Core.Trusted.Proofs.K3.M1.PBig.BigS.Facts4
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS.StepClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  The reachable-state invariant and step classification for runs of the image of `p_big`
  (assignment K3-W4, the weak form): only thread `0` exists, at an address of the template
  other than the unreachable division `8`, with `.rax` the call number staged at every call
  site it stands at, blocked only at the input call, and outstanding flushes at word-aligned
  addresses of thread `0`. A thread that ends by a trap satisfies the invariant through its
  cleared registers and empty buffer. Steps are classified by their event form; traps are not
  excluded here (that needs the guard-pc register facts of the `Swap` segment).
-/

/-- The call numbers of `bigCallTable` are among `0, 1, 2, 4, 7`. -/
theorem bigCallTable_num_cases {a n : Nat} (hp : (a, n) ∈ bigCallTable) :
    n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 7 := by
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp <;> injection hp with _ h2 <;> omega

/-- Every call number is a word. -/
theorem bigCallTable_num_lt {a n : Nat} (hp : (a, n) ∈ bigCallTable) : n < 2 ^ 64 := by
  have hpos : (0 : Nat) < 2 ^ 64 := pow_pos (by omega) 64
  have h := bigCallTable_num_cases hp
  omega

/-- The exit call site is the only call site with number `4`. -/
theorem bigCallTable_num4 {a n : Nat} (hp : (a, n) ∈ bigCallTable) (hn : n = 4) : a = 448 := by
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp <;> injection hp with h1 h2 <;>
    simp only [bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail] at h1 <;> omega

/-- The input call site is the only call site with number `0`. -/
theorem bigCallTable_num0 {a n : Nat} (hp : (a, n) ∈ bigCallTable) (hn : n = 0) : a = 437 := by
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp <;> injection hp with h1 h2 <;>
    simp only [bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail] at h1 <;> omega

/-- Every call site address is positive. -/
theorem bigCallTable_fst_pos {a n : Nat} (hp : (a, n) ∈ bigCallTable) : 0 < a := by
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp <;> injection hp with h1 h2 <;>
    simp only [bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail] at h1 <;> omega

/-- The addresses of the call table, as a disjunction of numerals. -/
theorem bigCallTable_fst_cases {a n : Nat} (hp : (a, n) ∈ bigCallTable) :
    a = 15 ∨ a = 31 ∨ a = 47 ∨ a = 78 ∨ a = 98 ∨ a = 104 ∨ a = 127 ∨ a = 153 ∨ a = 173 ∨
    a = 195 ∨ a = 217 ∨ a = 240 ∨ a = 262 ∨ a = 287 ∨ a = 308 ∨ a = 333 ∨ a = 348 ∨ a = 280 ∨
    a = 326 ∨ a = 384 ∨ a = 391 ∨ a = 437 ∨ a = 446 ∨
    a = 448 := by
  simp only [bigCallTable, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
  rcases hp with hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp | hp |
    hp | hp | hp | hp | hp | hp | hp | hp | hp <;> injection hp with h1 _ <;>
    simp only [bigOffBranch, bigOffCryptoWrap, bigOffAllocFree1, bigOffAllocFail, bigOffAccess, bigOffSwap,
      bigOffAllocFree2, bigOffQuarantine, bigOffErase, bigOffPersist, bigOffProtect,
      bigOffRevoke, bigOffGrant, bigOffShare, bigOffCtEq, bigOffReleased, bigOffHash,
      bigOffMac, bigOffFence, bigOffLock, bigOffMark, bigOffAssert, bigOffSwitch,
      bigOffAuth, bigOffTail] at h1 <;> omega

/-- No call site follows another call site. -/
theorem bigCallTable_succ_not_mem {a n : Nat} (hp : (a, n) ∈ bigCallTable) :
    ∀ {b m : Nat}, (b, m) ∈ bigCallTable → b ≠ a + 1 := by
  intro b m hq hcontra
  have ha := bigCallTable_fst_cases hp
  have hb := bigCallTable_fst_cases hq
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every jump target is below the template length, not the division address `8` and not the
    input call site `437`. -/
theorem bigTargets_facts {t : Nat} (ht : t ∈ bigJumpTargets) :
    t < 449 ∧ t ≠ 8 ∧ t ≠ 437 := by
  simp only [bigJumpTargets, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
      exact ⟨by omega, by omega, by omega⟩

/-- The contract projections of a text selecting the generic contract (os `0`): the
    generic io with its spawn and exit calls, stated generically over the text. -/
theorem scontract_generic_facts {M : CodeModel} {p : String} (hos : osOfText p = 0)
    (hdur : durableOfText p = none) :
    (M.scontract p).io = S.genericContract.io ∧
    (M.scontract p).spawnCall = 3 ∧ (M.scontract p).exitCall = 4 ∧
    (∀ x, (M.scontract p).persistent x = false) := by
  show (M.scontract p).io = S.genericContract.io ∧ _
  unfold CodeModel.scontract
  rw [hos, hdur]
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- The contract `p_big` selects is the generic one (text fact `osOfText p_big = 0`). -/
theorem big_scontract_facts {M : CodeModel} :
    (M.scontract p_big).io = S.genericContract.io ∧
    (M.scontract p_big).spawnCall = 3 ∧ (M.scontract p_big).exitCall = 4 := by
  have hos : osOfText p_big = 0 := pBig_text.2.2.1
  have hdur : durableOfText p_big = none := pBig_text.2.2.2.2
  have hf : (rowsOfText p_big).contains 17 = false := by
    rw [pBig_text.2.1]; rfl
  have hs19 : (rowsOfText p_big).contains 19 = false := by
    rw [pBig_text.2.1]; rfl
  simp only [CodeModel.scontract, hos, hdur, S.osCatalogue, Option.getD_some,
    S.genericContract, hf, hs19]
  exact ⟨True.intro, True.intro, True.intro⟩

/-- The hardware facts of `hwOkS` for `p_big` that the classification needs: no processor
    faults and a bounded store buffer. -/
theorem big_hwOkS_facts {M : CodeModel} {hw : S.SHw} (hhw : M.hwOkS p_big hw) :
    hw.cpuFaults = false ∧ ∃ n, hw.bufLimit = some n := by
  obtain ⟨h, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hcpu, _, _, hbuf, _⟩ := hhw
  have h7 : 7 ∈ M.rowsOfS p_big := by
    rw [CodeModel.rowsOfS, CodeModel.rowsOf, pBig_text.2.1]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  exact ⟨hcpu ⟨7, h7, rfl⟩, hbuf⟩

/-- The reachable-state invariant for runs of the image of `p_big`: only thread `0`, entry `0`,
    at a template address other than `8`, `.rax` staged at call sites while not done, blocked
    only at the input call `437`, and word-aligned flushes of thread `0`. -/
def bigInv (s : S.SState) : Prop :=
  (∀ j, j ≠ 0 → s.threads j = none) ∧
  (∀ t, s.threads 0 = some t → t.entry = 0 ∧ t.rip ≤ 449 ∧ t.rip ≠ 8 ∧
    (t.done = false → ∀ p ∈ bigCallTable, t.rip = p.1 → t.reg .rax = p.2) ∧
    (t.blocked = true → t.rip = 437) ∧
    (t.done = true → t.rip = 449 ∨ ((∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.buf = []))) ∧
  (∀ x ∈ s.flushing, x.1 = 0 ∧ x.2 % 8 = 0) ∧ s.stopping = []

/-- The classification of a step event of the image of `p_big` (weak form: traps admitted). -/
def bigClass : S.SEv → Prop
  | .exec k rip => k = 0 ∧ rip ≠ 8
  | .drain k _ => k = 0
  | .call k n _ _ _ => k = 0 ∧ ∃ p ∈ bigCallTable, n = p.2
  | .flush k _ => k = 0
  | .evict _ => True
  | .crash => True
  | .fault _ _ => True
  | .glitch _ _ _ => False
  | .spec k _ _ => k = 0
  | .outside _ _ _ => True
  | .outsideRead _ _ => True
  | .sampled _ _ => True
  | .trap k => k = 0
  | .flushDone _ _ => True
  | .wait k => k = 0
  | .offer k _ => k = 0
  | .stopNow j _ => j = 0

/-- The instruction at address `7` of the image is the jump over the division gadget. -/
theorem big_code7 {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate) :
    (M.simage p_big).code 7 = some (S.SInstr.jmp 9) := by
  rw [k3m1_big_image_code hS hT]
  show (bigTemplate[bigOffBranch + 7]?).map Prod.fst = some (S.SInstr.jmp 9)
  rw [big_slice_branch 7 (by omega)]
  rfl

/-- Every instruction of the image at an address is a template instruction. -/
theorem big_code_mem {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate) {a : Nat} {i : S.SInstr}
    (h : (M.simage p_big).code a = some i) : ∃ o, (i, o) ∈ bigTemplate := by
  rw [k3m1_big_image_code hS hT] at h
  cases hg : bigTemplate[a]? with
  | none =>
      simp only [hg, Option.map_none] at h
      cases h
  | some x =>
      obtain ⟨i', o⟩ := x
      simp only [hg, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨o, List.mem_iff_getElem?.2 ⟨a, hg⟩⟩

/-- The instruction before a call site loads the call number (image form of `big_call_facts`). -/
theorem big_code_pred {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate) {p : Nat × Nat} (hp : p ∈ bigCallTable) :
    (M.simage p_big).code (p.1 - 1) = some (S.SInstr.movRI .rax p.2) := by
  rw [k3m1_big_image_code hS hT, (big_call_facts p hp).1]
  rfl

/-- The start state satisfies the invariant. -/
theorem big_inv_start (os : S.Os) : bigInv (S.SState.start os) := by
  refine ⟨fun j hj => ?_, fun t ht => ?_, fun x hx => ?_, rfl⟩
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
    refine ⟨rfl, Nat.zero_le 449, by omega, ?_, ?_, ?_⟩
    · intro _ p hp hrip
      have hpos := bigCallTable_fst_pos (a := p.1) (n := p.2) (by
        have h2 : (p.1, p.2) ∈ bigCallTable := by
          rw [Prod.eta]
          exact hp
        exact h2)
      have hrip0 : (S.Thread.start os.startRegs os.startFlags).rip = 0 := rfl
      omega
    · intro hb
      cases hb
    · intro hd
      cases hd
  · simp only [S.SState.start, List.not_mem_nil] at hx

/-- One executed jump of the image preserves the invariant and is classified: its target is a
    template jump target, hence below the template, not the division address and not a call
    site (so the `.rax` staging clause is vacuous there). -/
theorem big_step_exec_jump {M : CodeModel} (hS : M.srules.forms p_big = [p_big])
    (hT : M.srules.template p_big = bigTemplate)
    {hw : S.SHw} {s s' : S.SState} {k : Nat} {t t' : S.Thread}
    {i : S.SInstr} {m' : S.Bytes} (hinv : bigInv s)
    (hk : s.threads k = some t) (hdone : t.done = false) (hblocked : t.blocked = false)
    (hcode : (M.simage p_big).code t.rip = some i)
    (hexec : S.Exec hw s.starts s.mem t i t' m')
    (hjump : (∃ tg, i = S.SInstr.jmp tg) ∨ ∃ cc tg, i = S.SInstr.jcc cc tg)
    (hthreads : s'.threads = fun j => if j = k then some t' else s.threads j)
    (hflushing : s'.flushing = s.flushing) (hstopping : s'.stopping = s.stopping) :
    bigInv s' ∧ bigClass (.exec k t.rip) := by
  obtain ⟨hinv_threads, hinv0, hinv_flushing, hinv_stopping⟩ := hinv
  have hk0 : k = 0 := by
    by_cases hk0 : k = 0
    · exact hk0
    · rw [hinv_threads k hk0] at hk
      cases hk
  subst hk0
  obtain ⟨hentry, hrip_le, hrip8, hraxtab, hblockedrip, hdoneclause⟩ := hinv0 t hk
  have hrip_lt : t.rip < 449 := by
    by_contra hc
    have hnone : bigTemplate[t.rip]? = none :=
      List.getElem?_eq_none_iff.mpr (by rw [bigTemplate_length]; omega)
    have hcode' := hcode
    rw [k3m1_big_image_code hS hT, hnone] at hcode'
    simp only [Option.map_none] at hcode'
    cases hcode'
  obtain ⟨o, ho⟩ := big_code_mem hS hT hcode
  rcases hjump with ⟨tg, rfl⟩ | ⟨cc, tg, rfl⟩
  · have hkT : tg ∈ bigJumpTargets := (bigTemplate_facts ho).2.1 tg rfl
    have hk439 := bigTargets_facts hkT
    cases hexec with
    | jmp k =>
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, hrip8⟩⟩
        · intro j hj
          rw [hthreads]
          change (if j = 0 then some { t with rip := tg } else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          rw [hthreads] at ht''
          change (if (0 : Nat) = 0 then some { t with rip := tg } else s.threads 0) =
            some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
          · show tg ≤ 449
            omega
          · show tg ≠ 8
            exact hk439.2.1
          · intro _ p hp hrip'
            have hpp : (p.1, p.2) ∈ bigCallTable := by
              rw [Prod.eta]
              exact hp
            exact absurd hrip'.symm (bigCallTable_avoid hpp tg hkT)
          · intro hb
            change t.blocked = true at hb
            rw [hblocked] at hb
            cases hb
          · intro hd
            change t.done = true at hd
            rw [hdone] at hd
            cases hd
        · intro x hx
          rw [hflushing] at hx
          exact hinv_flushing x hx
        · rw [hstopping]
          exact hinv_stopping
  · have hkT : tg ∈ bigJumpTargets := (bigTemplate_facts ho).2.2 cc tg rfl
    have hk439 := bigTargets_facts hkT
    cases hexec with
    | jccTaken cc' k _ =>
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, hrip8⟩⟩
        · intro j hj
          rw [hthreads]
          change (if j = 0 then some { t with rip := tg } else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          rw [hthreads] at ht''
          change (if (0 : Nat) = 0 then some { t with rip := tg } else s.threads 0) =
            some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
          · show tg ≤ 449
            omega
          · show tg ≠ 8
            exact hk439.2.1
          · intro _ p hp hrip'
            have hpp : (p.1, p.2) ∈ bigCallTable := by
              rw [Prod.eta]
              exact hp
            exact absurd hrip'.symm (bigCallTable_avoid hpp tg hkT)
          · intro hb
            change t.blocked = true at hb
            rw [hblocked] at hb
            cases hb
          · intro hd
            change t.done = true at hd
            rw [hdone] at hd
            cases hd
        · intro x hx
          rw [hflushing] at hx
          exact hinv_flushing x hx
        · rw [hstopping]
          exact hinv_stopping
    | jccNext cc' k _ =>
        refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨rfl, hrip8⟩⟩
        · intro j hj
          rw [hthreads]
          change (if j = 0 then some t.next else s.threads j) = none
          rw [if_neg hj]
          exact hinv_threads j hj
        · intro t'' ht''
          rw [hthreads] at ht''
          change (if (0 : Nat) = 0 then some t.next else s.threads 0) = some t'' at ht''
          simp only [↓reduceIte, Option.some.injEq] at ht''
          subst ht''
          refine ⟨hentry, ?_, ?_, ?_, ?_, ?_⟩
          · show t.rip + 1 ≤ 449
            omega
          · show t.rip + 1 ≠ 8
            by_cases h7 : t.rip = 7
            · rw [h7, big_code7 hS hT] at hcode
              injection hcode with hcode'; cases hcode'
            · intro hc
              exact h7 (Nat.succ.inj hc)
          · intro _ p hp hrip'
            have h1 : t.next.rip = t.rip + 1 := rfl
            have hrip'' : t.rip = p.1 - 1 := by omega
            have hfact := big_code_pred hS hT hp
            rw [← hrip''] at hfact
            rw [hfact] at hcode
            injection hcode with hcode'; cases hcode'
          · intro hb
            change t.blocked = true at hb
            rw [hblocked] at hb
            cases hb
          · intro hd
            change t.done = true at hd
            rw [hdone] at hd
            cases hd
        · intro x hx
          rw [hflushing] at hx
          exact hinv_flushing x hx
        · rw [hstopping]
          exact hinv_stopping

end Gabbro.Core.Goal.M1
