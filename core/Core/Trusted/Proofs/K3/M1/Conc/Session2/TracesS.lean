module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.StepsS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.SessionS2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The twelve-step traces of `p_sessC` and `p_sessB` on S (assignment K3-W5):
  thread and state evolutions, image-code facts at the segment addresses,
  and the two runs. The `p_sessC` trace sends first, the `p_sessB` trace
  takes and sends in its loop.
-/

/-- The thread of `p_sessC` at the start. -/
def cT0 : S.Thread := Session.sessThread0

/-- After `movRI rdi 0`. -/
def cT1 : S.Thread := (cT0.set .rdi 0).next

/-- After `movRI rsi 0`. -/
def cT2 : S.Thread := (cT1.set .rsi 0).next

/-- After `movRI rcx 0`. -/
def cT3 : S.Thread := (cT2.set .rcx 0).next

/-- After `movRI r8 0`. -/
def cT4 : S.Thread := (cT3.set .r8 0).next

/-- After `movRI rax 1`, at the first output call. -/
def cT5 : S.Thread := (cT4.set .rax 1).next

/-- After the first output call (answer `0`). -/
def cT6 (hw : S.SHw) : S.Thread := callThread hw cT5 0

/-- After `movRI rax 0` of the loop input segment. -/
def cT7 (hw : S.SHw) : S.Thread := ((cT6 hw).set .rax 0).next

/-- After `movRI rdi 0`, at the loop input call. -/
def cT8 (hw : S.SHw) : S.Thread := ((cT7 hw).set .rdi 0).next

/-- Blocked at the loop input call, after the wait step. -/
def cT8w (hw : S.SHw) : S.Thread := { cT8 hw with blocked := true }

/-- After the loop input call (answer `0`). -/
def cT10 (hw : S.SHw) : S.Thread := callThread hw (cT8w hw) 0

/-- After the payload move `movRR rdx rax`. -/
def cT11 (hw : S.SHw) : S.Thread := ((cT10 hw).set .rdx ((cT10 hw).reg .rax)).next

theorem cT0_facts : cT0.rip = 0 ∧ cT0.done = false ∧ cT0.blocked = false ∧
    cT0.buf = [] ∧ cT0.reg .rax = 0 ∧ cT0.reg .rdi = 0 ∧ cT0.reg .rsi = 0 ∧
    cT0.reg .rdx = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cT1_facts : cT1.rip = 1 ∧ cT1.done = false ∧ cT1.blocked = false ∧
    cT1.buf = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem cT2_facts : cT2.rip = 2 ∧ cT2.done = false ∧ cT2.blocked = false ∧
    cT2.buf = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem cT3_facts : cT3.rip = 3 ∧ cT3.done = false ∧ cT3.blocked = false ∧
    cT3.buf = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem cT4_facts : cT4.rip = 4 ∧ cT4.done = false ∧ cT4.blocked = false ∧
    cT4.buf = [] := ⟨rfl, rfl, rfl, rfl⟩

theorem cT5_facts : cT5.rip = 5 ∧ cT5.done = false ∧ cT5.blocked = false ∧
    cT5.buf = [] ∧ cT5.reg .rax = 1 ∧ cT5.reg .rdi = 0 ∧ cT5.reg .rsi = 0 ∧
    cT5.reg .r8 = 0 ∧ cT5.reg .rdx = 0 ∧ cT5.args = [0, 0, 0, 0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cT6_facts (hw : S.SHw) : (cT6 hw).rip = 6 ∧ (cT6 hw).done = false ∧
    (cT6 hw).blocked = false ∧ (cT6 hw).buf = [] ∧ (cT6 hw).reg .rax = 0 ∧
    (cT6 hw).reg .rdi = 0 ∧ (cT6 hw).reg .rsi = 0 ∧ (cT6 hw).reg .rdx = 0 ∧
    (cT6 hw).reg .r8 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cT7_facts (hw : S.SHw) : (cT7 hw).rip = 7 ∧ (cT7 hw).done = false ∧
    (cT7 hw).blocked = false ∧ (cT7 hw).buf = [] ∧ (cT7 hw).reg .rax = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cT8_facts (hw : S.SHw) : (cT8 hw).rip = 8 ∧ (cT8 hw).done = false ∧
    (cT8 hw).blocked = false ∧ (cT8 hw).buf = [] ∧ (cT8 hw).reg .rax = 0 ∧
    (cT8 hw).reg .rdi = 0 ∧ (cT8 hw).reg .rdx = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cT8w_facts (hw : S.SHw) : (cT8w hw).rip = 8 ∧ (cT8w hw).done = false ∧
    (cT8w hw).blocked = true ∧ (cT8w hw).buf = [] ∧ (cT8w hw).reg .rax = 0 ∧
    (cT8w hw).reg .rdi = 0 ∧ (cT8w hw).args = [0, 0, 0, 0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cT10_facts (hw : S.SHw) : (cT10 hw).rip = 9 ∧ (cT10 hw).done = false ∧
    (cT10 hw).blocked = false ∧ (cT10 hw).buf = [] ∧ (cT10 hw).reg .rax = 0 ∧
    (cT10 hw).reg .rdx = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cT11_facts (hw : S.SHw) : (cT11 hw).rip = 10 ∧ (cT11 hw).done = false ∧
    (cT11 hw).blocked = false ∧ (cT11 hw).buf = [] ∧ (cT11 hw).reg .rdx = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The start state on S. -/
def cS0 : S.SState := S.SState.start S.genericOs

/-- After the first move. -/
def cS1 : S.SState := stepState cS0 cT1

/-- After the second move. -/
def cS2 : S.SState := stepState cS1 cT2

/-- After the third move. -/
def cS3 : S.SState := stepState cS2 cT3

/-- After the fourth move. -/
def cS4 : S.SState := stepState cS3 cT4

/-- After the fifth move, at the output call. -/
def cS5 : S.SState := stepState cS4 cT5

/-- After the output call. -/
def cS6 (hw : S.SHw) : S.SState := S.callState S.genericOs hw cS5 0 cT5 0 []

/-- After `movRI rax 0`. -/
def cS7 (hw : S.SHw) : S.SState := stepState (cS6 hw) (cT7 hw)

/-- After `movRI rdi 0`, at the input call. -/
def cS8 (hw : S.SHw) : S.SState := stepState (cS7 hw) (cT8 hw)

/-- After the wait step. -/
def cS9 (hw : S.SHw) : S.SState := stepState (cS8 hw) (cT8w hw)

/-- After the offer step. -/
def cS10 (hw : S.SHw) : S.SState := { cS9 hw with offer := (0, 0) :: (cS9 hw).offer }

/-- After the input call. -/
def cS11 (hw : S.SHw) : S.SState := S.callState S.genericOs hw (cS10 hw) 0 (cT8w hw) 0 []

/-- After the payload move. -/
def cS12 (hw : S.SHw) : S.SState := stepState (cS11 hw) (cT11 hw)

theorem cS_threads0 (hw : S.SHw) :
    cS1.threads 0 = some cT1 ∧ cS2.threads 0 = some cT2 ∧
    cS3.threads 0 = some cT3 ∧ cS4.threads 0 = some cT4 ∧
    cS5.threads 0 = some cT5 ∧ (cS6 hw).threads 0 = some (cT6 hw) ∧
    (cS7 hw).threads 0 = some (cT7 hw) ∧ (cS8 hw).threads 0 = some (cT8 hw) ∧
    (cS9 hw).threads 0 = some (cT8w hw) ∧ (cS10 hw).threads 0 = some (cT8w hw) ∧
    (cS11 hw).threads 0 = some (cT10 hw) ∧ (cS12 hw).threads 0 = some (cT11 hw) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   callState_threads0 (Or.inr cT5_facts.2.2.2.2.1), rfl, rfl, rfl, rfl,
   callState_threads0 (Or.inl (cT8w_facts hw).2.2.2.2.1), rfl⟩

/-- The twelve-step trace of `p_sessC`: the output segment, the output call,
    the loop input segment and call, and the payload move. -/
def cTrace (hw : S.SHw) : S.STrace :=
  [(cS0, .exec 0 0), (cS1, .exec 0 1), (cS2, .exec 0 2), (cS3, .exec 0 3),
   (cS4, .exec 0 4), (cS5, .call 0 (cT5.reg .rax) cT5.args 0 []),
   (cS6 hw, .exec 0 6), (cS7 hw, .exec 0 7), (cS8 hw, .wait 0),
   (cS9 hw, .offer 0 ((cT8w hw).reg .rax)),
   (cS10 hw, .call 0 ((cT8w hw).reg .rax) (cT8w hw).args 0 []),
   (cS11 hw, .exec 0 9)]

/-- The image code of `p_sessC` at its segment addresses. -/
theorem sessC_simage_code_all {M : CodeModel}
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) :
    (M.simage p_sessC).code 0 = some (.movRI .rdi 0) ∧
    (M.simage p_sessC).code 1 = some (.movRI .rsi 0) ∧
    (M.simage p_sessC).code 2 = some (.movRI .rcx 0) ∧
    (M.simage p_sessC).code 3 = some (.movRI .r8 0) ∧
    (M.simage p_sessC).code 4 = some (.movRI .rax 1) ∧
    (M.simage p_sessC).code 5 = some .syscall ∧
    (M.simage p_sessC).code 6 = some (.movRI .rax 0) ∧
    (M.simage p_sessC).code 7 = some (.movRI .rdi 0) ∧
    (M.simage p_sessC).code 8 = some .syscall ∧
    (M.simage p_sessC).code 9 = some (.movRR .rdx .rax) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [sessC_simage_code hf ht] <;> rfl

/-- The twelve-step trace of `p_sessC` is a run on S of its image. -/
theorem cS_run {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hf : M.srules.forms p_sessC = [p_sessC])
    (ht : M.srules.template p_sessC = sessCTemplate) :
    S.SRun (M.simage p_sessC) S.genericOs hw cS0 (cTrace hw) (cS12 hw) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ :=
    sessC_simage_code_all hf ht
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11, hS12⟩ :=
    cS_threads0 hw
  have h0 : cS0.threads 0 = some cT0 := rfl
  refine S.SRun.cons (step_exec_movRI hbuf (by omega) h0 cT0_facts.2.1 cT0_facts.2.2.1
      cT0_facts.2.2.2.1 (by rw [cT0_facts.1]; exact hc0) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
    (S.SRun.cons (step_exec_movRI hbuf (by omega) hS1 cT1_facts.2.1 cT1_facts.2.2.1
        cT1_facts.2.2.2 (by rw [cT1_facts.1]; exact hc1) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
      (S.SRun.cons (step_exec_movRI hbuf (by omega) hS2 cT2_facts.2.1 cT2_facts.2.2.1
          cT2_facts.2.2.2 (by rw [cT2_facts.1]; exact hc2) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
        (S.SRun.cons (step_exec_movRI hbuf (by omega) hS3 cT3_facts.2.1 cT3_facts.2.2.1
            cT3_facts.2.2.2 (by rw [cT3_facts.1]; exact hc3) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
          (S.SRun.cons (step_exec_movRI hbuf (by omega) hS4 cT4_facts.2.1 cT4_facts.2.2.1
              cT4_facts.2.2.2 (by rw [cT4_facts.1]; exact hc4) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
            (S.SRun.cons (step_call_out hbuf hS5 cT5_facts.2.1
                (by rw [cT5_facts.1]; exact hc5) cT5_facts.2.2.2.2.1
                cT5_facts.2.2.2.2.2.1 cT5_facts.2.2.2.2.2.2.1 cT5_facts.2.2.2.2.2.2.2.1
                cT5_facts.2.2.2.1 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
              (S.SRun.cons (step_exec_movRI hbuf (by omega) hS6 (cT6_facts hw).2.1
                  (cT6_facts hw).2.2.1 (cT6_facts hw).2.2.2.1
                  (by rw [(cT6_facts hw).1]; exact hc6) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                (S.SRun.cons (step_exec_movRI hbuf (by omega) hS7 (cT7_facts hw).2.1
                    (cT7_facts hw).2.2.1 (cT7_facts hw).2.2.2.1
                    (by rw [(cT7_facts hw).1]; exact hc7) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                  (S.SRun.cons (step_wait hS8 (cT8_facts hw).2.1 (cT8_facts hw).2.2.1
                      (by rw [(cT8_facts hw).1]; exact hc8) (cT8_facts hw).2.2.2.2.1 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                    (S.SRun.cons (step_offer hS9 (cT8w_facts hw).2.1
                        (by rw [(cT8w_facts hw).1]; exact hc8) (cT8w_facts hw).2.2.2.2.1
                        (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                      (S.SRun.cons (step_call_in hbuf hS10 (cT8w_facts hw).2.1
                          (cT8w_facts hw).2.2.1 List.mem_cons_self
                          (by rw [(cT8w_facts hw).1]; exact hc8) (cT8w_facts hw).2.2.2.2.1
                          (cT8w_facts hw).2.2.2.1 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                        
                        (S.SRun.cons (step_exec_movRR hbuf hS11 (cT10_facts hw).2.1
                            (cT10_facts hw).2.2.1 (cT10_facts hw).2.2.2.1
                            (by rw [(cT10_facts hw).1]; exact hc9) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                          (S.SRun.nil _))))))))))))

/-- The thread of `p_sessB` after `movRI rax 0`. -/
def bT1 : S.Thread := (cT0.set .rax 0).next

/-- After `movRI rdi 0`, at the input call. -/
def bT2 : S.Thread := (bT1.set .rdi 0).next

/-- Blocked at the input call, after the wait step. -/
def bT2w : S.Thread := { bT2 with blocked := true }

/-- After the input call (answer `0`). -/
def bT3 (hw : S.SHw) : S.Thread := callThread hw bT2w 0

/-- After the payload move `movRR rdx rax`. -/
def bT4 (hw : S.SHw) : S.Thread := ((bT3 hw).set .rdx ((bT3 hw).reg .rax)).next

/-- After `movRI rdi 0` of the output segment. -/
def bT5 (hw : S.SHw) : S.Thread := ((bT4 hw).set .rdi 0).next

/-- After `movRI rsi 0`. -/
def bT6 (hw : S.SHw) : S.Thread := ((bT5 hw).set .rsi 0).next

/-- After `movRI rcx 0`. -/
def bT7 (hw : S.SHw) : S.Thread := ((bT6 hw).set .rcx 0).next

/-- After `movRI r8 0`. -/
def bT8 (hw : S.SHw) : S.Thread := ((bT7 hw).set .r8 0).next

/-- After `movRI rax 1`, at the output call. -/
def bT9 (hw : S.SHw) : S.Thread := ((bT8 hw).set .rax 1).next

/-- After the output call (answer `0`). -/
def bT10 (hw : S.SHw) : S.Thread := callThread hw (bT9 hw) 0

theorem bT1_facts : bT1.rip = 1 ∧ bT1.done = false ∧ bT1.blocked = false ∧ bT1.buf = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem bT2_facts : bT2.rip = 2 ∧ bT2.done = false ∧ bT2.blocked = false ∧
    bT2.buf = [] ∧ bT2.reg .rax = 0 ∧ bT2.reg .rdi = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bT2w_facts : bT2w.rip = 2 ∧ bT2w.done = false ∧ bT2w.blocked = true ∧
    bT2w.buf = [] ∧ bT2w.reg .rax = 0 ∧ bT2w.reg .rdi = 0 ∧
    bT2w.args = [0, 0, 0, 0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bT3_facts (hw : S.SHw) : (bT3 hw).rip = 3 ∧ (bT3 hw).done = false ∧
    (bT3 hw).blocked = false ∧ (bT3 hw).buf = [] ∧ (bT3 hw).reg .rax = 0 ∧
    (bT3 hw).reg .rdx = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bT4_facts (hw : S.SHw) : (bT4 hw).rip = 4 ∧ (bT4 hw).done = false ∧
    (bT4 hw).blocked = false ∧ (bT4 hw).buf = [] ∧ (bT4 hw).reg .rdx = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bT5_facts (hw : S.SHw) : (bT5 hw).rip = 5 ∧ (bT5 hw).done = false ∧
    (bT5 hw).blocked = false ∧ (bT5 hw).buf = [] ∧ (bT5 hw).reg .rdi = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bT6_facts (hw : S.SHw) : (bT6 hw).rip = 6 ∧ (bT6 hw).done = false ∧
    (bT6 hw).blocked = false ∧ (bT6 hw).buf = [] ∧ (bT6 hw).reg .rsi = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bT7_facts (hw : S.SHw) : (bT7 hw).rip = 7 ∧ (bT7 hw).done = false ∧
    (bT7 hw).blocked = false ∧ (bT7 hw).buf = [] ∧ (bT7 hw).reg .rcx = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bT8_facts (hw : S.SHw) : (bT8 hw).rip = 8 ∧ (bT8 hw).done = false ∧
    (bT8 hw).blocked = false ∧ (bT8 hw).buf = [] ∧ (bT8 hw).reg .r8 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem bT9_facts (hw : S.SHw) : (bT9 hw).rip = 9 ∧ (bT9 hw).done = false ∧
    (bT9 hw).blocked = false ∧ (bT9 hw).buf = [] ∧ (bT9 hw).reg .rax = 1 ∧
    (bT9 hw).reg .rdi = 0 ∧ (bT9 hw).reg .rsi = 0 ∧ (bT9 hw).reg .r8 = 0 ∧
    (bT9 hw).reg .rdx = 0 ∧ (bT9 hw).args = [0, 0, 0, 0, 0, 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bT10_facts (hw : S.SHw) : (bT10 hw).rip = 10 ∧ (bT10 hw).done = false ∧
    (bT10 hw).blocked = false ∧ (bT10 hw).buf = [] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The start state of `p_sessB` on S (the same start state). -/
def bS0 : S.SState := cS0

/-- After the first move. -/
def bS1 : S.SState := stepState bS0 bT1

/-- After the second move, at the input call. -/
def bS2 : S.SState := stepState bS1 bT2

/-- After the wait step. -/
def bS3w : S.SState := stepState bS2 bT2w

/-- After the offer step. -/
def bS3o : S.SState := { bS3w with offer := (0, 0) :: bS3w.offer }

/-- After the input call. -/
def bS4 (hw : S.SHw) : S.SState := S.callState S.genericOs hw bS3o 0 bT2w 0 []

/-- After the payload move. -/
def bS5 (hw : S.SHw) : S.SState := stepState (bS4 hw) (bT4 hw)

/-- After `movRI rdi 0`. -/
def bS6 (hw : S.SHw) : S.SState := stepState (bS5 hw) (bT5 hw)

/-- After `movRI rsi 0`. -/
def bS7 (hw : S.SHw) : S.SState := stepState (bS6 hw) (bT6 hw)

/-- After `movRI rcx 0`. -/
def bS8 (hw : S.SHw) : S.SState := stepState (bS7 hw) (bT7 hw)

/-- After `movRI r8 0`. -/
def bS9 (hw : S.SHw) : S.SState := stepState (bS8 hw) (bT8 hw)

/-- After `movRI rax 1`, at the output call. -/
def bS10 (hw : S.SHw) : S.SState := stepState (bS9 hw) (bT9 hw)

/-- After the output call. -/
def bS11 (hw : S.SHw) : S.SState := S.callState S.genericOs hw (bS10 hw) 0 (bT9 hw) 0 []

theorem bS_threads0 (hw : S.SHw) :
    bS1.threads 0 = some bT1 ∧ bS2.threads 0 = some bT2 ∧
    bS3w.threads 0 = some bT2w ∧ bS3o.threads 0 = some bT2w ∧
    (bS4 hw).threads 0 = some (bT3 hw) ∧ (bS5 hw).threads 0 = some (bT4 hw) ∧
    (bS6 hw).threads 0 = some (bT5 hw) ∧ (bS7 hw).threads 0 = some (bT6 hw) ∧
    (bS8 hw).threads 0 = some (bT7 hw) ∧ (bS9 hw).threads 0 = some (bT8 hw) ∧
    (bS10 hw).threads 0 = some (bT9 hw) ∧ (bS11 hw).threads 0 = some (bT10 hw) :=
  ⟨rfl, rfl, rfl, rfl,
   callState_threads0 (Or.inl bT2w_facts.2.2.2.2.1), rfl, rfl, rfl, rfl, rfl, rfl,
   callState_threads0 (Or.inr (bT9_facts hw).2.2.2.2.1)⟩

/-- The twelve-step trace of `p_sessB`: the input segment and call, then the
    take-and-send loop segment and its output call. -/
def bTrace (hw : S.SHw) : S.STrace :=
  [(bS0, .exec 0 0), (bS1, .exec 0 1), (bS2, .wait 0), (bS3w, .offer 0 (bT2w.reg .rax)),
   (bS3o, .call 0 (bT2w.reg .rax) bT2w.args 0 []),
   (bS4 hw, .exec 0 3), (bS5 hw, .exec 0 4), (bS6 hw, .exec 0 5),
   (bS7 hw, .exec 0 6), (bS8 hw, .exec 0 7), (bS9 hw, .exec 0 8),
   (bS10 hw, .call 0 ((bT9 hw).reg .rax) (bT9 hw).args 0 [])]

/-- The image code of `p_sessB` at its segment addresses. -/
theorem sessB_simage_code_all {M : CodeModel}
    (hf : M.srules.forms p_sessB = [p_sessB])
    (ht : M.srules.template p_sessB = Session.sessTemplate) :
    (M.simage p_sessB).code 0 = some (.movRI .rax 0) ∧
    (M.simage p_sessB).code 1 = some (.movRI .rdi 0) ∧
    (M.simage p_sessB).code 2 = some .syscall ∧
    (M.simage p_sessB).code 3 = some (.movRR .rdx .rax) ∧
    (M.simage p_sessB).code 4 = some (.movRI .rdi 0) ∧
    (M.simage p_sessB).code 5 = some (.movRI .rsi 0) ∧
    (M.simage p_sessB).code 6 = some (.movRI .rcx 0) ∧
    (M.simage p_sessB).code 7 = some (.movRI .r8 0) ∧
    (M.simage p_sessB).code 8 = some (.movRI .rax 1) ∧
    (M.simage p_sessB).code 9 = some .syscall := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Session.sess_simage_code hf ht] <;> rfl

/-- The twelve-step trace of `p_sessB` is a run on S of its image. -/
theorem bS_run {M : CodeModel} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    (hf : M.srules.forms p_sessB = [p_sessB])
    (ht : M.srules.template p_sessB = Session.sessTemplate) :
    S.SRun (M.simage p_sessB) S.genericOs hw bS0 (bTrace hw) (bS11 hw) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩ :=
    sessB_simage_code_all hf ht
  obtain ⟨hS1, hS2, hS3w, hS3o, hS4, hS5, hS6, hS7, hS8, hS9, hS10, hS11⟩ :=
    bS_threads0 hw
  have h0 : bS0.threads 0 = some cT0 := rfl
  refine S.SRun.cons (step_exec_movRI hbuf (by omega) h0 cT0_facts.2.1 cT0_facts.2.2.1
      cT0_facts.2.2.2.1 (by rw [cT0_facts.1]; exact hc0) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
    (S.SRun.cons (step_exec_movRI hbuf (by omega) hS1 bT1_facts.2.1 bT1_facts.2.2.1
        bT1_facts.2.2.2 (by rw [bT1_facts.1]; exact hc1) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
      (S.SRun.cons (step_wait hS2 bT2_facts.2.1 bT2_facts.2.2.1
          (by rw [bT2_facts.1]; exact hc2) bT2_facts.2.2.2.2.1 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
        (S.SRun.cons (step_offer hS3w bT2w_facts.2.1
            (by rw [bT2w_facts.1]; exact hc2) bT2w_facts.2.2.2.2.1
            (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
          (S.SRun.cons (step_call_in hbuf hS3o bT2w_facts.2.1 bT2w_facts.2.2.1
              List.mem_cons_self (by rw [bT2w_facts.1]; exact hc2)
              bT2w_facts.2.2.2.2.1 bT2w_facts.2.2.2.1 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
            (S.SRun.cons (step_exec_movRR hbuf hS4 (bT3_facts hw).2.1
                (bT3_facts hw).2.2.1 (bT3_facts hw).2.2.2.1
                (by rw [(bT3_facts hw).1]; exact hc3) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
              (S.SRun.cons (step_exec_movRI hbuf (by omega) hS5 (bT4_facts hw).2.1
                  (bT4_facts hw).2.2.1 (bT4_facts hw).2.2.2.1
                  (by rw [(bT4_facts hw).1]; exact hc4) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                (S.SRun.cons (step_exec_movRI hbuf (by omega) hS6 (bT5_facts hw).2.1
                    (bT5_facts hw).2.2.1 (bT5_facts hw).2.2.2.1
                    (by rw [(bT5_facts hw).1]; exact hc5) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                  (S.SRun.cons (step_exec_movRI hbuf (by omega) hS7 (bT6_facts hw).2.1
                      (bT6_facts hw).2.2.1 (bT6_facts hw).2.2.2.1
                      (by rw [(bT6_facts hw).1]; exact hc6) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                    (S.SRun.cons (step_exec_movRI hbuf (by omega) hS8 (bT7_facts hw).2.1
                        (bT7_facts hw).2.2.1 (bT7_facts hw).2.2.2.1
                        (by rw [(bT7_facts hw).1]; exact hc7) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                      (S.SRun.cons (step_exec_movRI hbuf (by omega) hS9 (bT8_facts hw).2.1
                          (bT8_facts hw).2.2.1 (bT8_facts hw).2.2.2.1
                          (by rw [(bT8_facts hw).1]; exact hc8) (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                        (S.SRun.cons (step_call_out hbuf hS10 (bT9_facts hw).2.1
                            (by rw [(bT9_facts hw).1]; exact hc9) (bT9_facts hw).2.2.2.2.1
                            (bT9_facts hw).2.2.2.2.2.1 (bT9_facts hw).2.2.2.2.2.2.1
                            (bT9_facts hw).2.2.2.2.2.2.2.1 (bT9_facts hw).2.2.2.1 (by show (0 : Nat) ∉ (S.SState.start S.genericOs).stopping.map Prod.fst; decide))
                          (S.SRun.nil _))))))))))))

end Gabbro.Core.Goal.M1.Session2
