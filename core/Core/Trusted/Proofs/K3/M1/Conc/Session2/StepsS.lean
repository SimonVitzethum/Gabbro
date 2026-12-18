module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.SessionS2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Generic S step lemmas for the output-first pair traces (assignment K3-W5):
  exec moves, wait/offer and the input/output calls of thread `0` over the
  generic host, with buffer bound `0`, plus the thread after a call.
-/

def stepState (s : S.SState) (t' : S.Thread) : S.SState :=
  ⟨fun j => if j = 0 then some t' else s.threads j, s.mem, s.durable, s.stale,
   s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩

/-- The thread after a system call of thread `t` answered with `r` under the
    generic host (whose call registers and flags are the identity), at the
    least…: `rax` the answer, `rcx` the return address, `r11` the flags word,
    unblocked, the buffer kept (no mapping call). -/
def callThread (hw : S.SHw) (t : S.Thread) (r : Nat) : S.Thread :=
  { ((({ t with reg := fun q => S.word (t.reg q), flags := t.flags }.set .rax r).set
      .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
    buf := t.buf ++ [], done := S.genericOs.exits (t.reg .rax), blocked := false }

/-- The thread `0` of the state after a generic-host call `0` or `1` answered
    with `r` and no stores is `callThread`. -/
theorem callState_threads0 {hw : S.SHw} {s : S.SState} {t : S.Thread} {r : Nat}
    (hrax : t.reg .rax = 0 ∨ t.reg .rax = 1) :
    (S.callState S.genericOs hw s 0 t r []).threads 0 = some (callThread hw t r) := by
  have hstops : S.genericOs.stops (t.reg .rax) t.args = none := by
    change (if t.reg .rax = 8 then some (t.args.getD 0 0) else none) = none
    rw [if_neg (by omega)]
  have hstop : s.stopped S.genericOs 0 t = none := by
    simp only [S.SState.stopped, hstops]
  have hmaps : S.genericOs.maps (t.reg .rax) t.args r = none := by
    change (if (t.reg .rax = 2 ∨ t.reg .rax = 5 ∧ r = t.args.getD 0 0) ∧
      2 ^ 32 ≤ r ∧ r % 4096 = 0 ∧
      r + t.args.getD (if t.reg .rax = 2 then 0 else 1) 0 ≤ 2 ^ 47
      then some (r, t.args.getD (if t.reg .rax = 2 then 0 else 1) 0) else none) = none
    rw [if_neg (by rintro ⟨h | ⟨h, -⟩, -⟩ <;> omega)]
  have hspawn : S.genericOs.spawn (t.reg .rax) t.args = none := by
    change (if t.reg .rax = 3 then some (t.args.getD 0 0, t.args.getD 1 0) else none) = none
    rw [if_neg (by omega)]
  simp only [S.callState, hstop, hmaps, hspawn]
  rfl

/-- An exec step of a `movRI` instruction of thread `0` on S, from a state
    whose thread `0` is live, unblocked and buffer-empty, over hardware with
    buffer bound `0`. -/
theorem step_exec_movRI {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    {s : S.SState} {t : S.Thread} {d : S.GReg} {imm : Nat} (himm : imm < 2 ^ 64)
    (hth : s.threads 0 = some t) (hdone : t.done = false) (hblocked : t.blocked = false)
    (hbufT : t.buf = []) (hcode : img.code t.rip = some (.movRI d imm))
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.exec 0 t.rip) (stepState s (t.set d imm).next) := by
  have hstep : S.SStep img.code S.genericOs hw s (.exec 0 t.rip)
      ⟨fun j => if j = 0 then some (t.set d imm).next else s.threads j, s.mem, s.durable,
       s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ :=
    S.SStep.exec hth hdone hblocked hcode (by
      simp only [S.SInstr.encodable, decide_eq_true_eq]
      exact himm) (S.Exec.movRI d imm)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show ((t.set d imm).next).buf.length ≤ 1
        simp only [S.Thread.next, S.Thread.set, hbufT]
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h) hstopn
  exact hstep

/-- An exec step of the payload move `movRR rdx rax` of thread `0` on S. -/
theorem step_exec_movRR {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    {s : S.SState} {t : S.Thread}
    (hth : s.threads 0 = some t) (hdone : t.done = false) (hblocked : t.blocked = false)
    (hbufT : t.buf = []) (hcode : img.code t.rip = some (.movRR .rdx .rax))
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.exec 0 t.rip)
      (stepState s (t.set .rdx (t.reg .rax)).next) := by
  have hstep : S.SStep img.code S.genericOs hw s (.exec 0 t.rip)
      ⟨fun j => if j = 0 then some (t.set .rdx (t.reg .rax)).next else s.threads j, s.mem,
       s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping⟩ :=
    S.SStep.exec hth hdone hblocked hcode rfl (S.Exec.movRR .rdx .rax)
      (fun n hn => by
        rw [hbuf] at hn
        injection hn with hn
        subst hn
        show ((t.set .rdx (t.reg .rax)).next).buf.length ≤ 1
        simp only [S.Thread.next, S.Thread.set, hbufT]
        exact Nat.zero_le _) (fun h => by cases h) (fun o r h => by
        rcases h with h | h <;> cases h) hstopn
  exact hstep

/-- The wait step at the blocking input call `0` of thread `0` on S. -/
theorem step_wait {img : S.SImage} {hw : S.SHw}
    {s : S.SState} {t : S.Thread}
    (hth : s.threads 0 = some t) (hdone : t.done = false) (hblocked : t.blocked = false)
    (hcode : img.code t.rip = some .syscall) (hrax : t.reg .rax = 0)
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.wait 0) (stepState s { t with blocked := true }) :=
  S.SStep.wait hth hdone hcode (by rw [hrax]; rfl) hblocked hstopn

/-- The outside offer step at the blocking input call `0` of thread `0` on S. -/
theorem step_offer {img : S.SImage} {hw : S.SHw}
    {s : S.SState} {t : S.Thread} (hth : s.threads 0 = some t) (hdone : t.done = false)
    (hcode : img.code t.rip = some .syscall) (hrax : t.reg .rax = 0)
    (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.offer 0 (t.reg .rax))
      { s with offer := (0, t.reg .rax) :: s.offer } :=
  S.SStep.outsideOffer hth hdone hcode (by rw [hrax]; rfl) hstopn

/-- The input call `0` of thread `0` on S, answered with `0` after its wait
    and offer, over hardware with buffer bound `0`. -/
theorem step_call_in {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    {s : S.SState} {t : S.Thread}
    (hth : s.threads 0 = some t) (hdone : t.done = false) (hblocked : t.blocked = true)
    (hoffer : (0, 0) ∈ s.offer)
    (hcode : img.code t.rip = some .syscall) (hrax : t.reg .rax = 0)
    (hbufT : t.buf = []) (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.call 0 (t.reg .rax) t.args 0 [])
      (S.callState S.genericOs hw s 0 t 0 []) := by
  have hstop : S.genericOs.stops (t.reg .rax) t.args ≠ some 0 := by
    have hn : S.genericOs.stops (t.reg .rax) t.args = none := by
      change (if t.reg .rax = 8 then some (t.args.getD 0 0) else none) = none
      rw [if_neg (by omega)]
    rw [hn]
    intro h
    cases h
  have hspawn : S.genericOs.spawn (t.reg .rax) t.args = none := by
    change (if t.reg .rax = 3 then some (t.args.getD 0 0, t.args.getD 1 0) else none) = none
    rw [if_neg (by omega)]
  refine S.SStep.call hth hdone hcode hstop (fun h => ?_) (fun n hn => ?_)
    (fun _ => ⟨hblocked, ?_⟩) (by omega) (fun p hp => by cases hp) ?_ hstopn
  · rw [hspawn] at h
    cases h
  · rw [hbuf] at hn
    injection hn with hn
    subst hn
    rw [hbufT]
    simp only [List.append_nil, List.length_nil]
    omega
  · rw [hrax]
    exact hoffer
  · refine ⟨rfl, ?_⟩
    rw [if_pos hrax]
    omega

/-- The output call `1` of thread `0` on S, answered with `0` (channel and
    question `0`, no bytes read), over hardware with buffer bound `0`. -/
theorem step_call_out {img : S.SImage} {hw : S.SHw} (hbuf : hw.bufLimit = some 0)
    {s : S.SState} {t : S.Thread}
    (hth : s.threads 0 = some t) (hdone : t.done = false)
    (hcode : img.code t.rip = some .syscall) (hrax : t.reg .rax = 1)
    (hrdi : t.reg .rdi = 0) (hrsi : t.reg .rsi = 0) (hr8 : t.reg .r8 = 0)
    (hbufT : t.buf = []) (hstopn : (0 : Nat) ∉ s.stopping.map Prod.fst) :
    S.SStep img.code S.genericOs hw s (.call 0 (t.reg .rax) t.args 0 [])
      (S.callState S.genericOs hw s 0 t 0 []) := by
  have hstop : S.genericOs.stops (t.reg .rax) t.args ≠ some 0 := by
    have hn : S.genericOs.stops (t.reg .rax) t.args = none := by
      change (if t.reg .rax = 8 then some (t.args.getD 0 0) else none) = none
      rw [if_neg (by omega)]
    rw [hn]
    intro h
    cases h
  have hspawn : S.genericOs.spawn (t.reg .rax) t.args = none := by
    change (if t.reg .rax = 3 then some (t.args.getD 0 0, t.args.getD 1 0) else none) = none
    rw [if_neg (by omega)]
  have hblocks : S.genericOs.blocks (t.reg .rax) t.args = false := by
    change (t.reg .rax == 0) = false
    rw [hrax]; rfl
  refine S.SStep.call hth hdone hcode hstop (fun h => ?_) (fun n hn => ?_)
    (fun h => ?_) (by omega) (fun p hp => by cases hp) ?_ hstopn
  · rw [hspawn] at h
    cases h
  · rw [hbuf] at hn
    injection hn with hn
    subst hn
    rw [hbufT]
    simp only [List.append_nil, List.length_nil]
    omega
  · rw [hblocks] at h
    cases h
  · refine ⟨rfl, ?_⟩
    rw [if_neg (show ¬ (t.reg .rax = 0) by omega), if_pos hrax]
    simp only [S.Thread.args, hrdi, hrsi, hr8, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.range_zero, List.map_nil,
      List.sum_nil] <;> omega

end Gabbro.Core.Goal.M1.Session2
