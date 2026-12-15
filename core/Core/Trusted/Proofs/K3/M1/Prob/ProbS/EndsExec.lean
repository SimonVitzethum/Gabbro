module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.EndsExecEarly
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.EndsExecMid
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.EndsExecLate

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


/-- The components of the history invariant at a thread after one executed instruction of
    `p_ends`, given the components before it, that the answer is unchanged and the step
    count increased by one. -/
theorem endsHistInv_exec {M : CodeModel} {hw : S.SHw} {st : Nat} {m m' : S.Bytes}
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    {t t' : S.Thread} {i : S.SInstr} {aold anew : Option Nat} {sold snew : Nat}
    (hcodei : (M.simage p_ends).code t.rip = some i)
    (hexec : S.Exec hw st m t i t' m')
    (hinv_t : t.entry = 0 ∧ t.buf = [] ∧ t.rip ≤ 16 ∧
      (t.blocked = true → t.rip = 2) ∧ (t.done = true → t.rip = 9) ∧
      (1 ≤ t.rip → t.reg .rdi = 0) ∧ (t.rip = 2 → t.reg .rax = 0) ∧
      (t.rip = 8 → t.reg .rax = 4) ∧ (t.rip = 15 → t.reg .rax = 1) ∧
      (4 ≤ t.rip → t.rip ≤ 7 → t.reg .r12 = t.reg .rax) ∧
      (3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax < 2 ^ 64) ∧
      (5 ≤ t.rip → t.reg .rbx = 1) ∧
      (t.rip = 6 → t.flags = S.cmpFlags (t.reg .rax) (t.reg .rbx)) ∧
      (9 ≤ t.rip → t.done = false → t.reg .r12 = 1))
    (hcomp_t : (aold = none ↔ t.rip ≤ 2) ∧
      (∀ v, aold = some v → v = 0 ∨ v = 1) ∧
      (∀ v, aold = some v → 3 ≤ t.rip → t.rip ≤ 7 → t.reg .rax = v) ∧
      (∀ v, aold = some v → 4 ≤ t.rip → t.reg .r12 = v) ∧
      (9 ≤ t.rip → t.done = false → aold = some 1) ∧
      (aold ≠ some 1 → sold ≤ 2 * t.rip + 4 + (if t.blocked then 2 else 1)))
    (ha : anew = aold) (hsnew : snew = sold + 1)
    (hdone : t.done = false) (hblockedf : t.blocked = false) :
    (anew = none ↔ t'.rip ≤ 2) ∧
    (∀ v, anew = some v → v = 0 ∨ v = 1) ∧
    (∀ v, anew = some v → 3 ≤ t'.rip → t'.rip ≤ 7 → t'.reg .rax = v) ∧
    (∀ v, anew = some v → 4 ≤ t'.rip → t'.reg .r12 = v) ∧
    (9 ≤ t'.rip → t'.done = false → anew = some 1) ∧
    (anew ≠ some 1 → snew ≤ 2 * t'.rip + 4 + (if t'.blocked then 2 else 1)) := by
  have hrip16 : t.rip ≤ 16 := hinv_t.2.2.1
  have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨
      t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨
      t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by omega
  rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact endsHistInv_exec_early hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inl h)
  · exact endsHistInv_exec_early hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inl h))
  · exact endsHistInv_exec_early hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (h)))
  · exact endsHistInv_exec_mid hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inl h)
  · exact endsHistInv_exec_mid hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inl h))
  · exact endsHistInv_exec_mid hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inl h)))
  · exact endsHistInv_exec_mid hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact endsHistInv_exec_mid hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact endsHistInv_exec_mid hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inl h)
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inl h))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inl h)))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact endsHistInv_exec_late hf ht hcodei hexec hinv_t hcomp_t ha hsnew hdone
      hblockedf (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))))

end Gabbro.Core.Goal.M1
