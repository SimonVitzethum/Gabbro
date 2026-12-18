module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsGuarantees
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.StepExecEarly
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.StepExecMid
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.StepExecLate
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS2.StepCallWait

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Preservation of the reachable-state invariant of `p_ends` on S (assignment K3-W9), by the
  instruction cases of `endsTemplate` and the generic step classification.
-/

/-- One step of the image of `p_ends` from a state satisfying the invariant keeps it. -/
theorem endsInv_step {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos0 : S.OsOk (M.scontract p_ends) os) (hhw : M.hwOkS p_ends hw)
    {s s' : S.SState} {e : S.SEv} (hinv : endsInv s)
    (hstep : S.SStep (M.simage p_ends).code os hw s e s') : endsInv s' := by
  obtain ⟨honly, ⟨t, ht0⟩, hinvt, hstopping⟩ := hinv
  obtain ⟨hentry, hbuf, hrip16, hblocked, hdone, hrdi, hrax2, hrax8, hrax15, hr12, hraxlt,
    hrbx, hflags6, hloop⟩ := hinvt t ht0
  have hos : S.OsOk S.genericContract os :=
    osOk_generic_of_scontract pEnds_text.2.2.1 pEnds_text.2.2.2.2 hos0
  have hio : (M.simage p_ends).io = S.genericContract.io := by
    have h := (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
    exact h
  have hrowsS : M.rowsOfS p_ends = [7, 3, 18, 17] := by
    simp only [CodeModel.rowsOfS, ends_rowsOf hE]
  have hcpu : hw.cpuFaults = false :=
    (hwOkS_facts (M := M) (p := p_ends)
      (by rw [hrowsS]; exact List.mem_cons_self)
      (by rw [hrowsS]; exact List.mem_cons_of_mem _ List.mem_cons_self) hhw).1
  have hcoderip : ∃ i, (M.simage p_ends).code t.rip = some i := by
    have hlt : t.rip < endsTemplate.length := by
      rw [endsTemplate_length]
      omega
    exact ⟨(endsTemplate[t.rip]'hlt).1, by
      rw [ends_image_code hf ht]
      simp only [List.getElem?_eq_getElem hlt, Option.map_some]⟩
  have hsys := ends_syscall_rax hf ht hrax2 hrax8 hrax15 hrip16
  have hdonef_of : ∀ {c : Nat}, t.rip ≠ 9 → t.done = false := by
    intro c hc
    cases hd : t.done with
    | false => rfl
    | true => exact absurd (hdone hd) hc
  obtain ⟨t', ht'0, honly', hbuf', hentry', hclass, hstop'⟩ :=
    step_class (ends_image_code hf ht) endsTemplate_kind hos hio hcpu honly ht0 hstopping
      hbuf hcoderip hsys hstep
  refine ⟨honly', ⟨t', ht'0⟩, fun tt htt => ?_, hstop'⟩
  rw [ht'0] at htt
  cases htt
  rcases hclass with ⟨i, t'', he, hcodei, hexec, ⟨rfl, _, _⟩⟩ |
    ⟨r, he, hcodei, hrip', hdone', hblocked', hrax', hregq, hflags', hrlt⟩ |
    ⟨he, hcodei, hrax0step, hblocked', hrip', hreg', hflags', hdone'⟩ |
    ⟨he, rfl⟩ | ⟨rfl, hthreads⟩
  · have hdonex0 : t.done = false := by
      cases hstep with
      | exec hk hd hb hcode henc hexec' hbl hmf hsp _ =>
          rename_i k tt t' i m' _
          by_cases hk0 : k = 0
          · subst hk0
            rw [ht0] at hk
            cases hk
            exact hd
          · rw [honly k hk0] at hk
            cases hk
      | drain => injection he
      | call => injection he
      | flush => injection he
      | evict => injection he
      | crash => injection he
      | fault => injection he
      | glitch => injection he
      | spec => injection he
      | outside => injection he
      | outsideRead => injection he
      | sampled => injection he
      | trap => injection he
      | flushDone => injection he
      | wait => injection he
      | splitTrap => injection he
      | outsideOffer => injection he
      | udTrap => injection he
      | stopNow => injection he
    have hcases : t.rip = 0 ∨ t.rip = 1 ∨ t.rip = 2 ∨ t.rip = 3 ∨ t.rip = 4 ∨ t.rip = 5 ∨
        t.rip = 6 ∨ t.rip = 7 ∨ t.rip = 8 ∨ t.rip = 9 ∨ t.rip = 10 ∨ t.rip = 11 ∨
        t.rip = 12 ∨ t.rip = 13 ∨ t.rip = 14 ∨ t.rip = 15 ∨ t.rip = 16 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact endsInv_step_exec_early (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inl h)
    · exact endsInv_step_exec_early (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inl h))
    · exact endsInv_step_exec_early (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (h)))
    · exact endsInv_step_exec_mid (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inl h)
    · exact endsInv_step_exec_mid (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inl h))
    · exact endsInv_step_exec_mid (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inl h)))
    · exact endsInv_step_exec_mid (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact endsInv_step_exec_mid (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact endsInv_step_exec_mid (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h))))))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inl h)
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inl h))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inl h)))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h))))))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl h)))))))
    · exact endsInv_step_exec_late (os := os) hf ht hcodei hexec hentry hbuf hblocked hdone hrdi
        hrax2 hrax8 hrax15 hr12 hraxlt hrbx hflags6 hloop hdonex0 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (h))))))))
  · exact endsInv_step_call (os := os) (hw := hw) hf ht he hcodei hrip' hdone' hblocked' hrax' hregq hflags'
      hrlt hbuf' hentry' hrip16 hentry hblocked hdone hrdi hrax2 hrax8 hrax15 hrbx hloop
      (hdonef_of (c := 9))
  · exact endsInv_step_wait (os := os) (hw := hw) hf ht he hcodei hrax0step hblocked' hrip' hreg' hflags'
      hdone' hbuf' hentry' hrip16 hentry hdone hrdi hrax8 hrax15
  · have hrip0 : (S.Thread.start (os.restartRegs (s.starts + 1))
        (os.restartFlags (s.starts + 1))).rip = 0 := rfl
    refine ⟨rfl, rfl, Nat.zero_le 16, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hb
      cases hb
    · intro hd
      cases hd
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr _
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr _
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr
      rw [hrip0] at hr
      exact absurd hr (by omega)
    · intro hr _
      rw [hrip0] at hr
      exact absurd hr (by omega)
  · have ht0s : s.threads 0 = some t' := by
      rw [← hthreads]
      exact ht'0
    exact hinvt t' ht0s

end Gabbro.Core.Goal.M1
