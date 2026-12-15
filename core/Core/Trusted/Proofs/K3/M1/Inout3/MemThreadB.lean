module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadEmitB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadSilentB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Thread classification for `p_mem` over machine B (assignment K3-W2b): by induction
  on the `Thread` derivation, every event of a context starting from a `MemBInv`
  control is allowed: the allocation of the 512-word cell (its failure excluded by
  hypothesis), the sequential store and load at its base, the send at label `0`, and
  the tick and touch each instruction owes; transient runs stand at a body address
  and answers arrive freely (their label is read off the execution in
  `b_class_mem`). The silent and emitting steps are `thread_mem_silent` and
  `thread_mem_emit`.
-/

/-- Thread classification for `p_mem` (`thread_mem_class`). -/
theorem thread_mem_class {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx}
    (hallocFail : ∀ i d, x.event i ≠
      some (.allocFail c 512 0 .data 0 d (fun _ => some (0, 1)) false)) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      MemBInv base t → (∀ p ∈ evs, x.event p.1 = some p.2) →
      ∀ p ∈ evs, AllowedBEvMem base c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht hxev q hq
    exact (thread_mem_silent F hown hins hs hdm ht hxev ih).2 q hq
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht hxev q hq
    exact (thread_mem_emit F hown hins hem hdm hallocFail hxev ht ih).2 q hq
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hxev q hq
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : MemBInv base { t with owed := some { p0 with ticked := true } } :=
        ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap,
          Or.inr ⟨_, rfl, hcorr⟩, hregp⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view,
          p0.ins.readsArrival, rfl⟩)))
      · exact ih hsucc (fun p hp => hxev p (List.mem_cons_of_mem _ hp)) q hq
  | @touch t p i evs hown htk _ ih =>
    intro ht hxev q hq
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have hsucc : MemBInv base { t with owed := none } := by
        refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, Or.inl ⟨rfl, ?_⟩, hregp⟩
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ |
          ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inl hpc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p0.cell,
          hw.touch (x.uarchAt i p0.cell) p0.ins p0.touch, rfl⟩))))
      · exact ih hsucc (fun p hp => hxev p (List.mem_cons_of_mem _ hp)) q hq
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht hxev q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, howed, -⟩ := ht'
    rcases howed with ⟨-, hpc⟩ | ⟨p0, h0, hcorr⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, ?_⟩)))))))
        rw [hpcEq]
        exact hpc
      · exact ih ht (fun p hp => hxev p (List.mem_cons_of_mem _ hp)) q hq
    · rw [h0] at hown
      cases hown
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := F.instrCases _ _ hins <;> simp only [reduceCtorEq] at heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ q _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := F.instrCases _ _ hins <;> simp only [reduceCtorEq] at heq
  | @answer t i m evs _ ih =>
    intro ht hxev q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))
    · exact ih ht (fun p hp => hxev p (List.mem_cons_of_mem _ hp)) q hq
  | @crash t i evs _ ih =>
    intro _ hxev q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · exact ih (bInv_init_mem F c) (fun p hp => hxev p (List.mem_cons_of_mem _ hp)) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ q _
    rw [hc] at hg
    cases hg


end Gabbro.Core.Goal.M1.Inout
