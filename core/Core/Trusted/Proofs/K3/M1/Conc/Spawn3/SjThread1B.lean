module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.SjThreadB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B thread classification of context `1` of `p_spawnjoin` (`sj_thread1_class`):
  by induction on the `Thread` derivations, every event of a context entering at its
  `stop` at address `8` whose control keeps `SjBInv1` is allowed, under hardware whose
  registers do not fault. The context only ends (with the tick and touch its stop owes
  and the answers that still arrive), answers, transient runs at its stop and crashes.
-/

/-- Thread classification for the context-`1` shape of `p_spawnjoin` (`sj_thread1_class`). -/
theorem sj_thread1_class {C : Code} (hInstr : SjInstrTable C) {x : Execution} {hw : Hw}
    (hc : hw.cpuFaults = false) {c : Ctx} (hentry : C.entry c = 11) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x C hw c t evs → SjBInv1 t →
      ∀ p ∈ evs, SjAllowedB1Ev c p.2 := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ q hq
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht q hq
    obtain ⟨-, -, -, -, -, -, -, -, hpc8, -⟩ := ht
    have hstop : ins = .stop := by
      rcases hInstr t.pc ins hins with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ |
        ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;>
        first | exact h2 | (rw [hpc8] at h; cases h)
    rw [hstop] at hs
    cases hs
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro ht q hq
    obtain ⟨-, -, -, -, -, -, -, -, hpc8, -⟩ := ht
    have hstop : ins = .stop := by
      rcases hInstr t.pc ins hins with ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ |
        ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ | ⟨h, h2⟩ <;>
        first | exact h2 | (rw [hpc8] at h; cases h)
    rw [hstop] at hem
    cases hem
  | @tick t pd i evs hown htk hu _ ih =>
    intro ht q hq
    obtain ⟨-, -, -, -, -, -, -, -, -, hownNone⟩ := ht
    rw [hownNone] at hown
    cases hown
  | @touch t pd i evs hown htk _ ih =>
    intro ht q hq
    obtain ⟨-, -, -, -, -, -, -, -, -, hownNone⟩ := ht
    rw [hownNone] at hown
    cases hown
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht q hq
    have ht' := ht
    obtain ⟨-, -, -, -, -, -, -, -, hpc8, -⟩ := ht'
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, hw.timingCell dm, w, sc, ds,
        rfl, by rw [hpcEq, hpc8]⟩))))
    · exact ih ht q hq
  | @stop t i evs dm hown hins hdom htail =>
    intro _ q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inl ⟨_, rfl⟩
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
      · rw [hm]
        exact Or.inr (Or.inl ⟨_, false, rfl⟩)
      · rw [hm]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro ht q hq
    simp only [List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | rfl | hq
    · exact Or.inl ⟨_, rfl⟩
    · rcases htail.1 q hq with ⟨m, hm⟩ | hm | hm
      · rw [hm]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
      · rw [hm]
        exact Or.inr (Or.inl ⟨_, false, rfl⟩)
      · rw [hm]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact ih (sjBInv1_init_gen hentry) q hq
  | @answer t i m evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩)))
    · exact ih ht q hq
  | @crash t i evs _ ih =>
    intro ht q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact ih (sjBInv1_init_gen hentry) q hq
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ q _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1
