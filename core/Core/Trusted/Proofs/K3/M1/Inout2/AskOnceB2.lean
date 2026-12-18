module

public import Core.Trusted.Proofs.K3.M1.Inout.AskOnceB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The `AskOnce` conclusion for the ask-once family over machine B, split from
  `AskOnceB.lean` (assignment K3-W2b): at every ask, the asks of the context to the
  question before it with no crash between them are none.
-/
/-- Ask-once over machine B for the ask-once family: at every ask, the asks of the
    context to the question before it with no crash between them are none. -/
theorem askOnceB_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h) {x : Execution}
    (hx : M.execsB txt h x) : AskOnce x := by
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  have hx2 := hx
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx2
  obtain ⟨hwf, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hrecv0 : ∀ i c m, x.event i = some (.recv c m) → m.label = 0 ∧
      m.payload < 2 ^ 64 := by
    intro i c m hi
    obtain ⟨hl, hp⟩ := hrecv i c m hi
    rw [hl, labelOfText_eq_qlabel, F.qlabelF]
    exact ⟨rfl, hp⟩
  intro j c q hj
  have hform := b_class_inout F hrows hx j (.ask c q) hj
  rcases hform with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
    heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩ | ⟨l', heq⟩
  · obtain ⟨rfl, rfl⟩ : c = 0 ∧ q = 0 := by
      simp only [Ev.ask.injEq] at heq
      exact heq
    classical
    have hcount : x.askCount j 0 0 = 0 := by
      unfold Execution.askCount
      rw [List.countP_eq_zero]
      intro k hk
      have hkj : k < j := List.mem_range.mp hk
      by_cases hkev : x.event k = some (.ask 0 0)
      · obtain ⟨evs, hevOf, hcInfo⟩ := hctxs 0
        have hth := (hcInfo.1 (F.outsideF 0)).1
        have hkmem : (k, Ev.ask 0 0) ∈ evs :=
          hevOf.1 k _ hkev (Or.inl ⟨rfl, rfl⟩)
        have hjmem : (j, Ev.ask 0 0) ∈ evs :=
          hevOf.1 j _ hj (Or.inl ⟨rfl, rfl⟩)
        have hev : ∀ p ∈ evs, x.event p.1 = some p.2 :=
          fun p hp => (hevOf.2.1 p hp).1
        have hcrash := thread_ask_sep F hcpu hth (pcInv_init F 0) hev hevOf.2.2
          k j hkmem hjmem (by omega)
        intro hcontra
        have hcontra' : ¬ x.CrashBetween k j := by
          have h2 : (match x.event k with
              | some (.ask c' q') => (c' == 0 && q' == 0) &&
                  !(decide (x.CrashBetween k j)) | _ => false) = true := hcontra
          rw [hkev] at h2
          simp only [Bool.true_and, Bool.and_true, beq_self_eq_true] at h2
          cases hdec : decide (x.CrashBetween k j) with
          | false => exact decide_eq_false_iff_not.mp hdec
          | true => simp only [hdec, Bool.not_true, Bool.false_eq_true] at h2
        rcases hcrash with hcr | hcr
        · exact hcontra' hcr
        · obtain ⟨k0, -, hk1, hk2⟩ := hcr
          have h1 : j < k0 := hwf.hbForward _ _ hk1
          have h2 : k0 < k := hwf.hbForward _ _ hk2
          omega
      · intro hcontra
        have h2 : (match x.event k with
            | some (.ask c' q') => (c' == 0 && q' == 0) &&
                !(decide (x.CrashBetween k j)) | _ => false) = true := hcontra
        cases hkev2 : x.event k with
        | none =>
          simp only [hkev2] at h2
          cases h2
        | some e =>
          have hformk := b_class_inout F hrows hx k e hkev2
          rcases hformk with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ |
            ⟨m, heq, -, -⟩ | heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ |
            ⟨l, heq⟩ | ⟨l', heq⟩
          · exact absurd hkev2 (by rw [heq]; exact hkev)
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
          · simp only [hkev2, heq] at h2
            cases h2
    rw [hcount]
    exact Nat.zero_le _
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq
  · cases heq

end Gabbro.Core.Goal.M1.Inout
