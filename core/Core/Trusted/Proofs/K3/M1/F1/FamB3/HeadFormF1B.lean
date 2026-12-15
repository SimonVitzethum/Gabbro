module

public import Core.Trusted.Proofs.K3.M1.F1.FamB3.CoupleThreadB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The form of the next event of a thread at `p0` (assignment K3-B4): forced by its phase, the
  timing state before it, and (for a transient run) its script.
-/


/-- The event a thread of `p0` produces at its first index at or after `N` is forced by the
    phase it stands in, the timing state before it, and (for a transient run) its script. -/
theorem thread_head_form {C : Code} {head lbl ch : Nat}
    (hInstr : ∀ pc i, C.instr pc = some i →
      (pc = head ∧ i = .send 0 0 lbl ch false none) ∨ (pc = head + 1 ∧ i = .jump head))
    (hentry : ∀ c, C.entry c = head) {hw : Hw} (hc : hw.cpuFaults = false) {z : Execution}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) {N : Nat} {e : Ev} {t : TCtl}
    {eh : List (Nat × Ev)} (hth : Thread z C hw 0 t eh) (ht : BInvD head lbl ch hw t)
    (hpair : eh.Pairwise (fun p q => p.1 < q.1)) (hmin : ∀ p ∈ eh, N ≤ p.1)
    (hmem : (N, e) ∈ eh) :
    (∃ m, e = .recv 0 m) ∨ e = .crash ∨
    (e = .send 0 ⟨0, lbl, 0⟩ ch false none ∧ bPhase head t = 0) ∨
    (∃ d, e = .tick 0 d false ∧ d = hw.dur (.send 0 0 lbl ch false none)
      (z.uarchAt N (hw.timingCell 0)) ⟨head, fun _ => 0, 0, []⟩ ∧ bPhase head t = 2) ∨
    (∃ d, e = .tick 0 d false ∧ d = hw.dur (.jump head)
      (z.uarchAt N (hw.timingCell 0)) ⟨head + 1, fun _ => 0, 0, []⟩ ∧
        (bPhase head t = 4 ∨ bPhase head t = 1)) ∨
    (∃ cell w, e = .touch 0 cell w ∧ cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.send 0 0 lbl ch false none)
        ⟨head, head + 1, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ bPhase head t = 3) ∨
    (∃ cell w, e = .touch 0 cell w ∧ cell = hw.timingCell 0 ∧
      w = hw.touch (z.uarchAt N (hw.timingCell 0)) (.jump head)
        ⟨head + 1, head, 0, fun _ => 0, fun _ => 0, [], 0⟩ ∧ bPhase head t = 5) ∨
    ∃ pc n w sc ds, e = .spec 0 pc n (hw.timingCell 0) w sc ds ∧ pc = t.pc ∧
      (bPhase head t = 0 ∨ bPhase head t = 1) ∧
      TransientB z C hw 0 N [] [] n { t with pc := pc }
        (z.uarchAt N (hw.timingCell 0)) w ds sc := by
  obtain ⟨rest, heh⟩ := pairwise_head_eq hpair hmem hmin
  subst heh
  cases hth with
  | @silent t t' ins evs dm w hown hins hs hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have htj := bInvD_atJoin ht C.joinAt
            have hpcj : (t.atJoin C.joinAt).pc = head + 1 := hpc1
            have ht1post : BInvD head lbl ch hw { { (t.atJoin C.joinAt) with pc := head } with
                owed := some (⟨.jump head, t.view (.jump head),
                  t.touchOf { (t.atJoin C.joinAt) with pc := head } (.jump head),
                  hw.timingCell dm, w, false⟩ : Pending) } :=
              bInvD_silent_jump htj hpcj (hDom _ dm hdm)
            have hph1 : bPhase head t = 1 := by
              simp only [bPhase, show ¬ (head + 1 = head) by omega, ↓reduceIte,
          hown, hpc1] <;> rfl
            cases htail with
            | @silent t1 t1' ins1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @emit t1 t1' ins1 i1 e1 evs1 dm1 w1 hown1 _ _ _ _ =>
                cases hown1
            | @tick t1 p1 i1 evs1 hown1 htk1 hu1 _ =>
                have hpp : p1 = ⟨.jump head, t.view (.jump head),
                    t.touchOf { (t.atJoin C.joinAt) with pc := head } (.jump head),
                    hw.timingCell dm, w, false⟩ :=
                  (Option.some.inj hown1).symm
                subst hpp
                have hdm0 : dm = 0 := hDom _ dm hdm
                have hv : t.view (.jump head) = ⟨head + 1, fun _ => 0, 0, []⟩ := by
                  have htaddr : t.touchAddr (.jump head) = 0 := touchAddr_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inr rfl)
                  have hcell : t.cellBases (.jump head) = [] := cellBases_f1 (head := head) (lbl := lbl) (ch := ch) t (Or.inr rfl)
                  simp only [TCtl.view, hpc1, show t.reg = fun _ => 0 from funext ht.1.1,
                    htaddr, hcell]
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, ?_, Or.inr hph1⟩))))
                rw [← hu1, hdm0, hv]
            | @touch t1 p1 i1 evs1 hown1 htk1 _ =>
                have hpp : p1 = ⟨.jump head, t.view (.jump head),
                    t.touchOf { (t.atJoin C.joinAt) with pc := head } (.jump head),
                    hw.timingCell dm, w, false⟩ :=
                  (Option.some.inj hown1).symm
                subst hpp
                cases htk1
            | @spec t1 i1 pc1 n1 w1 ds1 sc1 evs1 dm1 hown1 _ _ _ _ _ =>
                cases hown1
            | @stop t1 i1 evs1 dm1 hown1 hins1 _ _ =>
                cases hown1
            | @stopCrash t1 i1 k1 evs1 rest1 dm1 hown1 hins1 _ _ _ =>
                cases hown1
            | @answer t1 i1 m1 evs1 _ =>
                exact Or.inl ⟨m1, rfl⟩
            | @crash t1 i1 evs1 _ =>
                exact Or.inr (Or.inl rfl)
            | @glitch t1 i1 r1 v1 h1 evs1 hg1 hown1 _ =>
                rw [hc] at hg1
                cases hg1
  | @emit t t' ins i e evs dm w hown hins hem hdm htail =>
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := hInstr t.pc ins hins
      · subst rins
        cases hem with
        | send q p label channel released auth ai hAuth =>
            simp only [AuthIdx] at hAuth
            subst hAuth
            have hreg0 : (t.atJoin C.joinAt).reg 0 = 0 := ht.1.1 0
            have hlab0 : (t.atJoin C.joinAt).lab 0 = 0 := ht.1.2.1 0
            have hrel0 : (t.atJoin C.joinAt).rel 0 = false := ht.1.2.2.1 0
            have hctl : t.ctl = [] := ht.1.2.2.2.2.2.2.2.1
            have hctl' : (t.atJoin C.joinAt).ctl = [] := by
              simp only [TCtl.atJoin, hctl, List.filter_nil]
            have hctlLab : (t.atJoin C.joinAt).ctlLab = 0 := by
              simp only [TCtl.ctlLab, hctl', List.foldl_nil]
            have hph : bPhase head t = 0 := by
              simp only [bPhase, show ¬ (head + 1 = head) by omega, ↓reduceIte,
          hown, hpc1] <;> rfl
            refine Or.inr (Or.inr (Or.inl ⟨?_, hph⟩))
            simp only [hreg0, hlab0, hrel0, hctlLab, Bool.false_and, ↓reduceIte, joinLabel,
              Nat.or_zero, Bool.false_eq_true] <;> rfl
      · rw [rins] at hem
        cases hem
  | @tick t p i evs hown htk hu _ =>
      have hpin := ht.2 p hown
      rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view,
             by simp only [hins, Instr.readsArrival], ?_, hphb⟩)))
        rw [hins, ← hu, hpin.1, (hpin.2.1 hins).1]
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur p0.ins p0.w p0.view,
             by simp only [hins, Instr.readsArrival], ?_, Or.inl hphb⟩))))
        rw [hins, ← hu, hpin.1, (hpin.2.2 hins).1]
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
  | @touch t p i evs hown htk _ =>
      have hpin := ht.2 p hown
      rcases bInvD_phase ht with h1 | h1 | h1 | h1 | h1 | h1
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨-, -, hn⟩ := h1
        rw [hown] at hn
        cases hn
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hpin.1, ?_,
          hphb⟩)))))
        rw [hins, hpin.1, (hpin.2.1 hins).2]
      · obtain ⟨p0, h0b, -, htkb, -, -⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        rw [hpp, htk] at htkb
        cases htkb
      · obtain ⟨p0, h0b, hins, -, hpcb, hphb⟩ := h1
        have hpp : p0 = p := Option.some.inj (h0b.symm.trans hown)
        subst hpp
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl, hpin.1, ?_,
          hphb⟩))))))
        rw [hins, hpin.1, (hpin.2.2 hins).2]
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ =>
      have hdm0 : dm = 0 := hDom N dm hdom
      rw [hdm0] at htr
      rcases bPhase_none_pre ht hown with ⟨hph, -⟩ | ⟨hph, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, w, sc, ds,
          by rw [hdm0], hpcEq, Or.inl hph, htr⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨pc, n, w, sc, ds,
          by rw [hdm0], hpcEq, Or.inr hph, htr⟩))))))
  | @stop t i evs dm hown hins hdom htail =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := hInstr t.pc .stop hins <;> cases heq
  | @answer t i m evs _ =>
      exact Or.inl ⟨m, rfl⟩
  | @crash t i evs _ =>
      exact Or.inr (Or.inl rfl)
  | @glitch t i r v h evs hg hown _ =>
      rw [hc] at hg
      cases hg

end Gabbro.Core.Goal.M1.FamB3
