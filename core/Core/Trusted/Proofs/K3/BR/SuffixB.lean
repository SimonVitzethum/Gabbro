module

public import Core.Trusted.Proofs.K3.BR.PhaseAfterB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The least-index event of a suffix derivation standing in phase `p0` or `pc1` is never the
  send or the write's touch (assignment K3-PB): from `p0` the silent write and its tick stand
  before the touch, and from `pc1` its tick stands before the touch, so a send or touch in the
  suffix stands at a strictly larger index than the suffix least index.
-/

/-- A suffix derivation standing in phase `p0` (nothing owed at the write) or `pc1` (the write
    owed unticked) contains neither the send nor the write's touch at its least index `n`. -/
theorem p0_suffix_no_send_touch {x : Execution} {hw : Hw} {t : TCtl} {φ : BPhaseL}
    {suffix : List (Nat × Ev)} {n : Nat} {ev : Ev}
    (hb : BPhaseOf t φ) (hth : Thread x (M0.code p0) hw 0 t suffix)
    (hsorted : suffix.Pairwise (fun a b => a.1 < b.1))
    (hmin : ∀ a ∈ suffix, n ≤ a.1)
    (hmem : (n, ev) ∈ suffix)
    (hev : ev = .send 0 ⟨0, 0, 0⟩ 0 false none ∨ ∃ cell w, ev = .touch 0 cell w)
    (hφ : φ = .p0 ∨ φ = .pc1) : False := by
  revert hb hsorted hmin hmem hφ φ
  induction hth with
  | @done t =>
    intro φ _ _ _ hmem _ _
    exact (List.not_mem_nil _ hmem).elim
  | @silent t t' ins suffix dm w hown hins hs hdm hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    rcases hφ with rfl | rfl
    · have hat := bInv_atJoin (bPhaseOf_bInv hb) (M0.code p0).joinAt
      obtain ⟨hregA, hlabA, hrelA, -, -, -, -, hctlA, -⟩ := hat
      obtain ⟨hcore, -, hpc0⟩ := hb
      obtain ⟨hreg, hlab, hrel, hcap, hcapLab, hmsg, hmsgLab, hctl⟩ := hcore
      obtain (⟨-, rins⟩ | ⟨hpc, -⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
      · subst rins
        have hctl' : (t.atJoin (M0.code p0).joinAt).ctl = [] := by
          simp only [TCtl.atJoin, hctl, List.filter_nil]
        cases hs with
        | const r v =>
          have ht1 : BPhaseOf
              { ((t.atJoin (M0.code p0).joinAt).put 0 0
                  (t.atJoin (M0.code p0).joinAt).ctlLab).next with
                owed := some ⟨.const 0 0, t.view (.const 0 0), t.touchOf
                  ((t.atJoin (M0.code p0).joinAt).put 0 0
                    (t.atJoin (M0.code p0).joinAt).ctlLab).next (.const 0 0),
                  hw.timingCell dm, w, false⟩ } .pc1 :=
            ⟨⟨fun r => by
              show (if r = 0 then 0 % 2 ^ 64 else (t.atJoin (M0.code p0).joinAt).reg r) = 0
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte, Nat.zero_mod]
              · rw [if_neg hr]
                exact hregA r,
            fun r => by
              show (if r = 0 then (t.atJoin (M0.code p0).joinAt).ctlLab
                else (t.atJoin (M0.code p0).joinAt).lab r) = 0
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte, TCtl.ctlLab, hctl', List.foldl_nil]
              · rw [if_neg hr]
                exact hlabA r,
            fun r => by
              show (if r = 0 then false else (t.atJoin (M0.code p0).joinAt).rel r) = false
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte]
              · rw [if_neg hr]
                exact hrelA r,
            hcap, hcapLab, hmsg, hmsgLab, hctl'⟩,
            ⟨_, rfl, rfl, rfl, by show t.pc + 1 = 4; rw [hpc0]⟩⟩
          exact ih ht1 hsorted hmin hmem (Or.inr rfl)
      · rw [hpc0] at hpc
        cases hpc
      · rw [hpc0] at hpc
        cases hpc
    · obtain ⟨-, q, hq, -, -, -⟩ := hb
      exact absurd (hq.symm.trans hown) (Option.some_ne_none _)
  | @emit t t' ins i e suffix dm w hown hins hem hdm hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 : e = ev := congrArg Prod.snd hpair
      subst hev2
      rcases hev with rfl | ⟨cell, wv, rfl⟩
      · rcases hφ with rfl | rfl
        · obtain ⟨-, -, hpc0⟩ := hb
          obtain (⟨-, rins⟩ | ⟨hpc, -⟩ | ⟨hpc, -⟩) := p0_code_instr_cases t.pc ins hins
          · subst rins
            cases hem
          · rw [hpc0] at hpc
            cases hpc
          · rw [hpc0] at hpc
            cases hpc
        · obtain ⟨-, q, hq, -, -, -⟩ := hb
          exact absurd (hq.symm.trans hown) (Option.some_ne_none _)
      · rcases hφ with rfl | rfl
        · obtain ⟨-, hown0, -⟩ := hb
          exact absurd (hown.symm.trans hown0) (Option.some_ne_none _)
        · obtain ⟨-, q, hq, -, -, -⟩ := hb
          exact absurd (hq.symm.trans hown) (Option.some_ne_none _)
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, e) List.mem_cons_self
      omega
  | @tick t p i suffix hown htk hu hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @touch t p i suffix hown htk hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · rcases hφ with rfl | rfl
      · obtain ⟨-, hown0, -⟩ := hb
        exact absurd (hown.symm.trans hown0) (Option.some_ne_none _)
      · obtain ⟨-, q, hq, -, htickq, -⟩ := hb
        have hpq : p = q := Option.some.inj (hown.symm.trans hq)
        subst hpq
        rw [htickq] at htk
        cases htk
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @spec t i pc n w ds sc suffix dm hown hdom hpcEq hn htr hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @stop t i suffix dm hown hins hdom htail =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @stopCrash t i k evs rest dm hown hins hdom htail hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @answer t i m suffix hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @crash t i suffix hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega
  | @glitch t i r v hd suffix hg hown hsub ih =>
    intro φ hb hsorted hmin hmem hφ
    have hhead := (List.pairwise_cons.mp hsorted).1
    rcases List.mem_cons.mp hmem with hpair | htail
    · have hev2 := congrArg Prod.snd hpair
      rcases hev with rfl | ⟨cell, wv, rfl⟩ <;> exact nomatch hev2
    · have hh : i < n := hhead (n, ev) htail
      have hni : n ≤ i := hmin (i, _) List.mem_cons_self
      omega

end Gabbro.Core.Goal
