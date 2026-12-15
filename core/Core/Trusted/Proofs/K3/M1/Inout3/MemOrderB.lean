module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemOrderTickB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The allocation-before-access order fact for `p_mem` over machine B (assignment
  K3-W2b): from an invariant thread whose handle register `1` holds the allocated
  handle, the allocation that created it lies before every later access in the
  thread's event list, in happens-before and in index, with no crash between, so
  the cell is live and held at the access. Carried through the `Thread` derivation
  as `hsince`: the creating allocation is in `x` at an index below the head index
  of the remaining events, with no crash strictly between it and that head.
-/
/-- Allocation before access in a `p_mem` thread. -/
theorem thread_mem_alloc_before {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx}
    (hallocFail : ∀ i d, x.event i ≠
      some (.allocFail c 512 0 .data 0 d (fun _ => some (0, 1)) false))
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      MemBInv base t → (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs) →
      (∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      ∀ q ∈ evs, ∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
          none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
      ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ _ _ _ q hp b g _
    cases hp
  | @silent t t' ins evs dm w hown hins hs hdm htail ih =>
    intro ht hxev hpair hcomplete hsince q hp b g hform
    have ht0 := ht
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    have hsucc := (thread_mem_silent F hown hins hs hdm ht0 hxev
      (fun hB hx p hp => thread_mem_class F hc hallocFail htail hB hx p hp)).1
    have hcomplete' : ∀ i e, x.event i = some e →
        ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs := hcomplete
    obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
      ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := F.instrCases _ _ hins
    · cases hs with
      | @const r0 v0 =>
        refine ih hsucc hxev hpair hcomplete' ?_ q hp b g hform
        intro b g hcap hpc'
        exfalso
        have h1 : base + 2 ≤ t.pc + 1 := hpc'
        omega
    · cases hs
    · cases hs with
      | @const r0 v0 =>
        refine ih hsucc hxev hpair hcomplete' ?_ q hp b g hform
        intro b g hcap hpc'
        exact hsince b g hcap (by omega)
    · cases hs with
      | @const r0 v0 =>
        refine ih hsucc hxev hpair hcomplete' ?_ q hp b g hform
        intro b g hcap hpc'
        exact hsince b g hcap (by omega)
    · cases hs
    · cases hs
    · cases hs with
      | @arith o r0 a0 b0 =>
        refine ih hsucc hxev hpair hcomplete' ?_ q hp b g hform
        intro b g hcap hpc'
        exact hsince b g hcap (by omega)
    · cases hs
    · cases hs with
      | @jump k0 =>
        refine ih hsucc hxev hpair hcomplete' ?_ q hp b g hform
        intro b g hcap hpc'
        exact hsince b g hcap (by omega)
  | @emit t t' ins i e evs dm w hown hins hem hdm htail ih =>
    intro ht hxev hpair hcomplete hsince q hp b g hform
    exact thread_mem_alloc_before_emit F hc hallocFail hbf hdom hown hins hem hdm
      htail ih ht hxev hpair hcomplete hsince q hp b g hform
  | @tick t p i evs hown htk hu htail ih =>
    intro ht hxev hpair hcomplete hsince q hp b g hform
    exact thread_mem_alloc_before_tick F hc hallocFail hbf hdom hown htk hu htail ih ht hxev
      hpair hcomplete hsince q hp b g hform
  | @touch t p i evs hown htk htail ih =>
    intro ht hxev hpair hcomplete hsince q hp b g hform
    exact thread_mem_alloc_before_touch F hc hallocFail hbf hdom hown htk htail ih ht hxev
      hpair hcomplete hsince q hp b g hform
  | @spec t i pc n w ds sc evs dm hown hdom2 hpcEq hn htr _ ih =>
    intro ht hxev hpair hcomplete hsince q hp b g hform
    obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' : ∀ j ev, x.event j = some ev →
        ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs := by
      intro j ev hj hctx
      rcases hcomplete j ev hj hctx with hmem | hle
      · simp only [List.mem_cons] at hmem
        rcases hmem with hmem | hmem
        · refine Or.inr ?_
          have hji : j = i := congrArg Prod.fst hmem
          rw [hji]
          cases evs with
          | nil =>
            show i ≤ x.size
            exact ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
          | cons q _ =>
            exact Nat.le_of_lt (hbf (hhead q List.mem_cons_self))
        · exact Or.inl hmem
      · refine Or.inr ?_
        cases evs with
        | nil =>
          show j ≤ x.size
          exact le_trans hle ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
        | cons q _ =>
          exact le_trans hle (Nat.le_of_lt (hbf (hhead q List.mem_cons_self)))
    have hsince' : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc →
        ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
      intro b g hcap hpc'
      obtain ⟨a, owner, d, ha, halt, hbound, hcrash⟩ := hsince b g hcap hpc'
      have halt' : a < i := halt
      refine ⟨a, owner, d, ha, ?_, hbound, ?_⟩
      · cases evs with
        | nil =>
          show a < x.size
          have h1 : i < x.size := (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
          omega
        | cons q _ =>
          have h2 : i < q.1 := hbf (hhead q List.mem_cons_self)
          show a < q.1
          omega
      · intro k hk
        rcases hcrash k hk with hk1 | hk2
        · exact Or.inl hk1
        · have hk2' : i ≤ k := hk2
          refine Or.inr ?_
          have hmem := hcomplete k .crash hk (Or.inr rfl)
          rcases hmem with hmem | hmem
          · rcases List.mem_cons.mp hmem with h1 | h1
            · cases h1
            · cases evs with
              | nil => cases h1
              | cons q qs =>
                have hpair2 := List.pairwise_cons.mp hpairtail
                rcases (List.mem_cons.mp h1) with h2 | h2
                · have h3 : (k, Ev.crash) = q := h2
                  have h4 : k = q.1 := congrArg Prod.fst h3
                  show q.1 ≤ k
                  omega
                · have h5 := hpair2.1 (k, Ev.crash) h2
                  have h6 : q.1 < k := hbf h5
                  show q.1 ≤ k
                  omega
          · have hle2 : k ≤ i := hmem
            cases evs with
            | nil =>
              exfalso
              have hki : k = i := by omega
              have hx1 := hxev _ List.mem_cons_self
              rw [← hki] at hx1
              rw [hk] at hx1
              cases hx1
            | cons q _ =>
              exfalso
              have hki : k = i := by omega
              have hx1 := hxev _ List.mem_cons_self
              rw [← hki] at hx1
              rw [hk] at hx1
              cases hx1
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih ht (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
        hcomplete' hsince' q hp b g hform
  | @stop t i evs dm hown hins hdom2 htail =>
    intro _ _ _ _ _ _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := F.instrCases _ _ hins <;>
      simp only [reduceCtorEq] at heq
  | @stopCrash t i k evs rest dm hown hins hdom2 htail _ ih =>
    intro _ _ _ _ _ _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := F.instrCases _ _ hins <;>
      simp only [reduceCtorEq] at heq
  | @answer t i m evs _ ih =>
    intro ht hxev hpair hcomplete hsince q hp b g hform
    obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' : ∀ j ev, x.event j = some ev →
        ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs := by
      intro j ev hj hctx
      rcases hcomplete j ev hj hctx with hmem | hle
      · simp only [List.mem_cons] at hmem
        rcases hmem with hmem | hmem
        · refine Or.inr ?_
          have hji : j = i := congrArg Prod.fst hmem
          rw [hji]
          cases evs with
          | nil =>
            show i ≤ x.size
            exact ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
          | cons q _ =>
            exact Nat.le_of_lt (hbf (hhead q List.mem_cons_self))
        · exact Or.inl hmem
      · refine Or.inr ?_
        cases evs with
        | nil =>
          show j ≤ x.size
          exact le_trans hle ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
        | cons q _ =>
          exact le_trans hle (Nat.le_of_lt (hbf (hhead q List.mem_cons_self)))
    have hsince' : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc →
        ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
      intro b g hcap hpc'
      obtain ⟨a, owner, d, ha, halt, hbound, hcrash⟩ := hsince b g hcap hpc'
      have halt' : a < i := halt
      refine ⟨a, owner, d, ha, ?_, hbound, ?_⟩
      · cases evs with
        | nil =>
          show a < x.size
          have h1 : i < x.size := (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
          omega
        | cons q _ =>
          have h2 : i < q.1 := hbf (hhead q List.mem_cons_self)
          show a < q.1
          omega
      · intro k hk
        rcases hcrash k hk with hk1 | hk2
        · exact Or.inl hk1
        · have hk2' : i ≤ k := hk2
          refine Or.inr ?_
          have hmem := hcomplete k .crash hk (Or.inr rfl)
          rcases hmem with hmem | hmem
          · rcases List.mem_cons.mp hmem with h1 | h1
            · cases h1
            · cases evs with
              | nil => cases h1
              | cons q qs =>
                have hpair2 := List.pairwise_cons.mp hpairtail
                rcases (List.mem_cons.mp h1) with h2 | h2
                · have h3 : (k, Ev.crash) = q := h2
                  have h4 : k = q.1 := congrArg Prod.fst h3
                  show q.1 ≤ k
                  omega
                · have h5 := hpair2.1 (k, Ev.crash) h2
                  have h6 : q.1 < k := hbf h5
                  show q.1 ≤ k
                  omega
          · have hle2 : k ≤ i := hmem
            cases evs with
            | nil =>
              exfalso
              have hki : k = i := by omega
              have hx1 := hxev _ List.mem_cons_self
              rw [← hki] at hx1
              rw [hk] at hx1
              cases hx1
            | cons q _ =>
              exfalso
              have hki : k = i := by omega
              have hx1 := hxev _ List.mem_cons_self
              rw [← hki] at hx1
              rw [hk] at hx1
              cases hx1
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih ht (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
        hcomplete' hsince' q hp b g hform
  | @crash t i evs _ ih =>
    intro _ hxev hpair hcomplete hsince q hp b g hform
    obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' : ∀ j ev, x.event j = some ev →
        ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs := by
      intro j ev hj hctx
      rcases hcomplete j ev hj hctx with hmem | hle
      · simp only [List.mem_cons] at hmem
        rcases hmem with hmem | hmem
        · refine Or.inr ?_
          have hji : j = i := congrArg Prod.fst hmem
          rw [hji]
          cases evs with
          | nil =>
            show i ≤ x.size
            exact ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
          | cons q _ =>
            exact Nat.le_of_lt (hbf (hhead q List.mem_cons_self))
        · exact Or.inl hmem
      · refine Or.inr ?_
        cases evs with
        | nil =>
          show j ≤ x.size
          exact le_trans hle ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
        | cons q _ =>
          exact le_trans hle (Nat.le_of_lt (hbf (hhead q List.mem_cons_self)))
    have hsinceInit : ∀ b g, (TCtl.init (M.code txt) c).cap 1 = ⟨b, g, true⟩ →
        base + 2 ≤ (TCtl.init (M.code txt) c).pc →
        ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
      intro b g hcap _
      exfalso
      have h2 : (⟨0, 0, false⟩ : Handle) = ⟨b, g, true⟩ := hcap
      have h3 : false = true := congrArg Handle.write h2
      cases h3
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih (bInv_init_mem F c) (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2))
        hpairtail hcomplete' hsinceInit q hp b g hform
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _ _ _ _ _ _ _
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.Inout
