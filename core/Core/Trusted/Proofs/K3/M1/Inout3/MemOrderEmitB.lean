module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emit case of the allocation-before-access order fact for `p_mem` over
  machine B (assignment K3-W2b), extracted from `MemOrderB.lean` so each file
  stays below the size limit: the head event is an instruction event, and the
  creating allocation is carried through the tail by `hsince`, updated at the
  allocation itself and kept through every other instruction.
-/

/-- The head index of an event list, or the size of the execution when empty. -/
def memHeadIdx (x : Execution) : List (Nat × Ev) → Nat
  | [] => x.size
  | (i, _) :: _ => i

/-- Emit case of allocation before access in a `p_mem` thread. -/
theorem thread_mem_alloc_before_emit {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {h : Hw} (hc : h.cpuFaults = false)
    {c : Ctx}
    (hallocFail : ∀ i d, x.event i ≠
      some (.allocFail c 512 0 .data 0 d (fun _ => some (0, 1)) false))
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size)
    {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hem : Emits x h (fun ins' => h.dur ins' w (t.view ins')) c i
      (t.atJoin (M.code txt).joinAt) ins e t')
    (hdm : x.DomainAt c i dm)
    (htail : Thread x (M.code txt) h c
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell dm, w, false⟩ }
      evs)
    (ih : MemBInv base
        { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell dm, w, false⟩ } →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs) →
      (∀ b g, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell dm, w, false⟩ }).cap 1 =
        ⟨b, g, true⟩ → base + 2 ≤ ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          h.timingCell dm, w, false⟩ }).pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      ∀ q ∈ evs, ∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
          none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
      ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k)
    (ht : MemBInv base t) (hxev : ∀ p ∈ (i, e) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e) :: evs).Pairwise (fun p q => Hb x p.1 q.1))
    (hcomplete : (∀ j ev, x.event j = some ev → ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ ((i, e) :: evs) ∨ j ≤ memHeadIdx x ((i, e) :: evs)))
    (hsince : (∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x ((i, e) :: evs) ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x ((i, e) :: evs) ≤ k))
    (q : Nat × Ev) (hp : q ∈ ((i, e) :: evs)) (b g : Nat)
    (hform : ((∃ rf v d, q.2 = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
          none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d))) :
    ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k := by
    have ht0 := ht
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    obtain ⟨hpcbase, hreg0ge, hreg2le, hreg2ge, hreg3le, hreg4, hcapge, hreg3lt⟩ := hregp
    have hsucc := (thread_mem_emit F hown hins hem hdm hallocFail hxev ht0
      (fun hB hx p hp => thread_mem_class F hc hallocFail htail hB hx p hp)).1
    obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
    have hheadlt : ∀ q ∈ evs, i < q.1 := fun q hq => hbf (hhead q hq)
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
            have h2 : (x.event i).isSome = true := by
              rw [hxev _ List.mem_cons_self]
              rfl
            exact (hdom i).mp h2 |>.le
          | cons q _ =>
            exact Nat.le_of_lt (hheadlt q List.mem_cons_self)
        · exact Or.inl hmem
      · refine Or.inr ?_
        have h1 : j ≤ i := hle
        cases evs with
        | nil =>
          show j ≤ x.size
          exact le_trans h1 ((hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)).le
        | cons q _ =>
          exact le_trans h1 (Nat.le_of_lt (hheadlt q List.mem_cons_self))
    obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
      ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := F.instrCases _ _ hins
    · cases hem
    · cases hem with
      | @alloc _ _ _ _ _ _ _ ba gen owner hdom2 hpos hpage hbound hdur hgen =>
        have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 := hreg0ge (by omega)
        have hbound512 : ba + 512 ≤ 2 ^ 64 := by
          have hb2 : ba + (t.atJoin (M.code txt).joinAt).reg 0 ≤ 2 ^ 64 := hbound
          rwa [hreg0A] at hb2
        have hsince' : ∀ b g,
            ({ (t.atJoin (M.code txt).joinAt) with
              cap := fun r => if r = 1 then ⟨ba, gen, true⟩
                else (t.atJoin (M.code txt).joinAt).cap r,
              capLab := fun r => if r = 1 then
                joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)
                else (t.atJoin (M.code txt).joinAt).capLab r,
              pc := (t.atJoin (M.code txt).joinAt).pc + 1 } :
              TCtl).cap 1 = ⟨b, g, true⟩ → base + 2 ≤
              ({ (t.atJoin (M.code txt).joinAt) with
                cap := fun r => if r = 1 then ⟨ba, gen, true⟩
                  else (t.atJoin (M.code txt).joinAt).cap r,
                capLab := fun r => if r = 1 then
                  joinLabel ((t.atJoin (M.code txt).joinAt).lab 0)
                    ((t.atJoin (M.code txt).joinAt).ctlLab)
                  else (t.atJoin (M.code txt).joinAt).capLab r,
                pc := (t.atJoin (M.code txt).joinAt).pc + 1 } :
                TCtl).pc → ∃ a owner d,
          x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
          a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
          intro b g hcap _
          have hcap1 : (⟨ba, gen, true⟩ : Handle) = ⟨b, g, true⟩ := hcap
          have hba : ba = b := congrArg Handle.base hcap1
          have hgen : gen = g := congrArg Handle.gen hcap1
          subst hba
          subst hgen
          refine ⟨i, owner, h.dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) w
            (t.view (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)), ?_, ?_, hbound512, ?_⟩
          · have hx := hxev _ List.mem_cons_self
            rwa [hreg0A] at hx
          · cases evs with
            | nil =>
              show i < x.size
              exact (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
            | cons q _ =>
              exact hheadlt q List.mem_cons_self
          · intro k hk
            rcases hcomplete k .crash hk (Or.inr rfl) with hmem | hle
            · simp only [List.mem_cons] at hmem
              rcases hmem with hmem | hmem
              · cases hmem
              · refine Or.inr ?_
                cases evs with
                | nil => cases hmem
                | cons q qs =>
                  have h1 : (k, Ev.crash) ∈ q :: qs := hmem
                  have h2 := hheadlt q List.mem_cons_self
                  rcases (List.mem_cons.mp h1) with h1 | h1
                  · have h3 : (k, Ev.crash) = q := h1
                    have h4 : k = q.1 := congrArg Prod.fst h3
                    show q.1 ≤ k
                    omega
                  · have h3 : (q.1) ≤ k := by
                      have hpair2 := List.pairwise_cons.mp hpairtail
                      have h5 := hpair2.1 (k, Ev.crash) h1
                      have h6 : q.1 < k := hbf h5
                      omega
                    exact h3
            · exact Or.inl hle
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
        · exact ih hsucc (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
            hcomplete' hsince' q hp b g hform
      | @allocFail _ _ _ _ _ _ _ hfail =>
        exfalso
        have hx := hxev _ List.mem_cons_self
        rw [show (t.atJoin (M.code txt).joinAt).reg 0 = 512 from hreg0ge (by omega)] at hx
        exact hallocFail i _ hx
    · cases hem
    · cases hem
    · cases hem with
      | @store _ _ _ _ _ _ _ _ hA =>
        have hsince' : ∀ b3 g3,
            (((t.atJoin (M.code txt).joinAt).next).cap 1 = ⟨b3, g3, true⟩) →
            base + 2 ≤ (((t.atJoin (M.code txt).joinAt).next).pc) → ∃ a owner d,
          x.event a = some (.alloc c b3 512 g3 owner 0 .data 0 d (fun _ => some (0, 1))) ∧
          a < memHeadIdx x evs ∧ b3 + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
          intro b3 g3 hcap3 hpc3
          have hcap3' : t.cap 1 = ⟨b3, g3, true⟩ := hcap3
          have hpc3' : base + 2 ≤ t.pc := by
            have h1 : base + 2 ≤ t.pc + 1 := hpc3
            omega
          obtain ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩ := hsince b3 g3 hcap3' hpc3'
          have halt' : a < i := halt
          refine ⟨a, owner, d, ha, ?_, hbound3, ?_⟩
          · cases evs with
            | nil =>
              show a < x.size
              have h1 : i < x.size := (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
              omega
            | cons q _ =>
              have h2 : i < q.1 := hheadlt q List.mem_cons_self
              show a < q.1
              omega
          · intro k hk
            rcases hcrash3 k hk with hk1 | hk2
            · exact Or.inl hk1
            · have hk2' : i ≤ k := hk2
              refine Or.inr ?_
              cases evs with
              | nil =>
                exfalso
                have hmem := hcomplete k .crash hk (Or.inr rfl)
                rcases hmem with hmem | hmem
                · rcases List.mem_cons.mp hmem with h1 | h1
                  · cases h1
                  · cases h1
                · have hle2 : k ≤ i := hmem
                  have hki : k = i := by omega
                  have hx1 := hxev _ List.mem_cons_self
                  rw [← hki] at hx1
                  rw [hk] at hx1
                  cases hx1
              | cons q qs =>
                have hmem := hcomplete k .crash hk (Or.inr rfl)
                rcases hmem with hmem | hmem
                · rcases List.mem_cons.mp hmem with h1 | h1
                  · cases h1
                  · have hpair2 := List.pairwise_cons.mp hpairtail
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
                  exfalso
                  have hki : k = i := by omega
                  have hx1 := hxev _ List.mem_cons_self
                  rw [← hki] at hx1
                  rw [hk] at hx1
                  cases hx1
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩
          · have hkind : AccessKind.write = .read :=
              congrArg (fun ev : Ev => match ev with
                | .access _ e _ _ => e.kind | _ => .read) heq
            cases hkind
          · have hcap1eq : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b, g, true⟩ := by
              have heq2 : _ = Ev.access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩
                  none d := heq
              have h2 := congrArg (fun ev : Ev => match ev with
                | .access h _ _ _ => h | _ => (⟨0, 0, false⟩ : Handle)) heq2
              exact h2
            have hcap1t : t.cap 1 = ⟨b, g, true⟩ := hcap1eq
            obtain ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩ :=
              hsince b g hcap1t (by omega)
            exact ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩
        · exact ih hsucc (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
            hcomplete' hsince' q hp b g hform
    · cases hem with
      | @load _ _ _ _ _ _ _ v lb hRead _ _ =>
        have hsince' : ∀ b3 g3,
            ((((t.atJoin (M.code txt).joinAt).put 3 v
              (joinLabel (joinLabel lb ((t.atJoin (M.code txt).joinAt).lab 4))
                (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)))).next).cap 1 =
              ⟨b3, g3, true⟩) →
            base + 2 ≤ ((((t.atJoin (M.code txt).joinAt).put 3 v
              (joinLabel (joinLabel lb ((t.atJoin (M.code txt).joinAt).lab 4))
                (joinLabel ((t.atJoin (M.code txt).joinAt).capLab 1)
                  ((t.atJoin (M.code txt).joinAt).ctlLab)))).next).pc) →
            ∃ a owner d,
          x.event a = some (.alloc c b3 512 g3 owner 0 .data 0 d (fun _ => some (0, 1))) ∧
          a < memHeadIdx x evs ∧ b3 + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
          intro b3 g3 hcap3 hpc3
          have hcap3' : t.cap 1 = ⟨b3, g3, true⟩ := hcap3
          have hpc3' : base + 2 ≤ t.pc := by
            have h1 : base + 2 ≤ t.pc + 1 := hpc3
            omega
          obtain ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩ := hsince b3 g3 hcap3' hpc3'
          have halt' : a < i := halt
          refine ⟨a, owner, d, ha, ?_, hbound3, ?_⟩
          · cases evs with
            | nil =>
              show a < x.size
              have h1 : i < x.size := (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
              omega
            | cons q _ =>
              have h2 : i < q.1 := hheadlt q List.mem_cons_self
              show a < q.1
              omega
          · intro k hk
            rcases hcrash3 k hk with hk1 | hk2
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
        · rcases hform with ⟨rf, v3, d, heq⟩ | ⟨d, heq⟩
          · have hcap1eq : (t.atJoin (M.code txt).joinAt).cap 1 = ⟨b, g, true⟩ := by
              have heq2 : _ = Ev.access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v3, rf, 1, 0, 0⟩
                  none d := heq
              have h2 := congrArg (fun ev : Ev => match ev with
                | .access h _ _ _ => h | _ => (⟨0, 0, false⟩ : Handle)) heq2
              exact h2
            have hcap1t : t.cap 1 = ⟨b, g, true⟩ := hcap1eq
            obtain ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩ :=
              hsince b g hcap1t (by omega)
            exact ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩
          · have hkind : AccessKind.read = .write :=
              congrArg (fun ev : Ev => match ev with
                | .access _ e _ _ => e.kind | _ => .read) heq
            cases hkind
        · exact ih hsucc (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
            hcomplete' hsince' q hp b g hform
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ _ hA =>
        have hsince' : ∀ b3 g3,
            (((t.atJoin (M.code txt).joinAt).next).cap 1 = ⟨b3, g3, true⟩) →
            base + 2 ≤ (((t.atJoin (M.code txt).joinAt).next).pc) → ∃ a owner d,
          x.event a = some (.alloc c b3 512 g3 owner 0 .data 0 d (fun _ => some (0, 1))) ∧
          a < memHeadIdx x evs ∧ b3 + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
          intro b3 g3 hcap3 hpc3
          have hcap3' : t.cap 1 = ⟨b3, g3, true⟩ := hcap3
          have hpc3' : base + 2 ≤ t.pc := by
            have h1 : base + 2 ≤ t.pc + 1 := hpc3
            omega
          obtain ⟨a, owner, d, ha, halt, hbound3, hcrash3⟩ := hsince b3 g3 hcap3' hpc3'
          have halt' : a < i := halt
          refine ⟨a, owner, d, ha, ?_, hbound3, ?_⟩
          · cases evs with
            | nil =>
              show a < x.size
              have h1 : i < x.size := (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
              omega
            | cons q _ =>
              have h2 : i < q.1 := hheadlt q List.mem_cons_self
              show a < q.1
              omega
          · intro k hk
            rcases hcrash3 k hk with hk1 | hk2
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
        · exact ih hsucc (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
            hcomplete' hsince' q hp b g hform
    · cases hem

end Gabbro.Core.Goal.M1.Inout
