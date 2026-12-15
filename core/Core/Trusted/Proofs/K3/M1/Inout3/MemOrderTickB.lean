module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemOrderEmitB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The tick and touch cases of the allocation-before-access order fact for
  `p_mem` over machine B (assignment K3-W2b), extracted from `MemOrderB.lean`
  so each file stays below the size limit: neither the tick nor the touch
  changes the control, the handle or the address, so `hsince` is kept verbatim
  for the tail.
-/

/-- Tick case of allocation before access in a `p_mem` thread. -/
theorem thread_mem_alloc_before_tick {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {h : Hw} (hc : h.cpuFaults = false)
    {c : Ctx}
    (hallocFail : ∀ i d, x.event i ≠
      some (.allocFail c 512 0 .data 0 d (fun _ => some (0, 1)) false))
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size)
    {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (hown : t.owed = some p) (htk : p.ticked = false) (hu : x.uarchAt i p.cell = p.w)
    (htail : Thread x (M.code txt) h c { t with owed := some { p with ticked := true } } evs)
    (ih : MemBInv base { t with owed := some { p with ticked := true } } →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs) →
      (∀ b g, ({ t with owed := some { p with ticked := true } }).cap 1 = ⟨b, g, true⟩ →
        base + 2 ≤ ({ t with owed := some { p with ticked := true } }).pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      ∀ q ∈ evs, ∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩
          ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
      ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k)
    (ht : MemBInv base t)
    (hxev : ∀ q ∈ (i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs, x.event q.1 = some q.2)
    (hpair : ((i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs).Pairwise
        (fun p q => Hb x p.1 q.1))
    (hcomplete : (∀ j ev, x.event j = some ev → ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ ((i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) ∨ j ≤ memHeadIdx
        x ((i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)))
    (hsince : (∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x ((i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx
        x ((i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs) ≤ k))
    (q : Nat × Ev) (hp : q ∈ ((i, .tick c (h.dur p.ins p.w p.view) p.ins.readsArrival) :: evs)) (b g : Nat)
    (hform : ((∃ rf v d, q.2 = .access ⟨b, g, true⟩
          ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d))) :
    ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k := by
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
    have hsucc : MemBInv base { t with owed := some { p with ticked := true } } := by
      rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
      · rw [h0] at hown
        cases hown
      · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
        subst hpp
        exact ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap,
          Or.inr ⟨_, rfl, hcorr⟩, hregp⟩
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
    have hsince' : ∀ b g, ({ t with owed := some { p with ticked := true } }).cap 1 =
        ⟨b, g, true⟩ → base + 2 ≤ ({ t with owed := some { p with ticked := true } }).pc →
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
    · exact ih hsucc (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
        hcomplete' hsince' q hp b g hform

/-- Touch case of allocation before access in a `p_mem` thread. -/
theorem thread_mem_alloc_before_touch {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {h : Hw} (hc : h.cpuFaults = false)
    {c : Ctx}
    (hallocFail : ∀ i d, x.event i ≠
      some (.allocFail c 512 0 .data 0 d (fun _ => some (0, 1)) false))
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size)
    {t : TCtl} {p : Pending} {i : Nat} {evs : List (Nat × Ev)}
    (hown : t.owed = some p) (htk : p.ticked = true)
    (htail : Thread x (M.code txt) h c { t with owed := none } evs)
    (ih : MemBInv base { t with owed := none } →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs) →
      (∀ b g, ({ t with owed := none }).cap 1 = ⟨b, g, true⟩ →
        base + 2 ≤ ({ t with owed := none }).pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      ∀ q ∈ evs, ∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩
          ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
      ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k)
    (ht : MemBInv base t)
    (hxev : ∀ q ∈ (i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs, x.event q.1 = some q.2)
    (hpair : ((i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs).Pairwise
        (fun p q => Hb x p.1 q.1))
    (hcomplete : (∀ j ev, x.event j = some ev → ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ ((i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) ∨ j ≤ memHeadIdx
        x ((i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs)))
    (hsince : (∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
        a < memHeadIdx x ((i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) ∧ b + 512
        ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx
        x ((i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs) ≤ k))
    (q : Nat × Ev) (hp : q ∈ ((i, .touch c p.cell (h.touch (x.uarchAt i p.cell) p.ins p.touch)) :: evs)) (b g : Nat)
    (hform : ((∃ rf v d, q.2 = .access ⟨b, g, true⟩
          ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d))) :
    ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k := by
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    obtain ⟨hhead, hpairtail⟩ := List.pairwise_cons.mp hpair
    have hsucc : MemBInv base { t with owed := none } := by
      rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
      · rw [h0] at hown
        cases hown
      · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
        subst hpp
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
    have hsince' : ∀ b g, ({ t with owed := none }).cap 1 = ⟨b, g, true⟩ →
        base + 2 ≤ ({ t with owed := none }).pc →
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
    · exact ih hsucc (fun p hp2 => hxev p (List.mem_cons_of_mem _ hp2)) hpairtail
        hcomplete' hsince' q hp b g hform

end Gabbro.Core.Goal.M1.Inout
