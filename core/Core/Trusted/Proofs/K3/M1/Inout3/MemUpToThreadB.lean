module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadEmitB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadSilentB
public import Core.Trusted.Proofs.K3.M1.Inout3.MemUpToEmitTailB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Thread classification and allocation-before-access for `p_mem` over machine
  B, up to a bound `K` (assignment K3-W2b r3): under the classification of all
  events before `K` (`hup`), Pairwise happens-before order in the thread list
  and completeness of the list, every event of an invariant thread at or
  before `K` is allowed, and the allocation creating an accessed cell precedes
  the access in the same segment. The strengthened invariant
  `t.pc ≤ base + 1 → t.cap 1 = noHandle` says no allocation happened yet in
  the segment before the allocation instruction, so there is no second
  allocation per segment: the past-allocation fact `hpast` (an allocation of
  the context before the head in the same segment set the handle register)
  contradicts it. Carried facts: `hpast`, the since-allocation fact `hsince`
  (the handle register came from an earlier allocation), and completeness.
-/

/-- Classification and allocation order of a `p_mem` thread up to `K`. -/
theorem thread_mem_upto {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} (hc0 : c = 0) (hdur : x.durRegion = none)
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {K : Nat}
    (hup : ∀ j ev, j < K → x.event j = some ev → BEventFormMem base ev) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      MemBInv base t → (t.pc ≤ base + 1 → t.cap 1 = noHandle) →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs) →
      (∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < memHeadIdx x evs →
        (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
        t.cap 1 = ⟨b, g, true⟩) →
      (∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      ∀ q ∈ evs, q.1 ≤ K → AllowedBEvMem base c q.2 ∧
        (∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
            none d) ∨
          (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
          ∃ a owner d shp, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
            (fun _ => some (0, 1)) shp) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
            ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k) := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ _ _ _ _ _ q hq _
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm htail ih =>
    intro ht ht2 hxev hpair hcomplete hpast hsince q hq hK
    obtain ⟨hsucc, hsucc2, hcapEq⟩ := thread_mem_silent F hown hins hs hdm ht ht2
    have hpast' : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < memHeadIdx x evs →
        (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc => hcapEq.trans (hpast a b g owner d shp ha halt hnc)
    have hsince' : ∀ b g, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).cap 1 = ⟨b, g, true⟩ →
        base + 2 ≤ ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
      intro b g hcap hpc'
      by_cases htpc : t.pc ≤ base + 1
      · exfalso
        have hno : t.cap 1 = noHandle := ht2 htpc
        rw [← hcapEq, hcap] at hno
        have h3 : (true : Bool) = false := congrArg Handle.write hno
        cases h3
      · exact hsince b g (hcapEq.symm.trans hcap) (by omega)
    exact ih hsucc hsucc2 hxev hpair hcomplete hpast' hsince' q hq hK
  | @emit t t' ins i e evs dm w hown hins hem hdm htail ih =>
    intro ht ht2 hxev hpair hcomplete hpast hsince q hq hK
    have hxevTail : ∀ p ∈ evs, x.event p.1 = some p.2 :=
      fun p hp => hxev p (List.mem_cons_of_mem _ hp)
    obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' : ∀ j ev, x.event j = some ev →
        ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
        (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs :=
      mem_hcomplete_tail hbf hdom hxev hpair hcomplete
    have hiK : i ≤ K := by
      rcases List.mem_cons.mp hq with h1 | h1
      · have h3 : q.1 = i := congrArg Prod.fst h1
        omega
      · have h2 : i < q.1 := hbf (hheadPair q h1)
        omega
    have hpastAt : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
        t.cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc => hpast a b g owner d shp ha halt hnc
    have hsinceAt : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k :=
      fun b g hcap hpc' => hsince b g hcap hpc'
    have hupI : ∀ j ev, j < i → x.event j = some ev → BEventFormMem base ev :=
      fun j ev hj hev => hup j ev (lt_of_lt_of_le hj hiK) hev
    obtain ⟨hsucc, hsucc2, hheadAllocBefore, hheadAllowed⟩ :=
      thread_mem_emit (evs := evs) F hown hins hem hdm hc0 hdur hupI ht ht2 hpastAt hsinceAt
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨hheadAllowed, hheadAllocBefore⟩
    · exact thread_mem_emit_upto_tail F hc0 hdur hbf hdom hown hins hem hdm ht ht2 hupI
        hxev hpair hcomplete hpastAt hsinceAt hsucc hsucc2 ih q hq hK
  | @tick t p i evs hown htk hu htail ih =>
    intro ht ht2 hxev hpair hcomplete hpast hsince q hq hK
    have ht0 := ht
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    have hsucc : MemBInv base { t with owed := some { p with ticked := true } } := by
      rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
      · rw [h0] at hown
        cases hown
      · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
        subst hpp
        exact ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap,
          Or.inr ⟨_, rfl, hcorr⟩, hregp⟩
    have hxevTail : ∀ p2 ∈ evs, x.event p2.1 = some p2.2 :=
      fun p2 hp => hxev p2 (List.mem_cons_of_mem _ hp)
    obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' := mem_hcomplete_tail hbf hdom hxev hpair hcomplete
    have hpastAt : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
        t.cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc => hpast a b g owner d shp ha halt hnc
    have hsinceAt : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k :=
      fun b g hcap hpc' => hsince b g hcap hpc'
    have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
      (fun b g owner d shp heq => by cases heq) rfl
    have hsince' := mem_hsince_tail hsinceAt rfl (fun h => h)
      (mem_head_le_tail hbf hdom hxev hpair)
      (mem_crash_tail_conv hbf hdom (by intro hcr; cases hcr) hxev hpair hcomplete)
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hw.dur p.ins p.w p.view,
        p.ins.readsArrival, rfl⟩)))), ?_⟩
      intro b g hform
      rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih hsucc ht2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  | @touch t p i evs hown htk htail ih =>
    intro ht ht2 hxev hpair hcomplete hpast hsince q hq hK
    have ht0 := ht
    obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
    have hsucc : MemBInv base { t with owed := none } := by
      rcases howed with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
      · rw [h0] at hown
        cases hown
      · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
        subst hpp
        refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap,
          Or.inl ⟨rfl, ?_⟩, hregp⟩
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ |
          ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inl hpc))
        · rcases hpc with hpc | hpc
          · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc)))))))))
    have hxevTail : ∀ p2 ∈ evs, x.event p2.1 = some p2.2 :=
      fun p2 hp => hxev p2 (List.mem_cons_of_mem _ hp)
    obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' := mem_hcomplete_tail hbf hdom hxev hpair hcomplete
    have hpastAt : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
        t.cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc => hpast a b g owner d shp ha halt hnc
    have hsinceAt : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k :=
      fun b g hcap hpc' => hsince b g hcap hpc'
    have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
      (fun b g owner d shp heq => by cases heq) rfl
    have hsince' := mem_hsince_tail hsinceAt rfl (fun h => h)
      (mem_head_le_tail hbf hdom hxev hpair)
      (mem_crash_tail_conv hbf hdom (by intro hcr; cases hcr) hxev hpair hcomplete)
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p.cell,
        hw.touch (x.uarchAt i p.cell) p.ins p.touch, rfl⟩))))), ?_⟩
      intro b g hform
      rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih hsucc ht2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  | @spec t i pc n w ds sc evs dm hown hdom2 hpcEq hn htr _ ih =>
    intro ht ht2 hxev hpair hcomplete hpast hsince q hq hK
    have ht2copy := ht2
    have htcopy := ht
    obtain ⟨-, -, -, -, -, -, -, howed, -⟩ := htcopy
    have hxevTail : ∀ p ∈ evs, x.event p.1 = some p.2 :=
      fun p hp => hxev p (List.mem_cons_of_mem _ hp)
    obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
    have hsinceAt : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k :=
      fun b g hcap hpc' => hsince b g hcap hpc'
    have hpastAt : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
        t.cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc => hpast a b g owner d shp ha halt hnc
    have hcomplete' := mem_hcomplete_tail hbf hdom hxev hpair hcomplete
    have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
      (fun b g owner d shp heq => by cases heq) rfl
    have hsince' := mem_hsince_tail hsinceAt rfl (fun h => h)
      (mem_head_le_tail hbf hdom hxev hpair)
      (mem_crash_tail_conv hbf hdom (by intro hcr; cases hcr) hxev hpair hcomplete)
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · rcases howed with ⟨-, hpc⟩ | ⟨p0, h0, -⟩
      · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, ?_⟩))))))))), ?_⟩
        · rw [hpcEq]
          exact hpc
        · intro b g hform
          rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
      · rw [h0] at hown
        cases hown
    · -- the invariant at the tail is the invariant at the head
      have ht' : MemBInv base t := by
        obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed2, hregp⟩ := ht
        exact ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed2, hregp⟩
      exact ih ht' ht2copy hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  | @stop t i evs dm hown hins hdom2 htail =>
    intro _ _ _ _ _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := F.instrCases _ _ hins <;>
      simp only [reduceCtorEq] at heq
  | @stopCrash t i k evs rest dm hown hins hdom2 htail _ ih =>
    intro _ _ _ _ _ _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ |
      ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) := F.instrCases _ _ hins <;>
      simp only [reduceCtorEq] at heq
  | @answer t i m evs _ ih =>
    intro ht ht2 hxev hpair hcomplete hpast hsince q hq hK
    have hxevTail : ∀ p ∈ evs, x.event p.1 = some p.2 :=
      fun p hp => hxev p (List.mem_cons_of_mem _ hp)
    obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' := mem_hcomplete_tail hbf hdom hxev hpair hcomplete
    have hpastAt : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
        t.cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc => hpast a b g owner d shp ha halt hnc
    have hsinceAt : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < i ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k :=
      fun b g hcap hpc' => hsince b g hcap hpc'
    have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
      (fun b g owner d shp heq => by cases heq) rfl
    have hsince' := mem_hsince_tail hsinceAt rfl (fun h => h)
      (mem_head_le_tail hbf hdom hxev hpair)
      (mem_crash_tail_conv hbf hdom (by intro hcr; cases hcr) hxev hpair hcomplete)
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))), ?_⟩
      intro b g hform
      rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih ht ht2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  | @crash t i evs _ ih =>
    intro _ _ hxev hpair hcomplete _ _ q hq hK
    have hxevTail : ∀ p ∈ evs, x.event p.1 = some p.2 :=
      fun p hp => hxev p (List.mem_cons_of_mem _ hp)
    obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
    have hcomplete' := mem_hcomplete_tail hbf hdom hxev hpair hcomplete
    have hpast' : ∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < memHeadIdx x evs →
        (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
        (TCtl.init (M.code txt) c).cap 1 = ⟨b, g, true⟩ :=
      fun a b g owner d shp ha halt hnc =>
        (mem_hpast_crash_absurd hbf hdom hxev hpair hcomplete a b g owner d shp ha halt hnc).elim
    have hsince' : ∀ b g, (TCtl.init (M.code txt) c).cap 1 = ⟨b, g, true⟩ →
        base + 2 ≤ (TCtl.init (M.code txt) c).pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
      intro b g hcap _
      exfalso
      have h2 : (⟨0, 0, false⟩ : Handle) = ⟨b, g, true⟩ := hcap
      have h3 : false = true := congrArg Handle.write h2
      cases h3
    have ht2init : (TCtl.init (M.code txt) c).pc ≤ base + 1 →
        (TCtl.init (M.code txt) c).cap 1 = noHandle := fun _ => rfl
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), ?_⟩
      intro b g hform
      rcases hform with ⟨rf, v, d, heq⟩ | ⟨d, heq⟩ <;> cases heq
    · exact ih (bInv_init_mem F c) ht2init hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _ _ _ _ _
    rw [hc] at hg
    cases hg

/-- Thread classification of `p_mem` up to `K`, without allocation failure:
    the bound `K`, the classification before `K`, and the two segment facts at
    the thread start give the classification of every earlier event. -/
theorem thread_mem_class_upto {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} (hc0 : c = 0) (hdur : x.durRegion = none)
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {K : Nat}
    (hup : ∀ j ev, j < K → x.event j = some ev → BEventFormMem base ev) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      MemBInv base t → (t.pc ≤ base + 1 → t.cap 1 = noHandle) →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      (∀ i e, x.event i = some e → ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) →
        (i, e) ∈ evs ∨ i ≤ memHeadIdx x evs) →
      (∀ a b g owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) →
        a < memHeadIdx x evs →
        (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
        t.cap 1 = ⟨b, g, true⟩) →
      (∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d shp,
        x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1)) shp) ∧
        a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
        ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
      ∀ q ∈ evs, q.1 ≤ K → AllowedBEvMem base c q.2 := by
  intro t evs hth ht ht2 hxev hpair hcomplete hpast hsince q hq hK
  exact (thread_mem_upto F hc hc0 hdur hbf hdom hup hth ht ht2 hxev hpair hcomplete
    hpast hsince q hq hK).1

end Gabbro.Core.Goal.M1.Inout
