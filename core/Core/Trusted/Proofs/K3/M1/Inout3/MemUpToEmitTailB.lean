module

public import Core.Trusted.Proofs.K3.M1.Inout3.MemThreadEmitB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The emit tail of the up-to classification for `p_mem` over machine B
  (assignment K3-W2b r3): after an emitting instruction of context `0`, the
  past-allocation and since-allocation segment facts are carried to the
  successor state — at the allocation itself from the head event (an earlier
  allocation in the segment contradicts the empty handle register), at the
  store, load and send by the generic tail lemmas — and the remaining events
  satisfy the classification and allocation order by the induction hypothesis.
-/

/-- Emit tail of the up-to classification for `p_mem`. -/
theorem thread_mem_emit_upto_tail {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx} (hc0 : c = 0)
    (hdur : x.durRegion = none)
    (hbf : ∀ {i j : Nat}, Hb x i j → i < j)
    (hdom : ∀ i, (x.event i).isSome = true ↔ i < x.size) {K : Nat}
    {t t' : TCtl} {ins : Instr} {i : Nat} {e : Ev} {evs : List (Nat × Ev)} {dm w : Nat}
    (hown : t.owed = none) (hins : (M.code txt).instr t.pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i
      (t.atJoin (M.code txt).joinAt) ins e t')
    (hdm : x.DomainAt c i dm)
    (ht : MemBInv base t) (ht2 : t.pc ≤ base + 1 → t.cap 1 = noHandle)
    (hupI : ∀ j ev, j < i → x.event j = some ev → BEventFormMem base ev)
    (hxev : ∀ p ∈ (i, e) :: evs, x.event p.1 = some p.2)
    (hpair : ((i, e) :: evs).Pairwise (fun p q => Hb x p.1 q.1))
    (hcomplete : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ ((i, e) :: evs) ∨ j ≤ memHeadIdx x ((i, e) :: evs))
    (hpastAt : ∀ a b g owner d,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) →
      a < i → (∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k) →
      t.cap 1 = ⟨b, g, true⟩)
    (hsinceAt : ∀ b g, t.cap 1 = ⟨b, g, true⟩ → base + 2 ≤ t.pc → ∃ a owner d,
      x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
      a < i ∧ b + 512 ≤ 2 ^ 64 ∧
      ∀ k, x.event k = some .crash → k ≤ a ∨ i ≤ k)
    (hsucc : MemBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ })
    (hsucc2 : ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }.pc ≤ base + 1 →
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).cap 1 = noHandle))
    (ih : MemBInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ } →
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }.pc ≤ base + 1 →
          ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).cap 1 = noHandle) →
        (∀ p ∈ evs, x.event p.1 = some p.2) →
        evs.Pairwise (fun p q => Hb x p.1 q.1) →
        (∀ j ev, x.event j = some ev →
          ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
          (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs) →
        (∀ a b g owner d,
          x.event a = some (.alloc c b 512 g owner 0 .data 0 d
            (fun _ => some (0, 1))) →
          a < memHeadIdx x evs →
          (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
          ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).cap 1 = ⟨b, g, true⟩) →
        (∀ b g, ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).cap 1 = ⟨b, g, true⟩ →
          base + 2 ≤ ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).pc → ∃ a owner d,
          x.event a = some (.alloc c b 512 g owner 0 .data 0 d
            (fun _ => some (0, 1))) ∧
          a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
        ∀ q ∈ evs, q.1 ≤ K → AllowedBEvMem base c q.2 ∧
          (∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
              none d) ∨
            (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
            ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
              (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
              ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k)) :
    ∀ q ∈ evs, q.1 ≤ K → AllowedBEvMem base c q.2 ∧
      (∀ b g, ((∃ rf v d, q.2 = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩
          none d) ∨
        (∃ d, q.2 = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) →
        ∃ a owner d, x.event a = some (.alloc c b 512 g owner 0 .data 0 d
          (fun _ => some (0, 1))) ∧ a < q.1 ∧ b + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ q.1 ≤ k) := by
  have hxevTail : ∀ p ∈ evs, x.event p.1 = some p.2 :=
    fun p hp => hxev p (List.mem_cons_of_mem _ hp)
  obtain ⟨hheadPair, hpairTail⟩ := List.pairwise_cons.mp hpair
  have hcomplete' : ∀ j ev, x.event j = some ev →
      ((ev.ctx = c ∧ ev.ofHw = false) ∨ ev = .crash) →
      (j, ev) ∈ evs ∨ j ≤ memHeadIdx x evs :=
    mem_hcomplete_tail hbf hdom hxev hpair hcomplete
  have hheadLe : i ≤ memHeadIdx x evs := mem_head_le_tail hbf hdom hxev hpair
  have hcrashConv : ∀ k a, x.event k = some .crash → (k ≤ a ∨ i ≤ k) →
      (k ≤ a ∨ memHeadIdx x evs ≤ k) := by
    apply mem_crash_tail_conv hbf hdom _ hxev hpair hcomplete
    intro hcr
    obtain (⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩ |
      ⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩ | ⟨hpcx, rfl⟩) := F.instrCases _ _ hins <;>
      cases hem <;> cases hcr
  obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ |
    ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) := F.instrCases _ _ hins
  · cases hem
  · cases hem with
    | @alloc _ _ _ _ _ _ _ ba gen owner hdom2 hpos hpage hbound hdur2 hgen =>
      have hreg0A : (t.atJoin (M.code txt).joinAt).reg 0 = 512 :=
        (ht.2.2.2.2.2.2.2.2).2.1 (by omega)
      have hbound512 : ba + 512 ≤ 2 ^ 64 := by
        have hb2 : ba + (t.atJoin (M.code txt).joinAt).reg 0 ≤ 2 ^ 64 := hbound
        rwa [hreg0A] at hb2
      have hpast' : ∀ a b g o d,
          x.event a = some (.alloc c b 512 g o 0 .data 0 d (fun _ => some (0, 1))) →
          a < memHeadIdx x evs →
          (∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k) →
          ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).cap 1 = ⟨b, g, true⟩ := by
        intro a b g o d ha halt hnc
        rcases lt_trichotomy a i with hlt | heq | hgt
        · exfalso
          have hcap := hpastAt a b g o d ha hlt (fun k hk => by
            rcases hnc k hk with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (le_trans hheadLe h1))
          have hno : t.cap 1 = noHandle := ht2 (by omega)
          rw [hcap] at hno
          have h3 : (true : Bool) = false := congrArg Handle.write hno
          cases h3
        · have hx1 := hxev _ List.mem_cons_self
          rw [hreg0A] at hx1
          rw [heq] at ha
          cases (Option.some.inj (hx1.symm.trans ha))
          rfl
        · exfalso
          rcases hcomplete a _ ha (Or.inl ⟨rfl, rfl⟩) with hmem | hle2
          · simp only [List.mem_cons] at hmem
            rcases hmem with hmem | hmem
            · have hji : a = i := congrArg Prod.fst hmem
              omega
            · cases evs with
              | nil => cases hmem
              | cons q2 qs =>
                have halt' : a < q2.1 := halt
                rcases List.mem_cons.mp hmem with h1 | h1
                · have h3 : a = q2.1 := congrArg Prod.fst h1
                  omega
                · have hpair2 := List.pairwise_cons.mp hpairTail
                  have h5 : q2.1 < a := hbf (hpair2.1 _ h1)
                  omega
          · omega
      have hsince' : ∀ b g,
          ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).cap 1 = ⟨b, g, true⟩ →
          base + 2 ≤ ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
            hw.timingCell dm, w, false⟩ }).pc → ∃ a owner d,
          x.event a = some (.alloc c b 512 g owner 0 .data 0 d (fun _ => some (0, 1))) ∧
          a < memHeadIdx x evs ∧ b + 512 ≤ 2 ^ 64 ∧
          ∀ k, x.event k = some .crash → k ≤ a ∨ memHeadIdx x evs ≤ k := by
        intro b g hcap _
        have hcap1 : (⟨ba, gen, true⟩ : Handle) = ⟨b, g, true⟩ := hcap
        have hba : ba = b := congrArg Handle.base hcap1
        have hgen : gen = g := congrArg Handle.gen hcap1
        subst hba
        subst hgen
        refine ⟨i, owner, hw.dur (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) w
          (t.view (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false)), ?_, ?_, hbound512, ?_⟩
        · have hx := hxev _ List.mem_cons_self
          rwa [hreg0A] at hx
        · cases evs with
          | nil =>
            show i < x.size
            exact (hdom i).mp (by rw [hxev _ List.mem_cons_self]; rfl)
          | cons q2 _ =>
            exact hbf (hheadPair q2 List.mem_cons_self)
        · intro k hk
          exact hcrashConv k i hk (Or.inr (Nat.le_refl i))
      exact fun q hq hK => ih hsucc hsucc2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
    | @allocFail _ _ _ _ _ _ _ hfail =>
      exfalso
      have hreg0A0 : (t.atJoin (M.code txt).joinAt).reg 0 = 512 :=
        (ht.2.2.2.2.2.2.2.2).2.1 (by omega)
      rw [hreg0A0] at hfail
      rcases hfail with h0 | hfail
      · omega
      · exact mem_allocFail_absurd hdur hc0 hfail hupI (by
          intro b g owner d a ha hai hnc
          have hcap : t.cap 1 = ⟨b, g, true⟩ := hpastAt a b g owner d ha hai (fun k hk => by
            by_cases hka : k ≤ a
            · exact Or.inl hka
            · by_cases hik : i ≤ k
              · exact Or.inr hik
              · exfalso
                exact hnc k (by omega) (by omega) hk)
          have hno : t.cap 1 = noHandle := ht2 (by omega)
          rw [hcap] at hno
          have h3 : (true : Bool) = false := congrArg Handle.write hno
          cases h3)
  · cases hem
  · cases hem
  · cases hem with
    | @store _ _ _ _ _ _ _ _ hA =>
      have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
        (fun b g owner d heq => by cases heq) rfl
      have hsince' := mem_hsince_tail hsinceAt rfl (fun _ => by omega) hheadLe hcrashConv
      exact fun q hq hK => ih hsucc hsucc2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  · cases hem with
    | @load _ _ _ _ _ _ _ v lb hRead _ _ =>
      have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
        (fun b g owner d heq => by cases heq) rfl
      have hsince' := mem_hsince_tail hsinceAt rfl (fun _ => by omega) hheadLe hcrashConv
      exact fun q hq hK => ih hsucc hsucc2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  · cases hem
  · cases hem with
    | @send _ _ _ _ _ _ _ hA =>
      have hpast' := mem_hpast_tail hbf hdom hxev hpair hcomplete hpastAt
        (fun b g owner d heq => by cases heq) rfl
      have hsince' := mem_hsince_tail hsinceAt rfl (fun _ => by omega) hheadLe hcrashConv
      exact fun q hq hK => ih hsucc hsucc2 hxevTail hpairTail hcomplete' hpast' hsince' q hq hK
  · cases hem

end Gabbro.Core.Goal.M1.Inout
