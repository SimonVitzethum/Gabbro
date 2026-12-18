module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Step.Thread5c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The answer case of `thread_big_class` (see `Thread3`), as a separate
    lemma so `Thread3` stays within the line limit. -/
theorem thread_big_class_answer {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hwf : x.WellFormed)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0)
    {N : Nat} {t : TCtl} {i : Nat} {m : Message} {evs : List (Nat × Ev)}
    (hev : ∀ j e, (j, e) ∈ (i, .recv 0 m) :: evs → x.event j = some e)
    (hevall : ∀ f e, x.event f = some e →
      ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) →
      nextIndex x ((i, .recv 0 m) :: evs) ≤ f → (f, e) ∈ (i, .recv 0 m) :: evs)
    (hincr : ((i, .recv 0 m) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e, f < N → (f, e) ∉ (i, .recv 0 m) :: evs → x.event f = some e →
      BEventFormBig hw.pageWords e)
    (ht : BInv (M.code p_big) PBigPcFacts t)
    (hgenB : GenB x (nextIndex x ((i, .recv 0 m) :: evs)) t.pc t)
    (hE : BasesDistB x (nextIndex x ((i, .recv 0 m) :: evs)) t)
    (hcapB : CapHistB x (nextIndex x ((i, .recv 0 m) :: evs)) t)
    (ih : (∀ j e, (j, e) ∈ evs → x.event j = some e) →
      (∀ f e, x.event f = some e → ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) →
        nextIndex x evs ≤ f → (f, e) ∈ evs) →
      evs.Pairwise (fun p q => p.1 < q.1) →
      (∀ f e, f < N → (f, e) ∉ evs → x.event f = some e → BEventFormBig hw.pageWords e) →
      BInv (M.code p_big) PBigPcFacts t → GenB x (nextIndex x evs) t.pc t →
      BasesDistB x (nextIndex x evs) t → CapHistB x (nextIndex x evs) t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords 0 q.2)
    (q : Nat × Ev) (hq : q ∈ (i, .recv 0 m) :: evs) (hqN : q.1 < N) :
    AllowedBEvBig hw.pageWords 0 q.2 := by
  have hrecvAllow : AllowedBEvBig hw.pageWords 0 (.recv 0 m) :=
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inl ⟨m, rfl⟩ ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
      ) ) ) ) ) ) )
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))))))))))))))))))))))))))))))
  · by_cases hnext : nextIndex x evs < N
    · have hi_next : i < nextIndex x evs := by
        cases evs with
        | nil =>
          exact (hwf.domain i).mp
            (by simp only [hev i _ List.mem_cons_self, Option.isSome_some])
        | cons p rest => exact (List.pairwise_cons.mp hincr).1 p List.mem_cons_self
      have hev_tail : ∀ j e', (j, e') ∈ evs → x.event j = some e' :=
        fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj)
      have hevall_tail : ∀ f e0, x.event f = some e0 →
          ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) →
          nextIndex x evs ≤ f → (f, e0) ∈ evs := by
        intro f e0 hf hc hle
        have hmem := hevall f e0 hf hc (by show i ≤ f; omega)
        exact mem_tail_of_index_gt hmem (by omega)
      have hbform_tail : ∀ f e0, f < N → (f, e0) ∉ evs → x.event f = some e0 →
          BEventFormBig hw.pageWords e0 := by
        intro f e0 hfN hnot hf
        by_cases hhead : (f, e0) = (i, .recv 0 m)
        · have hfi : f = i := congrArg Prod.fst hhead
          have hee : e0 = .recv 0 m := congrArg Prod.snd hhead
          subst hfi
          subst hee
          refine bevent_of_allowed hrecvAllow ?_
          intro m' hm
          cases hm
          exact hrecv0 f 0 m hf
        · exact hbform f e0 hfN (fun hm => by
            rcases List.mem_cons.mp hm with h | h
            · exact hhead h
            · exact hnot h) hf
      have hnot : ∀ h, ¬ EndsCapForm (.recv 0 m) h := by
        intro h hends
        rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩ <;> cases hcon
      obtain ⟨hgen', hE', hcap'⟩ := quiet_case (t' := t)
        F hall0 hgenB hE hcapB (fun K => rfl) rfl (fun r => rfl)
        (hev i _ List.mem_cons_self)
        (fun f e0 hf hc hif =>
          mem_tail_of_index_gt (hevall f e0 hf hc (Nat.le_of_lt hif)) hif)
        (nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2)
        (fun f e0 hfnext hif hf => form_between hbform
          (nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2) (by omega) hif hfnext hf)
        hnot (fun hcon => by cases hcon)
        (fun base c sz gn ow lb kd pu du ly shp hcon => by cases hcon) hi_next
      exact ih hev_tail hevall_tail (List.pairwise_cons.mp hincr).2 hbform_tail
        ht hgen' hE' hcap' q hq hqN
    · exfalso
      have hle : nextIndex x evs ≤ q.1 := nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2 q hq
      omega

/-- The crash case of `thread_big_class` (see `Thread3`), as a separate
    lemma so `Thread3` stays within the line limit. -/
theorem thread_big_class_crash {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hwf : x.WellFormed)
    {N : Nat} {t : TCtl} {i : Nat} {evs : List (Nat × Ev)}
    (hev : ∀ j e, (j, e) ∈ (i, .crash) :: evs → x.event j = some e)
    (hevall : ∀ f e, x.event f = some e →
      ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) →
      nextIndex x ((i, .crash) :: evs) ≤ f → (f, e) ∈ (i, .crash) :: evs)
    (hincr : ((i, .crash) :: evs).Pairwise (fun p q => p.1 < q.1))
    (hbform : ∀ f e, f < N → (f, e) ∉ (i, .crash) :: evs → x.event f = some e →
      BEventFormBig hw.pageWords e)
    (hcapB : CapHistB x (nextIndex x ((i, .crash) :: evs)) t)
    (ih : (∀ j e, (j, e) ∈ evs → x.event j = some e) →
      (∀ f e, x.event f = some e → ((e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash) →
        nextIndex x evs ≤ f → (f, e) ∈ evs) →
      evs.Pairwise (fun p q => p.1 < q.1) →
      (∀ f e, f < N → (f, e) ∉ evs → x.event f = some e → BEventFormBig hw.pageWords e) →
      BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) 0) →
      GenB x (nextIndex x evs) (TCtl.init (M.code p_big) 0).pc (TCtl.init (M.code p_big) 0) →
      BasesDistB x (nextIndex x evs) (TCtl.init (M.code p_big) 0) →
      CapHistB x (nextIndex x evs) (TCtl.init (M.code p_big) 0) →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords 0 q.2)
    (q : Nat × Ev) (hq : q ∈ (i, .crash) :: evs) (hqN : q.1 < N) :
    AllowedBEvBig hw.pageWords 0 q.2 := by
  have hcrashAllow : AllowedBEvBig hw.pageWords 0 .crash :=
    Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
      Or.inr ( Or.inr ( Or.inl rfl ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
      ) ) ) ) ) ) ) ) ) )
  rcases List.mem_cons.mp hq with rfl | hq
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
  · by_cases hnext : nextIndex x evs < N
    · have hi_next : i < nextIndex x evs := by
        cases evs with
        | nil =>
          exact (hwf.domain i).mp
            (by simp only [hev i _ List.mem_cons_self, Option.isSome_some])
        | cons p rest => exact (List.pairwise_cons.mp hincr).1 p List.mem_cons_self
      have hev_tail : ∀ j e', (j, e') ∈ evs → x.event j = some e' :=
        fun j e' hj => hev j e' (List.mem_cons_of_mem _ hj)
      have hevall_tail : ∀ f e0, x.event f = some e0 →
          ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) →
          nextIndex x evs ≤ f → (f, e0) ∈ evs := by
        intro f e0 hf hc hle
        have hmem := hevall f e0 hf hc (by show i ≤ f; omega)
        exact mem_tail_of_index_gt hmem (by omega)
      have hbform_tail : ∀ f e0, f < N → (f, e0) ∉ evs → x.event f = some e0 →
          BEventFormBig hw.pageWords e0 := by
        intro f e0 hfN hnot hf
        by_cases hhead : (f, e0) = (i, .crash)
        · have hfi : f = i := congrArg Prod.fst hhead
          have hee : e0 = .crash := congrArg Prod.snd hhead
          subst hfi
          subst hee
          exact bevent_of_allowed hcrashAllow (fun m hm => by cases hm)
        · exact hbform f e0 hfN (fun hm => by
            rcases List.mem_cons.mp hm with h | h
            · exact hhead h
            · exact hnot h) hf
      have hcap_init : CapHistB x (nextIndex x evs)
          (TCtl.init (M.code p_big) 0) :=
        capHistB_init _ _ (fun f e0 h hf hev0 hends => by
          by_cases hfi : f < i
          · exact hcapB.2 f e0 h hfi hev0 hends
          · by_cases hfeq : f = i
            · subst hfeq
              have hee : e0 = .crash :=
                Option.some.inj (hev0.symm.trans (hev f _ List.mem_cons_self))
              subst hee
              rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
                <;> cases hcon
            · have hnotmem : (f, e0) ∉ (i, .crash) :: evs := by
                intro hm
                rcases List.mem_cons.mp hm with h | h
                · have hfi2 : f = i := congrArg Prod.fst h
                  exact hfeq hfi2
                · have hle : nextIndex x evs ≤ f := nextIndex_le_of_mem
                    (List.pairwise_cons.mp hincr).2 (f, e0) h
                  omega
              have hform := hbform f e0 (by omega) hnotmem hev0
              have hmem := hevall f e0 hev0
                (Or.inl (ends_ctx_zero_of_form hform hends))
                (by show i ≤ f; omega)
              exact (hnotmem hmem).elim)
      exact ih hev_tail hevall_tail (List.pairwise_cons.mp hincr).2 hbform_tail
        (pBigBInv_init F.elaborateEq 0) (genB_init F (nextIndex x evs) 0)
        (basesDistB_init F (nextIndex x evs) 0) hcap_init q hq hqN
    · exfalso
      have hle : nextIndex x evs ≤ q.1 := nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2 q hq
      omega

end Gabbro.Core.Goal.M1.BigB
