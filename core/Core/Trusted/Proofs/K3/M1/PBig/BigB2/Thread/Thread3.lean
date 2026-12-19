module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.Thread5c
public import Core.Trusted.Proofs.K3.M1.PBig.BigB2.Thread.EmitB

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The remaining steps and the classification of `p_big` over machine B: tick,
  touch, transient runs, stop, answers and crashes, by induction on the
  thread derivation. The generation facts `GenB`, the base distinctness
  `BasesDistB` and the cap history `CapHistB` are carried at the index of
  the next event of the remaining thread list (`nextIndex x evs`): an
  emitting step re-establishes them at the following event index, a silent
  step at the same index, and the steps that produce no event of their own
  transfer them over the quiet interval to the next event, on which no
  ending event stands (`quiet_clauses`). Events outside the thread's list
  below the bound `N` have classified form by the node's form premise.
-/

/-- Thread classification for `p_big` over machine B: every event below `N`
    of a thread starting from an invariant control is allowed, in an execution
    whose cells and answers have label `0`, whose memory shape is `0`, with
    disjointness, freshness of generations and well-formedness from the
    runtime, and with classified form for the events below `N` outside the
    thread's list. The generation facts, base distinctness and cap history
    are carried at the next event index of the remaining list. -/
theorem thread_big_class {M : CodeModel} (F : PBigFacts M)
    {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false) (hpw0 : hw.pageWords ≠ 0)
    (hcell0 : ∀ i h lb, x.CellLabel i h lb → lb = 0 ∨ lb = 1 <<< 64)
    (hrecv0 : ∀ j c0 m, x.event j = some (.recv c0 m) → m.label = 0 ∧ m.payload < 2 ^ 64)
    (hdisj : Disjoint x) (hwf : x.WellFormed)
    (hfresh : ∀ a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂, a ≠ b →
      x.event a = some (.alloc c₁ base s₁ g o₁ l₁ k₁ p₁ d₁ y₁ q₁) →
      x.event b = some (.alloc c₂ base s₂ g o₂ l₂ k₂ p₂ d₂ y₂ q₂) →
      False)
    {N : Nat} (hshape0 : ∀ k, k < N → x.shapeAt k = 0)
    (hall0 : ∀ a base size gen owner l kind purpose,
      x.Created a base size gen owner l kind purpose → l = 0) {c : Ctx} (hc0 : c = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code p_big) hw c t evs →
      (∀ i e, (i, e) ∈ evs → x.event i = some e) →
      (∀ f e, x.event f = some e →
        ((e.ctx = c ∧ e.ofHw = false) ∨ e = .crash) → nextIndex x evs ≤ f →
        (f, e) ∈ evs) →
      evs.Pairwise (fun p q => p.1 < q.1) →
      (∀ f e, f < N → (f, e) ∉ evs → x.event f = some e →
        BEventFormBig hw.pageWords e) →
      BInv (M.code p_big) PBigPcFacts t → GenB x (nextIndex x evs) t.pc t →
      BasesDistB x (nextIndex x evs) t → CapHistB x (nextIndex x evs) t →
      ∀ q ∈ evs, q.1 < N → AllowedBEvBig hw.pageWords c q.2 := by
  subst hc0
  intro t evs hth
  induction hth with
  | done t =>
    intro _ _ _ _ _ _ _ _ q hq _
    cases hq
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
    have hnN : nextIndex x evs < N := by
      cases hev2 : evs with
      | nil =>
        rw [hev2] at hq
        cases hq
      | cons p rest =>
        rw [hev2] at hincr hq
        show p.1 < N
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hqN
        · have hlt := (List.pairwise_cons.mp hincr).1 q hq'
          omega
    have hgen' : GenB x (nextIndex x evs) t'.pc t' := genB_silent F hgenB hins hs
    have hE' : BasesDistB x (nextIndex x evs) t' := basesDistB_silent F hE hins hs
    have hcap' : CapHistB x (nextIndex x evs) t' := capHistB_silent F hcapB hins hs
    have hobl := (obl_all (dur := fun _ => 0) F hcell0 hrecv0 hpw0 hshape0 t ins
      (nextIndex x evs) (nextIndex x evs) 0 ht hgenB hins hnN).1
    exact ih hev hevall hincr hbform (bInv_silent_step hs hobl (t.view ins)
      (t.touchOf t' ins) (hw.timingCell dm) w rfl) hgen' hE' hcap' q hq hqN
  | @emit t t' ins i e evs dm w hown hins hem hdm _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
    have hiN : i < N := by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hqN
      · have hlt := (List.pairwise_cons.mp hincr).1 q hq'
        omega
    have hobl := (obl_all (dur := fun ins' => hw.dur ins' w (t.view ins')) F hcell0 hrecv0 hpw0
      hshape0 t ins (nextIndex x evs) i 0 ht hgenB hins hiN).2
    have hstep := bInv_emit_step hem hobl
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hstep.1
    · by_cases hnext : nextIndex x evs < N
      · have hi_next : i < nextIndex x evs := by
          cases evs with
          | nil =>
            exact (hwf.domain i).mp
              (by simp only [hev i e List.mem_cons_self, Option.isSome_some])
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
          by_cases hhead : (f, e0) = (i, e)
          · have hfi : f = i := congrArg Prod.fst hhead
            have hee : e0 = e := congrArg Prod.snd hhead
            subst hfi
            subst hee
            exact bevent_of_allowed hstep.1
              (fun m hm => hrecv0 f 0 m (by rw [← hm]; exact hf))
          · exact hbform f e0 hfN (fun hm => by
              rcases List.mem_cons.mp hm with h | h
              · exact hhead h
              · exact hnot h) hf
        have hev2 : ∀ f e0, x.event f = some e0 →
            ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) → i < f → (f, e0) ∈ evs :=
          fun f e0 hf hc hif =>
            mem_tail_of_index_gt (hevall f e0 hf hc (Nat.le_of_lt hif)) hif
        have hbform_emit : ∀ f e0, f < nextIndex x evs → x.event f = some e0 →
            BEventFormBig hw.pageWords e0 := by
          intro f e0 hfnext hf
          by_cases hfi : f = i
          · subst hfi
            have hee : e0 = e :=
              Option.some.inj (hf.symm.trans (hev f e List.mem_cons_self))
            subst hee
            exact bevent_of_allowed hstep.1
              (fun m hm => hrecv0 f 0 m (by rw [← hm]; exact hf))
          · exact hbform f e0 (by omega) (fun hm => by
              rcases List.mem_cons.mp hm with h | h
              · exact hfi (congrArg Prod.fst h)
              · have hle : nextIndex x evs ≤ f := nextIndex_le_of_mem
                  (List.pairwise_cons.mp hincr).2 (f, e0) h
                omega) hf
        have hgen' : GenB x (nextIndex x evs) t'.pc t' :=
          genB_emit F hdisj hwf hfresh rfl hcapB.2 hgenB hE hins hem
            (hev i e List.mem_cons_self) hev2 hincr hbform_emit hall0
        have hE' : BasesDistB x (nextIndex x evs) t' :=
          basesDistB_emit F hdisj hwf hfresh rfl hcapB.2 hcapB hgenB hE hins hem
            (hev i e List.mem_cons_self) hev2 hincr hbform_emit
        have hcap' : CapHistB x (nextIndex x evs) t' :=
          capHistB_emit F hdisj hwf hfresh rfl hcapB hgenB hins hem
            (hev i e List.mem_cons_self) hev2 hincr hbform_emit
        exact ih hev_tail hevall_tail (List.pairwise_cons.mp hincr).2 hbform_tail
          (hstep.2 (t.view ins) (t.touchOf t' ins) (hw.timingCell dm) w rfl)
          hgen' hE' hcap' q hq hqN
      · exfalso
        have hle : nextIndex x evs ≤ q.1 := nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2 q hq
        omega
  | @tick t pd i evs hown htk hu _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
    have htick : BInv (M.code p_big) PBigPcFacts
        { t with owed := some { pd with ticked := true } } :=
      bInv_tick ht hown (pcFacts_tick (bInv_facts ht) hown)
    rcases List.mem_cons.mp hq with rfl | hq
    · exact allowed_tick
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
          by_cases hhead : (f, e0) = (i, .tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival)
          · have hfi : f = i := congrArg Prod.fst hhead
            have hee : e0 = .tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival := congrArg Prod.snd hhead
            subst hfi
            subst hee
            exact bevent_of_allowed allowed_tick (fun m hm => by cases hm)
          · exact hbform f e0 hfN (fun hm => by
              rcases List.mem_cons.mp hm with h | h
              · exact hhead h
              · exact hnot h) hf
        have hnot : ∀ h, ¬ EndsCapForm
            (.tick 0 (hw.dur pd.ins pd.w pd.view) pd.ins.readsArrival) h := by
          intro h hends
          rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩ <;> cases hcon
        obtain ⟨hgen', hE', hcap'⟩ := quiet_case (t' := { t with owed := some { pd with ticked := true } })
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
          htick hgen' hE' hcap' q hq hqN
      · exfalso
        have hle : nextIndex x evs ≤ q.1 := nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2 q hq
        omega
  | @touch t pd i evs hown htk _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
    have htouch : BInv (M.code p_big) PBigPcFacts { t with owed := none } :=
      bInv_touch ht hown (pcFacts_touch (bInv_facts ht))
    rcases List.mem_cons.mp hq with rfl | hq
    · exact allowed_touch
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
          by_cases hhead : (f, e0) = (i, .touch 0 pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch))
          · have hfi : f = i := congrArg Prod.fst hhead
            have hee : e0 = .touch 0 pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch) := congrArg Prod.snd hhead
            subst hfi
            subst hee
            exact bevent_of_allowed allowed_touch (fun m hm => by cases hm)
          · exact hbform f e0 hfN (fun hm => by
              rcases List.mem_cons.mp hm with h | h
              · exact hhead h
              · exact hnot h) hf
        have hnot : ∀ h, ¬ EndsCapForm
            (.touch 0 pd.cell (hw.touch (x.uarchAt i pd.cell) pd.ins pd.touch)) h := by
          intro h hends
          rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩ <;> cases hcon
        obtain ⟨hgen', hE', hcap'⟩ := quiet_case (t' := { t with owed := none })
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
          htouch hgen' hE' hcap' q hq hqN
      · exfalso
        have hle : nextIndex x evs ≤ q.1 := nextIndex_le_of_mem (List.pairwise_cons.mp hincr).2 q hq
        omega
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
    have hpcr : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147 := by
      have hrr := pBigBInv_pc_range F.elaborateEq ht
      omega
    have hspecAllow : AllowedBEvBig hw.pageWords 0
        (.spec 0 pc n (hw.timingCell dm) w sc ds) :=
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr (
        Or.inl ⟨pc, n, hw.timingCell dm, w, sc, ds, rfl, hpcr⟩ ) ) ) ) ) ) ) )
        ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hspecAllow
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
          by_cases hhead : (f, e0) = (i, .spec 0 pc n (hw.timingCell dm) w sc ds)
          · have hfi : f = i := congrArg Prod.fst hhead
            have hee : e0 = .spec 0 pc n (hw.timingCell dm) w sc ds := congrArg Prod.snd hhead
            subst hfi
            subst hee
            exact bevent_of_allowed hspecAllow (fun m hm => by cases hm)
          · exact hbform f e0 hfN (fun hm => by
              rcases List.mem_cons.mp hm with h | h
              · exact hhead h
              · exact hnot h) hf
        have hnot : ∀ h, ¬ EndsCapForm (.spec 0 pc n (hw.timingCell dm) w sc ds) h := by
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
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _ _ _ _ _ q hq hqN
    exact thread_big_stop htail q hq hqN
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
    have hrest : rest.Pairwise (fun p q => p.1 < q.1) :=
      (List.pairwise_cons.mp
        ((List.pairwise_append.mp (List.pairwise_cons.mp hincr).2).2.1)).2
    rcases List.mem_cons.mp hq with rfl | hq
    · exact allowed_endCtx
    · rcases List.mem_append.mp hq with hq | hq
      · exact thread_big_stop (i := i) htail q (List.mem_cons_of_mem (i, .endCtx 0 shp) hq) hqN
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))))))))))))
        · by_cases hnext : nextIndex x rest < N
          · have hk_next : k < nextIndex x rest := by
              cases rest with
              | nil =>
                exact (hwf.domain k).mp (by simp only [hev k _
                  (List.mem_cons_of_mem _ (List.mem_append_right _
                    List.mem_cons_self)), Option.isSome_some])
              | cons p rest' =>
                exact (List.pairwise_cons.mp
                  (List.pairwise_append.mp (List.pairwise_cons.mp hincr).2).2.1).1 p
                  List.mem_cons_self
            have hev_rest : ∀ j e', (j, e') ∈ rest → x.event j = some e' :=
              fun j e' hj => hev j e' (List.mem_cons_of_mem _
                (List.mem_append_right _ (List.mem_cons_of_mem _ hj)))
            have hik : i < k :=
              (List.pairwise_cons.mp hincr).1 (k, .crash)
                (List.mem_append_right _ List.mem_cons_self)
            have hevall_rest : ∀ f e0, x.event f = some e0 →
                ((e0.ctx = 0 ∧ e0.ofHw = false) ∨ e0 = .crash) →
                nextIndex x rest ≤ f → (f, e0) ∈ rest := by
              intro f e0 hf hc hle
              have hmem := hevall f e0 hf hc (by show i ≤ f; omega)
              rcases List.mem_cons.mp hmem with h | h
              · exfalso
                have hfi : f = i := congrArg Prod.fst h
                omega
              · rcases List.mem_append.mp h with h | h
                · exfalso
                  have hcross := (List.pairwise_append.mp
                    (List.pairwise_cons.mp hincr).2).2.2 (f, e0) h (k, .crash)
                    List.mem_cons_self
                  simp only at hcross
                  omega
                · exact mem_tail_of_index_gt h (by omega)
            have hcrashAllow2 : AllowedBEvBig hw.pageWords 0 .crash :=
      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
        Or.inr ( Or.inr ( Or.inl rfl ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
        ) ) ) ) ) ) ) ) ) )
            have hbform_rest : ∀ f e0 shp, f < N → (f, e0) ∉ rest →
                x.event f = some e0 → BEventFormBig hw.pageWords e0 := by
              intro f e0 hfN hnot hf
              by_cases hhead1 : (f, e0) = (i, .endCtx 0 shp)
              · have hfi : f = i := congrArg Prod.fst hhead1
                have hee : e0 = .endCtx 0 shp := congrArg Prod.snd hhead1
                subst hfi
                subst hee
                exact bevent_of_allowed allowed_endCtx (fun m hm => by cases hm)
              · by_cases hhead2 : (f, e0) ∈ evs
                · rcases htail.1 (f, e0) hhead2 with ⟨m, hm⟩ | hm | hm
                  · subst hm
                    have hrecvAllow2 : AllowedBEvBig hw.pageWords 0 (.recv 0 m) :=
                      Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
                        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
                        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
                        Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr ( Or.inr (
                        Or.inr ( Or.inl ⟨m, rfl⟩ ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) ) )
                        ) ) ) ) ) ) )
                    refine bevent_of_allowed hrecvAllow2 ?_
                    intro m' hm'
                    cases hm'
                    exact hrecv0 f 0 m hf
                  · rw [show e0 = (f, e0).2 from rfl, hm]
                    exact bevent_of_allowed allowed_tick (fun m hm2 => by cases hm2)
                  · rw [show e0 = (f, e0).2 from rfl, hm]
                    exact bevent_of_allowed allowed_touch (fun m hm2 => by cases hm2)
                · by_cases hhead3 : (f, e0) = (k, .crash)
                  · have hfk : f = k := congrArg Prod.fst hhead3
                    have hee : e0 = .crash := congrArg Prod.snd hhead3
                    subst hfk
                    subst hee
                    exact bevent_of_allowed hcrashAllow2 (fun m hm => by cases hm)
                  · exact hbform f e0 hfN (fun hm => by
                      rcases List.mem_cons.mp hm with h | h
                      · exact hhead1 h
                      · rcases List.mem_append.mp h with h | h
                        · exact hhead2 h
                        · rcases List.mem_cons.mp h with h | h
                          · exact hhead3 h
                          · exact hnot h) hf
            have hcap_init : CapHistB x (nextIndex x rest)
                (TCtl.init (M.code p_big) 0) :=
              capHistB_init _ _ (fun f e0 h hf hev0 hends => by
                by_cases hfi : f < i
                · exact hcapB.2 f e0 h hfi hev0 hends
                · by_cases hfeq : f = i
                  · subst hfeq
                    have hee : e0 = .endCtx 0 shp :=
                      Option.some.inj (hev0.symm.trans (hev f _ List.mem_cons_self))
                    subst hee
                    rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
                      <;> cases hcon
                  · by_cases hfk : f = k
                    · subst hfk
                      have hee : e0 = .crash :=
                        Option.some.inj (hev0.symm.trans (hev f _
                          (List.mem_cons_of_mem _ (List.mem_append_right _
                            List.mem_cons_self))))
                      subst hee
                      rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
                        <;> cases hcon
                    · by_cases hfm : (f, e0) ∈ evs
                      · rcases htail.1 (f, e0) hfm with ⟨m, hm⟩ | hm | hm <;>
                          rcases hends with ⟨cf, d, shp, hcon⟩ | ⟨cf, hcon⟩ | ⟨cf, hcon⟩
                            <;> rw [show e0 = (f, e0).2 from rfl] at hcon <;> rw [hm] at hcon <;> cases hcon
                      · have hnotmem : (f, e0) ∉
                            (i, .endCtx 0 shp) :: (evs ++ (k, .crash) :: rest) := by
                          intro hm
                          rcases List.mem_cons.mp hm with h | h
                          · have hfi2 : f = i := congrArg Prod.fst h
                            exact hfeq hfi2
                          · rcases List.mem_append.mp h with h | h
                            · exact hfm h
                            · rcases List.mem_cons.mp h with h | h
                              · have hfk2 : f = k := congrArg Prod.fst h
                                exact hfk hfk2
                              · have hle : nextIndex x rest ≤ f :=
                                  nextIndex_le_of_mem hrest (f, e0) h
                                omega
                        have hform := hbform f e0 (by omega) hnotmem hev0
                        have hmem := hevall f e0 hev0
                          (Or.inl (ends_ctx_zero_of_form hform hends))
                          (by show i ≤ f; omega)
                        exact (hnotmem hmem).elim)
            exact ih hev_rest hevall_rest hrest hbform_rest
              (pBigBInv_init F.elaborateEq 0) (genB_init F (nextIndex x rest) 0)
              (basesDistB_init F (nextIndex x rest) 0) hcap_init q hq hqN
          · exfalso
            have hle : nextIndex x rest ≤ q.1 := nextIndex_le_of_mem hrest q hq
            omega
  | @answer t i m evs _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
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
  | @crash t i evs _ ih =>
    intro hev hevall hincr hbform ht hgenB hE hcapB q hq hqN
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
  | @glitch t i r v h evs hg hown _ ih =>
    rw [hc] at hg
    cases hg

end Gabbro.Core.Goal.M1.BigB
