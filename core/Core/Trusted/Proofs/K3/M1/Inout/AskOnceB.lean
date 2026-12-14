module

public import Core.Trusted.Proofs.K3.M1.Inout.RunsBClass
public import Core.Trusted.Proofs.K3.BP.DetB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Ask-once over machine B for the ask-once family (assignment K3-W2): between two
  asks of a context in one thread there is a crash, since the address the ask stands
  at is reached only at the start and after a crash (`thread_ask_after_crash`, by
  induction on the thread derivation over the address invariant alone); hence at
  every ask the asks before it in its start are none (`askOnceB_inout`).
-/

/-- The owed/address invariant of a thread control, alone. -/
def PcInv (base : Nat) (t : TCtl) : Prop :=
  (t.owed = none ∧ (t.pc = base ∨ t.pc = base + 1 ∨ t.pc = base + 2 ∨
      t.pc = base + 3 ∨ t.pc = base + 4)) ∨
   (∃ p, t.owed = some p ∧ ((p.ins = .ask 0 ∧ t.pc = base + 1) ∨
     (p.ins = .take 1 0 ∧ t.pc = base + 2) ∨
     (p.ins = .msgPayload 2 1 ∧ t.pc = base + 3) ∨
     (p.ins = .send 0 2 0 0 false none ∧ t.pc = base + 4) ∨
     (p.ins = .jump (base + 1) ∧ t.pc = base + 1)))

/-- The address invariant of the initial control of the ask-once family. -/
theorem pcInv_init {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) (c : Ctx) : PcInv base (TCtl.init (M.code txt) c) :=
  Or.inl ⟨rfl, Or.inl (F.entryEq c)⟩

/-- After a silent instruction the address invariant holds at the successor, owing
    that instruction. -/
theorem pcInv_silent {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx} {n : Nat} {dm w : Nat}
    {t t' : TCtl} {ins : Instr}
    (ht : PcInv base t) (hown : t.owed = none)
    (hins : (M.code txt).instr (t.atJoin (M.code txt).joinAt).pc = some ins)
    (hs : Silent x hw.hash c n (t.atJoin (M.code txt).joinAt) ins t') :
    PcInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
      hw.timingCell dm, w, false⟩ } := by
  rcases ht with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
  · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hs
    · cases hs with
      | @take _ _ j msg hev hqid hhb hnc hmax =>
        refine Or.inr ⟨_, rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 2
        rw [hpc]
      | @takeNone _ _ hnone =>
        refine Or.inr ⟨_, rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 2
        rw [hpc]
    · cases hs with
      | @msgPayload _ _ =>
          refine Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
          show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 3
          rw [hpc]
    · cases hs
    · cases hs with
      | @jump _ =>
          exact Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩
  · rw [h0] at hown
    cases hown

/-- After an emitting instruction the address invariant holds at the successor, owing
    that instruction. -/
theorem pcInv_emit {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} {c : Ctx} {i : Nat} {dm w : Nat}
    {t t' : TCtl} {ins : Instr} {e : Ev}
    (ht : PcInv base t) (hown : t.owed = none)
    (hins : (M.code txt).instr (t.atJoin (M.code txt).joinAt).pc = some ins)
    (hem : Emits x hw (fun ins' => hw.dur ins' w (t.view ins')) c i
      (t.atJoin (M.code txt).joinAt) ins e t') :
    PcInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
      hw.timingCell dm, w, false⟩ } := by
  rcases ht with ⟨-, hpcDisj⟩ | ⟨p0, h0, hcorr⟩
  · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hins
    · cases hem with
      | @ask _ =>
        refine Or.inr ⟨_, rfl, Or.inl ⟨rfl, ?_⟩⟩
        show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 1
        rw [hpc]
    · cases hem
    · cases hem
    · cases hem with
      | @send _ _ _ _ _ _ _ _ =>
        refine Or.inr ⟨_, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩)))⟩
        show (t.atJoin (M.code txt).joinAt).pc + 1 = base + 4
        rw [hpc]
    · cases hem
  · rw [h0] at hown
    cases hown

/-- In a thread derivation that does not stand at the ask address owing nothing, every
    ask is preceded in the event list by a crash. -/
theorem thread_ask_after_crash {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      PcInv base t → ¬ (t.owed = none ∧ t.pc = base) →
      ∀ i, (i, .ask c 0) ∈ evs →
      ∃ k pre post, evs = pre ++ (k, .crash) :: post ∧ (i, .ask c 0) ∈ post := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ i hi
    cases hi
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht hnotbase i hi
    have ht' : PcInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      pcInv_silent F ht hown hins hs
    have hnb' : ¬ (({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }).owed = none ∧
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).pc = base) := by
      intro hbad
      cases hbad.1
    exact ih ht' hnb' i hi
  | @emit t t' ins i0 e evs dm w hown hins hem hdm _ ih =>
    intro ht hnotbase i hi
    have ht' : PcInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      pcInv_emit F ht hown hins hem
    have hnb' : ¬ (({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }).owed = none ∧
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).pc = base) := by
      intro hbad
      cases hbad.1
    simp only [List.mem_cons, Prod.mk.injEq] at hi
    rcases hi with ⟨rfl, rfl⟩ | hi
    · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
        F.instrCases _ _ hins
      · exact absurd ⟨hown, hpc⟩ hnotbase
      · cases hem
      · cases hem
      · cases hem
      · cases hem
    · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht' hnb' i hi
      exact ⟨k, (i0, e) :: pre, post, by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hnotbase j hj
    rcases ht with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have ht' : PcInv base { t with owed := some { p0 with ticked := true } } :=
        Or.inr ⟨_, rfl, hcorr⟩
      have hnb' : ¬ (({ t with owed := some { p0 with ticked := true } }).owed = none ∧
          ({ t with owed := some { p0 with ticked := true } }).pc = base) := by
        intro hbad
        cases hbad.1
      simp only [List.mem_cons, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, hev2⟩ | hj
      · cases hev2
      · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht' hnb' j hj
        exact ⟨k, (i, .tick c (hw.dur p0.ins p0.w p0.view) p0.ins.readsArrival) :: pre,
          post, by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @touch t p i evs hown htk _ ih =>
    intro ht hnotbase j hj
    rcases ht with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have ht' : PcInv base { t with owed := none } := by
        refine Or.inl ⟨rfl, ?_⟩
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inl hpc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hpc)))
        · exact Or.inr (Or.inl hpc)
      have hnb' : ¬ (({ t with owed := none }).owed = none ∧
          ({ t with owed := none }).pc = base) := by
        intro hbad
        have hpcbase : t.pc = base := hbad.2
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;>
          omega
      simp only [List.mem_cons, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, hev2⟩ | hj
      · cases hev2
      · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht' hnb' j hj
        exact ⟨k, (i, .touch c p0.cell (hw.touch (x.uarchAt i p0.cell) p0.ins
          p0.touch)) :: pre, post, by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht hnotbase j hj
    simp only [List.mem_cons, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, hev2⟩ | hj
    · cases hev2
    · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht hnotbase j hj
      exact ⟨k, (i, .spec c pc n (hw.timingCell dm) w sc ds) :: pre, post,
        by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht hnotbase j hj
    simp only [List.mem_cons, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, hev2⟩ | hj
    · cases hev2
    · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht hnotbase j hj
      exact ⟨k, (i, .recv c m) :: pre, post, by rw [hdecomp]; simp only [List.cons_append],
        hpost⟩
  | @crash t i evs _ ih =>
    intro _ _ j hj
    simp only [List.mem_cons, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, hev2⟩ | hj
    · cases hev2
    · exact ⟨i, [], evs, by simp only [List.nil_append, List.cons_append], hj⟩
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _
    rw [hc] at hg
    cases hg

/-- Happens-before across a list decomposition, for a pairwise happens-before list. -/
theorem pairwise_hb_append {x : Execution} {evs : List (Nat × Ev)}
    (hpair : evs.Pairwise (fun p q => Hb x p.1 q.1))
    {l1 l2 : List (Nat × Ev)} {a b : Nat × Ev}
    (hdecomp : evs = l1 ++ a :: l2) (hb : b ∈ l2) : Hb x a.1 b.1 := by
  induction l1 generalizing evs with
  | nil =>
    rw [hdecomp] at hpair
    exact (List.pairwise_cons.mp hpair).1 b hb
  | cons y l1 ih =>
    rw [hdecomp] at hpair
    exact ih (List.pairwise_cons.mp hpair).2 rfl

/-- Two asks of a context in one thread are separated by a crash. -/
theorem thread_ask_sep {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      PcInv base t →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      ∀ i i', (i, .ask c 0) ∈ evs → (i', .ask c 0) ∈ evs → i ≠ i' →
      x.CrashBetween i i' ∨ x.CrashBetween i' i := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ _ i i' hi _ _
    cases hi
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht hev hpair i i' hi hi' hne
    exact ih (pcInv_silent F ht hown hins hs) hev
      hpair i i' hi hi' hne
  | @emit t t' ins i0 e evs dm w hown hins hem hdm htail ih =>
    intro ht hev hpair i i' hi hi' hne
    have ht' : PcInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      pcInv_emit F ht hown hins hem
    have hnb' : ¬ (({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }).owed = none ∧
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).pc = base) := by
      intro hbad
      cases hbad.1
    have hpair' : evs.Pairwise (fun p q => Hb x p.1 q.1) :=
      List.Pairwise.of_cons hpair
    have hev' : ∀ p ∈ evs, x.event p.1 = some p.2 :=
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [List.mem_cons, Prod.mk.injEq] at hi hi'
    obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
      F.instrCases _ _ hins
    · rcases hi with ⟨rfl, rfl⟩ | hi <;> rcases hi' with ⟨rfl, _⟩ | hi'
      · exact absurd rfl hne
      · obtain ⟨k, pre, post, hdecomp, hpost⟩ :=
          thread_ask_after_crash F hc htail ht' hnb' i' hi'
        refine Or.inl ⟨k, ?_, ?_, ?_⟩
        · exact hev (k, .crash) (by
            simp only [List.mem_cons]
            exact Or.inr (by
              rw [hdecomp]
              exact List.mem_append_right _ List.mem_cons_self))
        · exact pairwise_hb_append (a := (i, .ask c 0)) (b := (k, .crash))
            (l1 := ([] : List (Nat × Ev))) (l2 := pre ++ (k, .crash) :: post) hpair
            (by simp only [hdecomp, List.nil_append])
            (List.mem_append_right _ List.mem_cons_self)
        · exact pairwise_hb_append (a := (k, .crash)) (b := (i', .ask c 0))
            (l1 := (i, .ask c 0) :: pre) (l2 := post) hpair
            (by rw [hdecomp]; simp only [List.cons_append]) hpost
      · obtain ⟨k, pre, post, hdecomp, hpost⟩ :=
          thread_ask_after_crash F hc htail ht' hnb' i hi
        refine Or.inr ⟨k, ?_, ?_, ?_⟩
        · exact hev (k, .crash) (by
            simp only [List.mem_cons]
            exact Or.inr (by
              rw [hdecomp]
              exact List.mem_append_right _ List.mem_cons_self))
        · exact pairwise_hb_append (a := (i', .ask c 0)) (b := (k, .crash))
            (l1 := ([] : List (Nat × Ev))) (l2 := pre ++ (k, .crash) :: post) hpair
            (by simp only [hdecomp, List.nil_append])
            (List.mem_append_right _ List.mem_cons_self)
        · exact pairwise_hb_append (a := (k, .crash)) (b := (i, .ask c 0))
            (l1 := (i', .ask c 0) :: pre) (l2 := post) hpair
            (by rw [hdecomp]; simp only [List.cons_append]) hpost
      · exact ih ht' hev' hpair' i i' hi hi' hne
    · cases hem
    · cases hem
    · cases hem
    · cases hem
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hnotbase j hj
    rcases ht with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have ht' : PcInv base { t with owed := some { p0 with ticked := true } } :=
        Or.inr ⟨_, rfl, hcorr⟩
      have hnb' : ¬ (({ t with owed := some { p0 with ticked := true } }).owed = none ∧
          ({ t with owed := some { p0 with ticked := true } }).pc = base) := by
        intro hbad
        cases hbad.1
      simp only [List.mem_cons, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, hev2⟩ | hj
      · cases hev2
      · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht' hnb' j hj
        exact ⟨k, (i, .tick c (hw.dur p0.ins p0.w p0.view) p0.ins.readsArrival) :: pre,
          post, by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @touch t p i evs hown htk _ ih =>
    intro ht hnotbase j hj
    rcases ht with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have ht' : PcInv base { t with owed := none } := by
        refine Or.inl ⟨rfl, ?_⟩
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inl hpc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hpc)))
        · exact Or.inr (Or.inl hpc)
      have hnb' : ¬ (({ t with owed := none }).owed = none ∧
          ({ t with owed := none }).pc = base) := by
        intro hbad
        have hpcbase : t.pc = base := hbad.2
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ <;>
          omega
      simp only [List.mem_cons, Prod.mk.injEq] at hj
      rcases hj with ⟨rfl, hev2⟩ | hj
      · cases hev2
      · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht' hnb' j hj
        exact ⟨k, (i, .touch c p0.cell (hw.touch (x.uarchAt i p0.cell) p0.ins
          p0.touch)) :: pre, post, by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht hnotbase j hj
    simp only [List.mem_cons, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, hev2⟩ | hj
    · cases hev2
    · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht hnotbase j hj
      exact ⟨k, (i, .spec c pc n (hw.timingCell dm) w sc ds) :: pre, post,
        by rw [hdecomp]; simp only [List.cons_append], hpost⟩
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht hnotbase j hj
    simp only [List.mem_cons, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, hev2⟩ | hj
    · cases hev2
    · obtain ⟨k, pre, post, hdecomp, hpost⟩ := ih ht hnotbase j hj
      exact ⟨k, (i, .recv c m) :: pre, post, by rw [hdecomp]; simp only [List.cons_append],
        hpost⟩
  | @crash t i evs _ ih =>
    intro _ _ j hj
    simp only [List.mem_cons, Prod.mk.injEq] at hj
    rcases hj with ⟨rfl, hev2⟩ | hj
    · cases hev2
    · exact ⟨i, [], evs, by simp only [List.nil_append, List.cons_append], hj⟩
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _
    rw [hc] at hg
    cases hg

/-- Happens-before across a list decomposition, for a pairwise happens-before list. -/
theorem pairwise_hb_append {x : Execution} {evs : List (Nat × Ev)}
    (hpair : evs.Pairwise (fun p q => Hb x p.1 q.1))
    {l1 l2 : List (Nat × Ev)} {a b : Nat × Ev}
    (hdecomp : evs = l1 ++ a :: l2) (hb : b ∈ l2) : Hb x a.1 b.1 := by
  induction l1 generalizing evs with
  | nil =>
    rw [hdecomp] at hpair
    exact (List.pairwise_cons.mp hpair).1 b hb
  | cons y l1 ih =>
    rw [hdecomp] at hpair
    exact ih (List.pairwise_cons.mp hpair).2 rfl

/-- Two asks of a context in one thread are separated by a crash. -/
theorem thread_ask_sep {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {x : Execution} {hw : Hw} (hc : hw.cpuFaults = false)
    {c : Ctx} :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread x (M.code txt) hw c t evs →
      PcInv base t →
      (∀ p ∈ evs, x.event p.1 = some p.2) →
      evs.Pairwise (fun p q => Hb x p.1 q.1) →
      ∀ i i', (i, .ask c 0) ∈ evs → (i', .ask c 0) ∈ evs → i ≠ i' →
      x.CrashBetween i i' ∨ x.CrashBetween i' i := by
  intro t evs hth
  induction hth with
  | @done t =>
    intro _ _ _ i i' hi _ _
    cases hi
  | @silent t t' ins evs dm w hown hins hs hdm _ ih =>
    intro ht hev hpair i i' hi hi' hne
    exact ih (pcInv_silent F ht hown hins hs) hev
      hpair i i' hi hi' hne
  | @emit t t' ins i0 e evs dm w hown hins hem hdm htail ih =>
    intro ht hev hpair i i' hi hi' hne
    have ht' : PcInv base { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ } :=
      pcInv_emit F ht hown hins hem
    have hnb' : ¬ (({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
        hw.timingCell dm, w, false⟩ }).owed = none ∧
        ({ t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins,
          hw.timingCell dm, w, false⟩ }).pc = base) := by
      intro hbad
      cases hbad.1
    have hpair' : evs.Pairwise (fun p q => Hb x p.1 q.1) :=
      List.Pairwise.of_cons hpair
    have hev' : ∀ p ∈ evs, x.event p.1 = some p.2 :=
      fun p hp => hev p (List.mem_cons_of_mem _ hp)
    simp only [List.mem_cons, Prod.mk.injEq] at hi hi'
    rcases hi with ⟨rfl, rfl⟩ | hi
    · rcases hi' with ⟨rfl, _⟩ | hi'
      · exact absurd rfl hne
      · obtain (⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩ | ⟨hpc, rfl⟩) :=
          F.instrCases _ _ hins
        · obtain ⟨k, pre, post, hdecomp, hpost⟩ :=
            thread_ask_after_crash F hc htail ht' hnb' i' hi'
          refine Or.inl ⟨k, ?_, ?_, ?_⟩
          · exact (hev (k, .crash) (by
              simp only [List.mem_cons]
              exact Or.inr (by
                rw [hdecomp]
                exact List.mem_append_right _ List.mem_cons_self))).1
          · exact pairwise_hb_append hpair rfl
              (show (k, .crash) ∈ pre ++ (k, .crash) :: post from
                List.mem_append_right _ List.mem_cons_self)
          · exact pairwise_hb_append hpair (by rw [hdecomp]) hpost
        · cases hem
        · cases hem
        · cases hem
        · cases hem
    · exact ih ht' hev' hpair' i i' hi hi' hne
  | @tick t p i evs hown htk hu _ ih =>
    intro ht hev hpair j j' hj hj' hne
    rcases ht with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have ht' : PcInv base { t with owed := some { p0 with ticked := true } } :=
        Or.inr ⟨_, rfl, hcorr⟩
      simp only [List.mem_cons, Prod.mk.injEq] at hj hj'
      rcases hj with ⟨rfl, hev2⟩ | hj <;> rcases hj' with ⟨rfl, hev2'⟩ | hj'
      · cases hev2
      · cases hev2
      · cases hev2'
      · exact ih ht' (fun q hq => hev q (List.mem_cons_of_mem _ hq))
          (List.Pairwise.of_cons hpair) j j' hj hj' hne
  | @touch t p i evs hown htk _ ih =>
    intro ht hev hpair j j' hj hj' hne
    rcases ht with ⟨h0, -⟩ | ⟨p0, h0, hcorr⟩
    · rw [h0] at hown
      cases hown
    · have hpp : p0 = p := Option.some.inj (h0.symm.trans hown)
      subst hpp
      have ht' : PcInv base { t with owed := none } := by
        refine Or.inl ⟨rfl, ?_⟩
        rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
        · exact Or.inr (Or.inl hpc)
        · exact Or.inr (Or.inr (Or.inl hpc))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hpc)))
        · exact Or.inr (Or.inl hpc)
      simp only [List.mem_cons, Prod.mk.injEq] at hj hj'
      rcases hj with ⟨rfl, hev2⟩ | hj <;> rcases hj' with ⟨rfl, hev2'⟩ | hj'
      · cases hev2
      · cases hev2
      · cases hev2'
      · exact ih ht' (fun q hq => hev q (List.mem_cons_of_mem _ hq))
          (List.Pairwise.of_cons hpair) j j' hj hj' hne
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr _ ih =>
    intro ht hev hpair j j' hj hj' hne
    simp only [List.mem_cons, Prod.mk.injEq] at hj hj'
    rcases hj with ⟨rfl, hev2⟩ | hj <;> rcases hj' with ⟨rfl, hev2'⟩ | hj'
    · cases hev2
    · cases hev2
    · cases hev2'
    · exact ih ht (fun q hq => hev q (List.mem_cons_of_mem _ hq))
        (List.Pairwise.of_cons hpair) j j' hj hj' hne
  | @stop t i evs dm hown hins hdom htail =>
    intro _ _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
    intro _ _ _ _ _ _
    obtain (⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩ | ⟨-, heq⟩) :=
      F.instrCases _ _ hins <;> cases heq
  | @answer t i m evs _ ih =>
    intro ht hev hpair j j' hj hj' hne
    simp only [List.mem_cons, Prod.mk.injEq] at hj hj'
    rcases hj with ⟨rfl, hev2⟩ | hj <;> rcases hj' with ⟨rfl, hev2'⟩ | hj'
    · cases hev2
    · cases hev2
    · cases hev2'
    · exact ih ht (fun q hq => hev q (List.mem_cons_of_mem _ hq))
        (List.Pairwise.of_cons hpair) j j' hj hj' hne
  | @crash t i evs _ ih =>
    intro _ hev hpair j j' hj hj' hne
    simp only [List.mem_cons, Prod.mk.injEq] at hj hj'
    rcases hj with ⟨rfl, hev2⟩ | hj <;> rcases hj' with ⟨rfl, hev2'⟩ | hj'
    · cases hev2
    · cases hev2
    · cases hev2'
    · have hsucc : PcInv base (TCtl.init (M.code txt) c) := pcInv_init F c
      have hcrash := ih hsucc (fun q hq => hev q (List.mem_cons_of_mem _ hq))
        (List.Pairwise.of_cons hpair) j j' hj hj' hne
      rcases hcrash with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
      · exact Or.inl ⟨k, hk1, hk2⟩
      · exact Or.inr ⟨k, hk1, hk2⟩
  | @glitch t i r v h evs hg hown _ ih =>
    intro _ _ _ _ _ _
    rw [hc] at hg
    cases hg

/-- Ask-once over machine B for the ask-once family: at every ask, the asks of the
    context to the question before it with no crash between them are none. -/
theorem askOnceB_inout {M : CodeModel} {txt : String} {base : Nat}
    (F : InoutFacts M txt base) {h : Hw} (hrows : M.rowsHold txt h) {x : Execution}
    (hx : M.execsB txt h x) : AskOnce x := by
  obtain ⟨hfaults, hcpu⟩ := F.rowsFF h hrows
  have hx2 := hx
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx2
  obtain ⟨hwf, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hrecv0 : ∀ i c m, x.event i = some (.recv c m) → m.label = 0 ∧
      m.payload < 2 ^ 64 := by
    intro i c m hi
    obtain ⟨hl, hp⟩ := hrecv i c m hi
    rw [hl, labelOfText_eq_qlabel, F.qlabelF]
    exact ⟨rfl, hp⟩
  intro j c q hj
  have hform := b_class_inout F hrows hx j (.ask c q) hj
  rcases hform with heq | ⟨v, heq, -⟩ | ⟨dd, _rd, heq⟩ | ⟨cell, w, heq⟩ | ⟨m, heq, -, -⟩ |
    heq | ⟨pc, n, cell, w, sc, ds, heq, -⟩ | ⟨cell, w, heq⟩ | ⟨l, heq⟩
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
          simp only [Bool.and_true, beq_self_eq_true, Bool.not_eq_true,
            decide_eq_false_iff_not] at h2
          exact h2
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
            ⟨l, heq⟩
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

end Gabbro.Core.Goal.M1.Inout
