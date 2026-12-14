module

public import Core.Trusted.Proofs.K3.B.TransientB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Coupling of thread derivations at `p0` (assignment K3-B4): two derivations starting from
  phase-related strengthened-invariant controls, whose event lists agree below `N`, can be
  advanced together to the first event at or after `N`, staying phase-related throughout. The
  only slack is the silent jump, which has no event: a derivation may take it before an answer
  while the other takes it after, so phases `1` and `4` are related.
-/

/-- The phase of a control owing an unticked instruction: the send's at `1`, the jump's at `0`. -/
theorem bPhase_tick_pre {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = false) :
    (bPhase t = 2 ∧ t.pc = 1) ∨ (bPhase t = 4 ∧ t.pc = 0) := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'

/-- The phase of a control owing a ticked instruction: the send's at `1`, the jump's at `0`. -/
theorem bPhase_touch_pre {hw : Hw} {t : TCtl} {p : Pending} (ht : BInvD hw t)
    (h0 : t.owed = some p) (htk : p.ticked = true) :
    (bPhase t = 3 ∧ t.pc = 1) ∨ (bPhase t = 5 ∧ t.pc = 0) := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨-, -, h0'⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inl ⟨hph, hpc⟩
  · obtain ⟨p', h0', -, htk', -, -⟩ := h
    have hpp : p' = p := Option.some.inj (h0'.symm.trans h0)
    rw [hpp, htk] at htk'
    cases htk'
  · obtain ⟨p', -, -, -, hpc, hph⟩ := h
    exact Or.inr ⟨hph, hpc⟩

/-- The phase of a control owing nothing: the send's next address `0`, the jump's next `1`. -/
theorem bPhase_none_pre {hw : Hw} {t : TCtl} (ht : BInvD hw t) (h0 : t.owed = none) :
    (bPhase t = 0 ∧ t.pc = 0) ∨ (bPhase t = 1 ∧ t.pc = 1) := by
  rcases bInvD_phase ht with h | h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1⟩
  · exact Or.inr ⟨h.1, h.2.1⟩
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'
  · obtain ⟨p', h0', -, -, -, -⟩ := h
    rw [h0] at h0'
    cases h0'

/-- Closing branches that join at a point keeps the strengthened invariant. -/
theorem bInvD_atJoin {hw : Hw} {t : TCtl} (ht : BInvD hw t) (j : Nat → Option Nat) :
    BInvD hw (t.atJoin j) :=
  ⟨bInv_atJoin ht.1 j, ht.2⟩

/-- Every index of a pairwise-increasing list starting at or after `N` is at least `N`. -/
theorem mem_ge_cons {N i : Nat} {e : Ev} {evs : List (Nat × Ev)}
    (hi : N ≤ i) (hpair : ((i, e) :: evs).Pairwise (fun p q => p.1 < q.1)) :
    ∀ p ∈ (i, e) :: evs, N ≤ p.1 := by
  rw [List.pairwise_cons] at hpair
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact hi
  · have hlt : i < p.1 := hpair.1 p hp
    omega

/-- Agreement below `N` transfers the lower bound on remaining indices to the other list. -/
theorem mem_ge_trans {N : Nat} {evs evs' : List (Nat × Ev)}
    (h1 : ∀ p ∈ evs, N ≤ p.1) (hmem2 : ∀ p ∈ evs', p.1 < N → p ∈ evs) :
    ∀ p ∈ evs', N ≤ p.1 := by
  intro p hp
  by_contra hlt
  have hlt' : p.1 < N := by omega
  have hge := h1 p (hmem2 p hp hlt')
  omega

/-- An element of a pairwise-increasing list after its head lies in its tail. -/
theorem mem_tail_of_pairwise {i : Nat} {e : Ev} {evs : List (Nat × Ev)} {p : Nat × Ev}
    (hp : p ∈ (i, e) :: evs) (hlt : i < p.1) : p ∈ evs := by
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · have hlt' : i < i := hlt
    omega
  · exact hp

/-- An element of a consumed list at or after `N` lies in its tail, since the head is below `N`. -/
theorem mem_tail_of_cons_ge {N i : Nat} {e : Ev} {evs : List (Nat × Ev)} {p : Nat × Ev}
    (hp : p ∈ (i, e) :: evs) (hge : N ≤ p.1) (hi : i < N) : p ∈ evs := by
  simp only [List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact False.elim (by omega)
  · exact hp

/-- Two thread derivations at `p0` from phase-related strengthened-invariant controls, agreeing
    below `N`, advance together to the first event at or after `N`, staying related; remaining
    events at or after `N` of either derivation are still present afterwards. -/
theorem thread_couple {hw : Hw} (hc : hw.cpuFaults = false) {z z' : Execution} {N : Nat}
    (hDom : ∀ i d, z.DomainAt 0 i d → d = 0) (hDom' : ∀ i d, z'.DomainAt 0 i d → d = 0) :
    ∀ {t : TCtl} {evs : List (Nat × Ev)}, Thread z (M0.code p0) hw 0 t evs →
      ∀ {t2 : TCtl} {evs' : List (Nat × Ev)}, Thread z' (M0.code p0) hw 0 t2 evs' →
      BInvD hw t → BInvD hw t2 → BRel t t2 →
      evs.Pairwise (fun p q => p.1 < q.1) → evs'.Pairwise (fun p q => p.1 < q.1) →
      (∀ p ∈ evs, p.1 < N → p ∈ evs') → (∀ p ∈ evs', p.1 < N → p ∈ evs) →
      ∃ t̂ t̂2 ê ê', Thread z (M0.code p0) hw 0 t̂ ê ∧ Thread z' (M0.code p0) hw 0 t̂2 ê' ∧
        BInvD hw t̂ ∧ BInvD hw t̂2 ∧ BRel t̂ t̂2 ∧
        (∀ p ∈ ê, N ≤ p.1) ∧ (∀ p ∈ ê', N ≤ p.1) ∧
        (∀ p ∈ evs, N ≤ p.1 → p ∈ ê) ∧ ∀ p ∈ evs', N ≤ p.1 → p ∈ ê' := by
  intro t evs h1
  induction h1 with
  | @done t =>
      intro t2 evs' h2 ht ht2 hrel _ hpair2 _ hmem2
      have hb1 : ∀ p ∈ ([] : List (Nat × Ev)), N ≤ p.1 := by
        intro p hp
        cases hp
      refine ⟨t, t2, [], evs', Thread.done t, h2, ht, ht2, hrel, hb1,
        mem_ge_trans hb1 hmem2, ?_, ?_⟩
      · intro p hp _
        cases hp
      · intro p hp _
        exact hp
  | @silent t t' ins evs dm w hown hins hs hdm htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
      · rw [rins] at hs
        cases hs
      · subst rins
        cases hs with
        | jump k =>
            have ht1post : BInvD hw { { t with pc := 0 } with owed := some (⟨.jump 0,
                t.view (.jump 0), t.touchOf { t with pc := 0 } (.jump 0),
                hw.timingCell dm, w, false⟩ : Pending) } :=
              bInvD_silent_jump ht hpc1 (hDom _ dm hdm)
            have hph1 : bPhase t = 1 := by
              simp only [bPhase, hown, hpc1] <;> rfl
            have hph1post : bPhase { { t with pc := 0 } with owed := some (⟨.jump 0,
                t.view (.jump 0), t.touchOf { t with pc := 0 } (.jump 0),
                hw.timingCell dm, w, false⟩ : Pending) } = 4 := by
              simp only [bPhase] <;> rfl
            apply ih h2 ht1post ht2 _ hpair1 hpair2 hmem1 hmem2
            simp only [BRel, hph1] at hrel
            rcases hrel with h | ⟨-, h⟩ | ⟨h, -⟩
            · simp only [BRel, hph1post, ← h]
              exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · simp only [BRel, hph1post, h]
              exact Or.inl rfl
            · cases h
  | @emit t t' ins i e evs dm w hown hins hem hdm htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · have hmin' : ∀ q ∈ evs', i ≤ q.1 := by
          intro q hq
          by_contra hlt
          have hqe : q ∈ (i, e) :: evs := hmem2 q hq (by omega)
          rw [List.pairwise_cons] at hpair1
          simp only [List.mem_cons] at hqe
          rcases hqe with heq | hmemq
          · have hqi : q.1 = i := congrArg Prod.fst heq
            omega
          · have hqi : i < q.1 := hpair1.1 q hmemq
            omega
        obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) hmin'
        subst hev'
        obtain (⟨hpc1, rins⟩ | ⟨hpc1, rins⟩) := p0_code_instr_cases t.pc ins hins
        · subst rins
          cases hem with
          | send q p label channel released auth ai hAuth =>
              have hph1 : bPhase t = 0 := by
                simp only [bPhase, hown, hpc1] <;> rfl
              have hpcj : (t.atJoin (M0.code p0).joinAt).pc = 0 := hpc1
              have ht1post : BInvD hw { (t.atJoin (M0.code p0).joinAt).next with
                  owed := some (⟨.send 0 0 0 0 false none,
                    t.view (.send 0 0 0 0 false none),
                    t.touchOf (t.atJoin (M0.code p0).joinAt).next
                      (.send 0 0 0 0 false none),
                    hw.timingCell dm, w, false⟩ : Pending) } :=
                bInvD_emit_send (bInvD_atJoin ht _) hpcj (hDom i dm hdm)
              have hph1post : bPhase { (t.atJoin (M0.code p0).joinAt).next with
                  owed := some (⟨.send 0 0 0 0 false none,
                    t.view (.send 0 0 0 0 false none),
                    t.touchOf (t.atJoin (M0.code p0).joinAt).next
                      (.send 0 0 0 0 false none),
                    hw.timingCell dm, w, false⟩ : Pending) } = 2 := by
                simp only [bPhase, hpcj] <;> rfl
              cases h2 with
              | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
                  obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                    p0_code_instr_cases t2.pc ins2 hins2
                  · rw [rins2] at hs2
                    cases hs2
                  · have hph2 : bPhase t2 = 1 := by
                      simp only [bPhase, hown2, hpc2] <;> rfl
                    simp only [BRel, hph1, hph2] at hrel
                    rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
              | @emit t2 t2' ins2 i2 e2 evs2 dm2 w2 hown2 hins2 hem2 hdm2 htail2 =>
                  obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                    p0_code_instr_cases t2.pc ins2 hins2
                  · subst rins2
                    cases hem2 with
                    | send q2 p2 label2 channel2 released2 auth2 ai2 hAuth2 =>
                        have hpcj2 : (t2.atJoin (M0.code p0).joinAt).pc = 0 := hpc2
                        have ht2post : BInvD hw { (t2.atJoin (M0.code p0).joinAt).next with
                            owed := some (⟨.send 0 0 0 0 false none,
                              t2.view (.send 0 0 0 0 false none),
                              t2.touchOf (t2.atJoin (M0.code p0).joinAt).next
                                (.send 0 0 0 0 false none),
                              hw.timingCell dm2, w2, false⟩ : Pending) } :=
                          bInvD_emit_send (bInvD_atJoin ht2 _) hpcj2 (hDom' i dm2 hdm2)
                        have hph2post : bPhase { (t2.atJoin (M0.code p0).joinAt).next with
                            owed := some (⟨.send 0 0 0 0 false none,
                              t2.view (.send 0 0 0 0 false none),
                              t2.touchOf (t2.atJoin (M0.code p0).joinAt).next
                                (.send 0 0 0 0 false none),
                              hw.timingCell dm2, w2, false⟩ : Pending) } = 2 := by
                          simp only [bPhase, hpcj2] <;> rfl
                        obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                            hm2⟩ :=
                          ih htail2 ht1post ht2post
                            (by simp only [BRel, hph1post, hph2post]; exact Or.inl rfl)
                            (List.pairwise_cons.mp hpair1).2
                            (List.pairwise_cons.mp hpair2).2
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair1).1 p hp))
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair2).1 p hp))
                        refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                        · intro p hp hge
                          exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                        · intro p hp hge
                          exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                  · rw [rins2] at hem2
                    cases hem2
        · rw [rins] at hem
          cases hem
      · refine ⟨t, t2, (i, e) :: evs, evs', Thread.emit dm w hown hins hem hdm htail, h2,
          ht, ht2, hrel, mem_ge_cons (by omega) hpair1,
          mem_ge_trans (mem_ge_cons (by omega) hpair1) hmem2, ?_, ?_⟩
        · intro p hp _
          exact hp
        · intro p hp _
          exact hp
  | @tick t p i evs hown htk hu htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · have hmin' : ∀ q ∈ evs', i ≤ q.1 := by
          intro q hq
          by_contra hlt
          have hqe : q ∈ (i, .tick 0 (hw.dur p.ins p.w p.view)) :: evs :=
            hmem2 q hq (by omega)
          rw [List.pairwise_cons] at hpair1
          simp only [List.mem_cons] at hqe
          rcases hqe with heq | hmemq
          · have hqi : q.1 = i := congrArg Prod.fst heq
            omega
          · have hqi : i < q.1 := hpair1.1 q hmemq
            omega
        obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) hmin'
        subst hev'
        have ht1post : BInvD hw { t with owed := some { p with ticked := true } } :=
          bInvD_tick ht hown htk
        rcases bPhase_tick_pre ht hown htk with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩
        · have hph1post : bPhase { t with owed := some { p with ticked := true } } = 3 := by
            simp only [bPhase, hpc1v] <;> rfl
          cases h2 with
          | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
              obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                p0_code_instr_cases t2.pc ins2 hins2
              · rw [rins2] at hs2
                cases hs2
              · have hph2 : bPhase t2 = 1 := by
                  simp only [bPhase, hown2, hpc2] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
          | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
              have ht2post : BInvD hw { t2 with owed := some { p2 with ticked := true } } :=
                bInvD_tick ht2 hown2 htk2
              rcases bPhase_tick_pre ht2 hown2 htk2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩
              · have hph2post : bPhase { t2 with owed := some { p2 with ticked := true } } =
                    3 := by
                  simp only [bPhase, hpc2v] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                    ih htail2 ht1post ht2post
                      (by simp only [BRel, hph1post, hph2post]; exact Or.inl rfl)
                      (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair1).1 p hp))
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair2).1 p hp))
                  refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                  · intro p hp hge
                    exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                  · intro p hp hge
                    exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                · cases h
                · cases h
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
        · have hph1post : bPhase { t with owed := some { p with ticked := true } } = 5 := by
            simp only [bPhase, hpc1v] <;> rfl
          cases h2 with
          | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
              obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                p0_code_instr_cases t2.pc ins2 hins2
              · rw [rins2] at hs2
                cases hs2
              · have hph2 : bPhase t2 = 1 := by
                  simp only [bPhase, hown2, hpc2] <;> rfl
                have ht2'eq : t2' = { t2 with pc := 0 } := by
                  cases hs2 with
                  | jump k =>
                      cases rins2
                      rfl
                subst ht2'eq
                subst rins2
                have ht2s : BInvD hw { { t2 with pc := 0 } with owed := some (⟨.jump 0,
                    t2.view (.jump 0), t2.touchOf { t2 with pc := 0 } (.jump 0),
                    hw.timingCell dm2, w2, false⟩ : Pending) } :=
                  bInvD_silent_jump ht2 hpc2 (hDom' _ dm2 hdm2)
                cases htail2 with
                | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                    cases hown3
                | @tick t2s p2 i3 evs3 hown3 htk3 hu3 htail3 =>
                    have ht2post : BInvD hw { t2s with owed := some { p2 with ticked := true } } :=
                      bInvD_tick ht2s hown3 htk3
                    have hph2post : bPhase { t2s with owed := some { p2 with ticked := true } } =
                        5 := by
                      simp only [bPhase] <;> rfl
                    simp only [BRel, hph1, hph2] at hrel
                    rcases hrel with h | ⟨h, -⟩ | ⟨-, -⟩
                    · cases h
                    · cases h
                    · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                        ih htail3 ht1post ht2post
                          (by simp only [BRel, hph1post, hph2post]; exact Or.inl rfl)
                          (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                          (fun p hp hpN => mem_tail_of_pairwise
                            (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                            ((List.pairwise_cons.mp hpair1).1 p hp))
                          (fun p hp hpN => mem_tail_of_pairwise
                            (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                            ((List.pairwise_cons.mp hpair2).1 p hp))
                      refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                      · intro p hp hge
                        exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                      · intro p hp hge
                        exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
          | @tick t2 p2 i2 evs2 hown2 htk2 hu2 htail2 =>
              have ht2post : BInvD hw { t2 with owed := some { p2 with ticked := true } } :=
                bInvD_tick ht2 hown2 htk2
              rcases bPhase_tick_pre ht2 hown2 htk2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
              · have hph2post : bPhase { t2 with owed := some { p2 with ticked := true } } =
                    5 := by
                  simp only [bPhase, hpc2v] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                    ih htail2 ht1post ht2post
                      (by simp only [BRel, hph1post, hph2post]; exact Or.inl rfl)
                      (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair1).1 p hp))
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair2).1 p hp))
                  refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                  · intro p hp hge
                    exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                  · intro p hp hge
                    exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                · cases h
                · cases h
      · refine ⟨t, t2, (i, .tick 0 (hw.dur p.ins p.w p.view)) :: evs, evs',
          Thread.tick hown htk hu htail, h2, ht, ht2, hrel,
          mem_ge_cons (by omega) hpair1,
          mem_ge_trans (mem_ge_cons (by omega) hpair1) hmem2, ?_, ?_⟩
        · intro p hp _
          exact hp
        · intro p hp _
          exact hp
  | @touch t p i evs hown htk htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · have hmin' : ∀ q ∈ evs', i ≤ q.1 := by
          intro q hq
          by_contra hlt
          have hqe : q ∈ (i, .touch 0 p.cell
              (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) :: evs :=
            hmem2 q hq (by omega)
          rw [List.pairwise_cons] at hpair1
          simp only [List.mem_cons] at hqe
          rcases hqe with heq | hmemq
          · have hqi : q.1 = i := congrArg Prod.fst heq
            omega
          · have hqi : i < q.1 := hpair1.1 q hmemq
            omega
        obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) hmin'
        subst hev'
        have ht1post : BInvD hw { t with owed := none } := bInvD_touch ht hown htk
        rcases bPhase_touch_pre ht hown htk with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩
        · have hph1post : bPhase { t with owed := none } = 1 := by
            simp only [bPhase, hpc1v] <;> rfl
          cases h2 with
          | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
              obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                p0_code_instr_cases t2.pc ins2 hins2
              · rw [rins2] at hs2
                cases hs2
              · have hph2 : bPhase t2 = 1 := by
                  simp only [bPhase, hown2, hpc2] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
          | @touch t2 p2 i2 evs2 hown2 htk2 htail2 =>
              have ht2post : BInvD hw { t2 with owed := none } :=
                bInvD_touch ht2 hown2 htk2
              rcases bPhase_touch_pre ht2 hown2 htk2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩
              · have hph2post : bPhase { t2 with owed := none } = 1 := by
                  simp only [bPhase, hpc2v] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                    ih htail2 ht1post ht2post
                      (by simp only [BRel, hph1post, hph2post]; exact Or.inl rfl)
                      (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair1).1 p hp))
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair2).1 p hp))
                  refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                  · intro p hp hge
                    exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                  · intro p hp hge
                    exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                · cases h
                · cases h
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
        · have hph1post : bPhase { t with owed := none } = 0 := by
            simp only [bPhase, hpc1v] <;> rfl
          cases h2 with
          | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
              obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                p0_code_instr_cases t2.pc ins2 hins2
              · rw [rins2] at hs2
                cases hs2
              · have hph2 : bPhase t2 = 1 := by
                  simp only [bPhase, hown2, hpc2] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
          | @touch t2 p2 i2 evs2 hown2 htk2 htail2 =>
              have ht2post : BInvD hw { t2 with owed := none } :=
                bInvD_touch ht2 hown2 htk2
              rcases bPhase_touch_pre ht2 hown2 htk2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
              · have hph2post : bPhase { t2 with owed := none } = 0 := by
                  simp only [bPhase, hpc2v] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                    ih htail2 ht1post ht2post
                      (by simp only [BRel, hph1post, hph2post]; exact Or.inl rfl)
                      (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair1).1 p hp))
                      (fun p hp hpN => mem_tail_of_pairwise
                        (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                        ((List.pairwise_cons.mp hpair2).1 p hp))
                  refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                  · intro p hp hge
                    exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                  · intro p hp hge
                    exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                · cases h
                · cases h
      · refine ⟨t, t2, (i, .touch 0 p.cell (hw.touch (z.uarchAt i p.cell) p.ins p.touch)) ::
          evs, evs', Thread.touch hown htk htail, h2, ht, ht2, hrel,
          mem_ge_cons (by omega) hpair1,
          mem_ge_trans (mem_ge_cons (by omega) hpair1) hmem2, ?_, ?_⟩
        · intro p hp _
          exact hp
        · intro p hp _
          exact hp
  | @spec t i pc n w ds sc evs dm hown hdom hpcEq hn htr htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · have hmin' : ∀ q ∈ evs', i ≤ q.1 := by
          intro q hq
          by_contra hlt
          have hqe : q ∈ (i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs :=
            hmem2 q hq (by omega)
          rw [List.pairwise_cons] at hpair1
          simp only [List.mem_cons] at hqe
          rcases hqe with heq | hmemq
          · have hqi : q.1 = i := congrArg Prod.fst heq
            omega
          · have hqi : i < q.1 := hpair1.1 q hmemq
            omega
        obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) hmin'
        subst hev'
        rcases bPhase_none_pre ht hown with ⟨hph1, hpc1v⟩ | ⟨hph1, hpc1v⟩
        · cases h2 with
          | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
              obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                p0_code_instr_cases t2.pc ins2 hins2
              · rw [rins2] at hs2
                cases hs2
              · have hph2 : bPhase t2 = 1 := by
                  simp only [bPhase, hown2, hpc2] <;> rfl
                simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
          | @spec t2 i2 pc2 n2 w2 ds2 sc2 evs2 dm2 hown2 hdom2 hpcEq2 hn2 htr2 htail2 =>
              rcases bPhase_none_pre ht2 hown2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩
              · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                  ih htail2 ht ht2 hrel
                    (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                    (fun p hp hpN => mem_tail_of_pairwise
                      (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                      ((List.pairwise_cons.mp hpair1).1 p hp))
                    (fun p hp hpN => mem_tail_of_pairwise
                      (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                      ((List.pairwise_cons.mp hpair2).1 p hp))
                refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                · intro p hp hge
                  exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                · intro p hp hge
                  exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
        · cases h2 with
          | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
              obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
                p0_code_instr_cases t2.pc ins2 hins2
              · rw [rins2] at hs2
                cases hs2
              · cases htail2 with
                | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                    cases hown3
                | @spec t2s i3 pc3 n3 w3 ds3 sc3 evs3 dm3 hown3 _ _ _ _ _ =>
                    cases hown3
          | @spec t2 i2 pc2 n2 w2 ds2 sc2 evs2 dm2 hown2 hdom2 hpcEq2 hn2 htr2 htail2 =>
              rcases bPhase_none_pre ht2 hown2 with ⟨hph2, hpc2v⟩ | ⟨hph2, hpc2v⟩
              · simp only [BRel, hph1, hph2] at hrel
                rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                · cases h
                · cases h
                · cases h
              · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                  ih htail2 ht ht2 hrel
                    (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                    (fun p hp hpN => mem_tail_of_pairwise
                      (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                      ((List.pairwise_cons.mp hpair1).1 p hp))
                    (fun p hp hpN => mem_tail_of_pairwise
                      (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                      ((List.pairwise_cons.mp hpair2).1 p hp))
                refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                · intro p hp hge
                  exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                · intro p hp hge
                  exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
      · refine ⟨t, t2, (i, .spec 0 pc n (hw.timingCell dm) w sc ds) :: evs, evs',
          Thread.spec dm hown hdom hpcEq hn htr htail, h2, ht, ht2, hrel,
          mem_ge_cons (by omega) hpair1,
          mem_ge_trans (mem_ge_cons (by omega) hpair1) hmem2, ?_, ?_⟩
        · intro p hp _
          exact hp
        · intro p hp _
          exact hp
  | @stop t i evs dm hown hins hdom htail =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @stopCrash t i k evs rest dm hown hins hdom htail _ ih =>
      obtain (⟨-, heq⟩ | ⟨-, heq⟩) := p0_code_instr_cases t.pc .stop hins <;> cases heq
  | @answer t i m evs htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · have hmin' : ∀ q ∈ evs', i ≤ q.1 := by
          intro q hq
          by_contra hlt
          have hqe : q ∈ (i, .recv 0 m) :: evs := hmem2 q hq (by omega)
          rw [List.pairwise_cons] at hpair1
          simp only [List.mem_cons] at hqe
          rcases hqe with heq | hmemq
          · have hqi : q.1 = i := congrArg Prod.fst heq
            omega
          · have hqi : i < q.1 := hpair1.1 q hmemq
            omega
        obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) hmin'
        subst hev'
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · rw [rins2] at hs2
              cases hs2
            · subst rins2
              cases hs2 with
              | jump k =>
                  have hph2 : bPhase t2 = 1 := by
                    simp only [bPhase, hown2, hpc2] <;> rfl
                  have ht2s : BInvD hw { { t2 with pc := 0 } with owed := some (⟨.jump 0,
                      t2.view (.jump 0), t2.touchOf { t2 with pc := 0 } (.jump 0),
                      hw.timingCell dm2, w2, false⟩ : Pending) } :=
                    bInvD_silent_jump ht2 hpc2 (hDom' _ dm2 hdm2)
                  have hph2post : bPhase { { t2 with pc := 0 } with owed := some (⟨.jump 0,
                      t2.view (.jump 0), t2.touchOf { t2 with pc := 0 } (.jump 0),
                      hw.timingCell dm2, w2, false⟩ : Pending) } = 4 := by
                    simp only [bPhase] <;> rfl
                  cases htail2 with
                  | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                      cases hown3
                  | @answer t2s i3 m3 evs3 htail3 =>
                      simp only [BRel, hph2] at hrel
                      rcases hrel with h | ⟨h, -⟩ | ⟨h, -⟩
                      · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                            hm2⟩ :=
                          ih htail3 ht ht2s
                            (by simp only [BRel, h, hph2post]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
                            (List.pairwise_cons.mp hpair1).2
                            (List.pairwise_cons.mp hpair2).2
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair1).1 p hp))
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair2).1 p hp))
                        refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                        · intro p hp hge
                          exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                        · intro p hp hge
                          exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                      · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                            hm2⟩ :=
                          ih htail3 ht ht2s
                            (by simp only [BRel, h, hph2post]; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
                            (List.pairwise_cons.mp hpair1).2
                            (List.pairwise_cons.mp hpair2).2
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair1).1 p hp))
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair2).1 p hp))
                        refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                        · intro p hp hge
                          exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                        · intro p hp hge
                          exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
                      · obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1,
                            hm2⟩ :=
                          ih htail3 ht ht2s
                            (by simp only [BRel, h, hph2post]; exact Or.inl rfl)
                            (List.pairwise_cons.mp hpair1).2
                            (List.pairwise_cons.mp hpair2).2
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair1).1 p hp))
                            (fun p hp hpN => mem_tail_of_pairwise
                              (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                              ((List.pairwise_cons.mp hpair2).1 p hp))
                        refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                        · intro p hp hge
                          exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                        · intro p hp hge
                          exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
        | @answer t2 i2 m2 evs2 htail2 =>
            obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
              ih htail2 ht ht2 hrel
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                (fun p hp hpN => mem_tail_of_pairwise
                  (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                  ((List.pairwise_cons.mp hpair1).1 p hp))
                (fun p hp hpN => mem_tail_of_pairwise
                  (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                  ((List.pairwise_cons.mp hpair2).1 p hp))
            refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
            · intro p hp hge
              exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
            · intro p hp hge
              exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
      · refine ⟨t, t2, (i, .recv 0 m) :: evs, evs', Thread.answer htail, h2, ht, ht2, hrel,
          mem_ge_cons (by omega) hpair1,
          mem_ge_trans (mem_ge_cons (by omega) hpair1) hmem2, ?_, ?_⟩
        · intro p hp _
          exact hp
        · intro p hp _
          exact hp
  | @crash t i evs htail ih =>
      intro t2 evs' h2 ht ht2 hrel hpair1 hpair2 hmem1 hmem2
      by_cases hiN : i < N
      · have hmin' : ∀ q ∈ evs', i ≤ q.1 := by
          intro q hq
          by_contra hlt
          have hqe : q ∈ (i, .crash) :: evs := hmem2 q hq (by omega)
          rw [List.pairwise_cons] at hpair1
          simp only [List.mem_cons] at hqe
          rcases hqe with heq | hmemq
          · have hqi : q.1 = i := congrArg Prod.fst heq
            omega
          · have hqi : i < q.1 := hpair1.1 q hmemq
            omega
        obtain ⟨rest', hev'⟩ := pairwise_head_eq hpair2
          (hmem1 _ List.mem_cons_self hiN) hmin'
        subst hev'
        have hphinit : bPhase (TCtl.init (M0.code p0) 0) = 0 := by
          simp only [bPhase, show (TCtl.init (M0.code p0) 0).pc = 0 from p0_code_entry 0] <;>
            rfl
        cases h2 with
        | @silent t2 t2' ins2 evs2 dm2 w2 hown2 hins2 hs2 hdm2 htail2 =>
            obtain (⟨hpc2, rins2⟩ | ⟨hpc2, rins2⟩) :=
              p0_code_instr_cases t2.pc ins2 hins2
            · rw [rins2] at hs2
              cases hs2
            · subst rins2
              cases hs2 with
              | jump k =>
                  cases htail2 with
                  | @silent t2s t2s' ins3 evs3 dm3 w3 hown3 _ _ _ _ =>
                      cases hown3
                  | @crash t2s i3 evs3 htail3 =>
                      obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
                        ih htail3 (bInvD_init hw 0) (bInvD_init hw 0)
                          (by simp only [BRel, hphinit]; exact Or.inl rfl)
                          (List.pairwise_cons.mp hpair1).2
                          (List.pairwise_cons.mp hpair2).2
                          (fun p hp hpN => mem_tail_of_pairwise
                            (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                            ((List.pairwise_cons.mp hpair1).1 p hp))
                          (fun p hp hpN => mem_tail_of_pairwise
                            (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                            ((List.pairwise_cons.mp hpair2).1 p hp))
                      refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
                      · intro p hp hge
                        exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
                      · intro p hp hge
                        exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
        | @crash t2 i2 evs2 htail2 =>
            obtain ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, hm1, hm2⟩ :=
              ih htail2 (bInvD_init hw 0) (bInvD_init hw 0)
                (by simp only [BRel, hphinit]; exact Or.inl rfl)
                (List.pairwise_cons.mp hpair1).2 (List.pairwise_cons.mp hpair2).2
                (fun p hp hpN => mem_tail_of_pairwise
                  (hmem1 p (List.mem_cons_of_mem _ hp) hpN)
                  ((List.pairwise_cons.mp hpair1).1 p hp))
                (fun p hp hpN => mem_tail_of_pairwise
                  (hmem2 p (List.mem_cons_of_mem _ hp) hpN)
                  ((List.pairwise_cons.mp hpair2).1 p hp))
            refine ⟨t̂, t̂2, ê, ê', hth1, hth2, hB1, hB2, hrel', hb1, hb2, ?_, ?_⟩
            · intro p hp hge
              exact hm1 p (mem_tail_of_cons_ge hp hge hiN) hge
            · intro p hp hge
              exact hm2 p (mem_tail_of_cons_ge hp hge hiN) hge
      · refine ⟨t, t2, (i, .crash) :: evs, evs', Thread.crash htail, h2, ht, ht2, hrel,
          mem_ge_cons (by omega) hpair1,
          mem_ge_trans (mem_ge_cons (by omega) hpair1) hmem2, ?_, ?_⟩
        · intro p hp _
          exact hp
        · intro p hp _
          exact hp
  | @glitch t i r v h evs hg hown _ ih =>
      rw [hc] at hg
      cases hg

end Gabbro.Core.Goal
