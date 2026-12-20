module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.PmThreadB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.PortableA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Execution classification at `p_preempt` on machine B (`pm_b_class`): every event of
  every execution has the classified form `PmBEventForm`: the sends of context `0`
  carrying `⟨2, 0, 2⟩` and then `⟨0, 0, 0⟩`, its spawn and preempt of context `2`,
  its end, the sends of context `2` carrying `⟨0, 0, 0⟩`, the ticks, touches and
  answers of contexts `0` and `2` (answers at the labels the text declares),
  transient runs of context `0` at its addresses or of context `2` at its sending
  loop, a crash, a fault, noise or a write-back. A context other than `0` and `2`
  would need a spawn of it since the last crash, and the only spawn target is `2`.
  This is the `p_spawnjoin` classification (`sj_b_class`) over the two thread
  classifications `pm_thread0_class` and `pm_thread2_class`.
-/

/-- An event of an execution of a `p_preempt`-shaped program. -/
def PmBEventForm (qlab : Nat → Nat) (e : Ev) : Prop :=
  e = .send 0 ⟨2, 0, 2⟩ 0 false none ∨ e = .send 0 ⟨0, 0, 0⟩ 0 false none ∨
  e = .send 2 ⟨0, 0, 0⟩ 0 false none ∨ e = .spawn 0 2 0 ∨
  (∃ hs shp, e = .preempt 0 2 hs shp) ∨ (∃ shp, e = .endCtx 0 shp) ∨
  (∃ d rd, e = .tick 0 d rd) ∨ (∃ d rd, e = .tick 2 d rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨ (∃ cell w, e = .touch 2 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨
  (∃ m, e = .recv 2 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨
  e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧
    (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10)) ∨
  (∃ pc n cell w sc ds, e = .spec 2 pc n cell w sc ds ∧ (pc = 11 ∨ pc = 12)) ∨
  (∃ l v, e = .fault l v) ∨ (∃ cell w, e = .noise cell w) ∨ (∃ l, e = .writeBack l) ∨
  ∃ l, e = .drainDev l

/-- Execution classification for a `p_preempt`-shaped program (`pm_b_class`). -/
theorem pm_b_class {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : PmInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 2 → (M.code p).entry c = 4) (hentry2 : (M.code p).entry 2 = 11)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) :
    ∀ i e, x.event i = some e → PmBEventForm qlab e := by
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hspawn : ∀ (s c₀ c' d : Nat), x.event s = some (.spawn c₀ c' d) →
      c' = 2 ∧ d = 0 ∧ c₀ ≠ 2 := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs := hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hth := (hcInfo.1 (hout c₀)).1
    by_cases hc2 : c₀ = 2
    · subst hc2
      have hform := pm_thread2_class hInstr hcpu hentry2 hth (pmBInv2_init_gen hentry2)
        (s, .spawn 2 c' d) hmem
      rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | ⟨shp, hh⟩ |
        ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
    · have hform := pm_thread0_class hInstr hentry0 hcpu hc2 hth
        (pmBInv0_init_gen (hentry0 c₀ hc2)) (s, .spawn c₀ c' d) hmem
      rcases hform with hh | hh | hh | ⟨hs0, shp, hh⟩ | ⟨shp, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ |
        ⟨m, hh⟩ | hh | ⟨pc, n, cell, w, sc, ds, hh, -⟩
      · cases hh
      · cases hh
      · cases hh
        exact ⟨rfl, rfl, hc2⟩
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
      · cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl⟩))))))))))))))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hth := (hcInfo.1 (hout e.ctx)).1
    by_cases hc0 : e.ctx = 0
    · have hc2 : e.ctx ≠ 2 := fun hh => by rw [hc0] at hh; cases hh
      have hform := pm_thread0_class hInstr hentry0 hcpu hc2 hth
        (pmBInv0_init_gen (hentry0 e.ctx hc2)) (i, e) hmem
      rcases hform with hh | hh | hh | ⟨hs0, shp, hh⟩ | ⟨shp, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ |
        ⟨m, hh⟩ | hh | ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .send e.ctx ⟨2, 0, 2⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .send e.ctx ⟨0, 0, 0⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl rfl)
      · have hh' : e = .spawn e.ctx 2 0 := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · have hh' : e = .preempt e.ctx 2 hs0 shp := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs0, shp, rfl⟩))))
      · have hh' : e = .endCtx e.ctx shp := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩)))))
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))))))
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w,
          rfl⟩))))))))
      · have hh' : e = .recv e.ctx m := hh
        have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
        have hpay := (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
        rw [hh', hc0]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩))))))))))
        · rw [hlab, hlabel]
        · exact hpay
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩)))))))))))))
    · by_cases hc2 : e.ctx = 2
      · have hform := pm_thread2_class hInstr hcpu (by rw [hc2]; exact hentry2) hth
          (pmBInv2_init_gen (by rw [hc2]; exact hentry2)) (i, e) hmem
        rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
          ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
        · have hh' : e = .send e.ctx ⟨0, 0, 0⟩ 0 false none := hh
          rw [hh', hc2]
          exact Or.inr (Or.inr (Or.inl rfl))
        · have hh' : e = .tick e.ctx dd _rd := hh
          rw [hh', hc2]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, _rd,
            rfl⟩)))))))
        · have hh' : e = .touch e.ctx cell w := hh
          rw [hh', hc2]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨cell, w, rfl⟩)))))))))
        · have hh' : e = .recv e.ctx m := hh
          have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
          have hpay := (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
          rw [hh', hc2]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨m, rfl, ?_, ?_⟩)))))))))))
          · rw [hlab, hlabel]
          · exact hpay
        · have hh' : e = .crash := hh
          rw [hh']
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
        · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
          rw [hh', hc2]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl,
            hpc⟩))))))))))))))
      · by_cases hcr : e = .crash
        · rw [hcr]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
        · obtain ⟨s, c₀, d, hs, -, -⟩ :=
            (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
          exact absurd (hspawn s c₀ e.ctx d hs).1 hc2

/-- The instruction table of `p_preempt` under an elaboration pinning. -/
theorem pmInstrTable_preempt {M : CodeModel} (hE : M.elaborate = elaborateText) :
    PmInstrTable (M.code p_preempt) := by
  intro pc i hi
  rw [pPreempt_code_of hE] at hi
  exact pPreempt_instr_cases pc i hi

/-- The entries of `p_preempt` under an elaboration pinning. -/
theorem pmEntry_preempt {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (∀ c, c ≠ 2 → (M.code p_preempt).entry c = 4) ∧ (M.code p_preempt).entry 2 = 11 := by
  constructor
  · intro c hc
    rw [pPreempt_code_of hE, pPreempt_entry_all]
    simp only [hc, ↓reduceIte]
  · rw [pPreempt_code_of hE, pPreempt_entry_all]
    simp only [↓reduceIte]

/-- Every event of every B execution of `p_preempt` has the classified form
    (`k3m1_preempt_b_class`). -/
theorem k3m1_preempt_b_class {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) {x : Execution} (hx : M.execsB p_preempt h x) :
    ∀ i e, x.event i = some e → PmBEventForm (fun _ => 0) e := by
  have hout : ∀ c, (M.decl p_preempt).outside c = false := by
    intro c
    have hdecl : M.decl p_preempt = Decl.ofText p_preempt := rfl
    rw [hdecl]
    exact pPreempt_declAt.1 c
  exact pm_b_class (pmInstrTable_preempt hE) (pmEntry_preempt hE).1 (pmEntry_preempt hE).2
    hout (fun q => pm_labelOfText q) hcpu hx

end Gabbro.Core.Goal.M1
