module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn3.SjThread1B
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Bridge

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Execution classification at `p_spawnjoin` on machine B (`sj_b_class`): every event of
  every execution has the classified form `SjBEventForm`: the sends of context `0`
  carrying `⟨1, 0, 1⟩`, its spawn and join of context `1`, the end of context `1`, the
  ticks, touches and answers of contexts `0` and `1` (answers at the labels the text
  declares), transient runs of context `0` at its addresses or of context `1` at its
  stop, a crash, a fault, noise or a write-back. A context other than `0` and `1` would
  need a spawn of it since the last crash, and the only spawn target is `1`. This is the
  family classification (`FamB/RunsB.lean`, `f1_b_class`) over the two thread
  classifications `sj_thread0_class` and `sj_thread1_class`.
-/

/-- An event of an execution of a `p_spawnjoin`-shaped program: the classified forms of
    contexts `0` and `1`, a crash, or a hardware fault, noise or write-back. -/
def SjBEventForm (qlab : Nat → Nat) (e : Ev) : Prop :=
  e = .send 0 ⟨1, 0, 1⟩ 0 false none ∨ e = .spawn 0 1 0 ∨ e = .join 0 1 ∨ (∃ shp, e = .endCtx 1 shp) ∨
  (∃ d rd, e = .tick 0 d rd) ∨ (∃ d rd, e = .tick 1 d rd) ∨
  (∃ cell w, e = .touch 0 cell w) ∨ (∃ cell w, e = .touch 1 cell w) ∨
  (∃ m, e = .recv 0 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨
  (∃ m, e = .recv 1 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨
  e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧
    (pc = 4 ∨ pc = 5 ∨ pc = 6 ∨ pc = 7 ∨ pc = 8 ∨ pc = 9 ∨ pc = 10 ∨ pc = 12 ∨ pc = 13)) ∨
  (∃ pc n cell w sc ds, e = .spec 1 pc n cell w sc ds ∧ pc = 11) ∨
  (∃ l v, e = .fault l v) ∨ (∃ cell w, e = .noise cell w) ∨ (∃ l, e = .writeBack l) ∨
  ∃ l, e = .drainDev l

/-- Execution classification for a `p_spawnjoin`-shaped program (`sj_b_class`). -/
theorem sj_b_class {M : CodeModel} {p : String} {qlab : Nat → Nat}
    (hInstr : SjInstrTable (M.code p))
    (hentry0 : ∀ c, c ≠ 1 → (M.code p).entry c = 4) (hentry1 : (M.code p).entry 1 = 11)
    (hout : ∀ c, (M.decl p).outside c = false)
    (hlabel : ∀ q, labelOfText p q = qlab q) {h : Hw} (hcpu : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB p h x) :
    ∀ i e, x.event i = some e → SjBEventForm qlab e := by
  obtain ⟨hexec, -, hrecv, -, -, -⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hspawn : ∀ (s c₀ c' d : Nat), x.event s = some (.spawn c₀ c' d) →
      c' = 1 ∧ d = 0 ∧ c₀ ≠ 1 := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs := hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hth := (hcInfo.1 (hout c₀)).1
    by_cases hc1 : c₀ = 1
    · subst hc1
      have hform := sj_thread1_class hInstr hcpu hentry1 hth (sjBInv1_init_gen hentry1)
        (s, .spawn 1 c' d) hmem
      rcases hform with ⟨shp, hh⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
    · have hform := sj_thread0_class hInstr hentry0 hcpu hc1 hth
        (sjBInv0_init_gen (hentry0 c₀ hc1)) (s, .spawn c₀ c' d) hmem
      rcases hform with hh | hh | hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, -⟩
      · cases hh
      · cases hh
        exact ⟨rfl, rfl, hc1⟩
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
        (Or.inr (Or.inl rfl))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨_, rfl⟩))))))))))))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hth := (hcInfo.1 (hout e.ctx)).1
    by_cases hc0 : e.ctx = 0
    · have hc1 : e.ctx ≠ 1 := fun hh => by rw [hc0] at hh; cases hh
      have hform := sj_thread0_class hInstr hentry0 hcpu hc1 hth
        (sjBInv0_init_gen (hentry0 e.ctx hc1)) (i, e) hmem
      rcases hform with hh | hh | hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
        ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .send e.ctx ⟨1, 0, 1⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .spawn e.ctx 1 0 := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl rfl)
      · have hh' : e = .join e.ctx 1 := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl rfl))
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))))
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))))))
      · have hh' : e = .recv e.ctx m := hh
        have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
        have hpay := (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
        rw [hh', hc0]
        refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl,
          ?_, ?_⟩))))))))
        · rw [hlab, hlabel]
        · exact hpay
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl rfl))))))))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩)))))))))))
    · by_cases hc1 : e.ctx = 1
      · have hform := sj_thread1_class hInstr hcpu (by rw [hc1]; exact hentry1) hth
          (sjBInv1_init_gen (by rw [hc1]; exact hentry1)) (i, e) hmem
        rcases hform with hh | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
          ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
        · obtain ⟨shp, hh'⟩ := hh
          have hh'' : e = .endCtx e.ctx shp := hh'
          rw [hh'', hc1]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨shp, rfl⟩)))
        · have hh' : e = .tick e.ctx dd _rd := hh
          rw [hh', hc1]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩)))))
        · have hh' : e = .touch e.ctx cell w := hh
          rw [hh', hc1]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w,
            rfl⟩)))))))
        · have hh' : e = .recv e.ctx m := hh
          have hlab := (hrecv i e.ctx m (by rw [← hh']; exact hi)).1
          have hpay := (hrecv i e.ctx m (by rw [← hh']; exact hi)).2
          rw [hh', hc1]
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨m, rfl, ?_, ?_⟩)))))))))
          · rw [hlab, hlabel]
          · exact hpay
        · have hh' : e = .crash := hh
          rw [hh']
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl rfl))))))))))
        · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
          rw [hh', hc1]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩))))))))))))
      · by_cases hcr : e = .crash
        · rw [hcr]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl rfl))))))))))
        · obtain ⟨s, c₀, d, hs, -, -⟩ :=
            (hcInfo.1 (hout e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
          exact absurd (hspawn s c₀ e.ctx d hs).1 hc1

/-- The instruction table of `p_spawnjoin` under an elaboration pinning. -/
theorem sjInstrTable_spawnjoin {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SjInstrTable (M.code p_spawnjoin) := by
  intro pc i hi
  rw [pSpawnJoin_code_of hE] at hi
  exact pSpawnJoin_instr_cases pc i hi

/-- The entries of `p_spawnjoin` under an elaboration pinning. -/
theorem sjEntry_spawnjoin {M : CodeModel} (hE : M.elaborate = elaborateText) :
    (∀ c, c ≠ 1 → (M.code p_spawnjoin).entry c = 4) ∧ (M.code p_spawnjoin).entry 1 = 11 := by
  constructor
  · intro c hc
    rw [pSpawnJoin_code_of hE, pSpawnJoin_entry_all]
    simp only [hc, ↓reduceIte]
  · rw [pSpawnJoin_code_of hE, pSpawnJoin_entry_all]
    simp only [↓reduceIte]

/-- Every event of every B execution of `p_spawnjoin` has the classified form
    (`k3m1_spawnjoin_b_class`). -/
theorem k3m1_spawnjoin_b_class {M : CodeModel} (hE : M.elaborate = elaborateText) {h : Hw}
    (hcpu : h.cpuFaults = false) {x : Execution} (hx : M.execsB p_spawnjoin h x) :
    ∀ i e, x.event i = some e → SjBEventForm (fun _ => 0) e := by
  have hout : ∀ c, (M.decl p_spawnjoin).outside c = false := by
    intro c
    have hdecl : M.decl p_spawnjoin = Decl.ofText p_spawnjoin := rfl
    rw [hdecl]
    exact pSpawnJoin_declAt.1 c
  exact sj_b_class (sjInstrTable_spawnjoin hE) (sjEntry_spawnjoin hE).1 (sjEntry_spawnjoin hE).2
    hout (fun q => sj_labelOfText q) hcpu hx

end Gabbro.Core.Goal.M1
