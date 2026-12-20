module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn6.CexSjThread
public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.Common
public import Core.Trusted.Proofs.K3.Model

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The interleaving execution at `p_spawnjoin` is an execution of B
  (assignment K3-W6b): the two threads and their event lists, the spawn
  happens-before for context `1`, and every other clause vacuous or by the
  thread derivations. At the end, a hardware choice satisfying the rows of
  `p_spawnjoin` is exhibited, at which the interleaving path is a path of
  `implB` from the empty prefix.
-/

/-- The interleaving execution is an execution of B at `p_spawnjoin`. -/
theorem sjCex_execsB {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (hmca : hw.mca = false) (hout : ∀ c, (M.decl p_spawnjoin).outside c = false) :
    M.execsB p_spawnjoin hw xSjCex := by
  have hpre0 : ∀ j c₀ hs shp, xSjCex.event j = some (.preempt c₀ 0 hs shp) →
      ∀ p ∈ ([(0, .tick 0 1 false), (1, .touch 0 0 0), (2, .send 0 ⟨1, 0, 1⟩ 0 false none),
        (3, .tick 0 1 false), (4, .touch 0 0 0), (5, .spawn 0 1 0),
        (7, .tick 0 1 false), (9, .touch 0 0 0)] : List (Nat × Ev)), j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨
        ∃ k, j < k ∧ k < p.1 ∧ xSjCex.event k = some .crash :=
    fun j c₀ hs shp hj => (evsSjCex_no_preempt hj).elim
  have hpre20 : ∀ j c₀ hs shp, xSjCex.event j = some (.preempt c₀ 0 hs shp) →
      ∀ p ∈ ([(0, .tick 0 1 false), (1, .touch 0 0 0), (2, .send 0 ⟨1, 0, 1⟩ 0 false none),
        (3, .tick 0 1 false), (4, .touch 0 0 0), (5, .spawn 0 1 0),
        (7, .tick 0 1 false), (9, .touch 0 0 0)] : List (Nat × Ev)), p.1 < j →
      (∀ q ∈ ([(0, .tick 0 1 false), (1, .touch 0 0 0), (2, .send 0 ⟨1, 0, 1⟩ 0 false none),
        (3, .tick 0 1 false), (4, .touch 0 0 0), (5, .spawn 0 1 0),
        (7, .tick 0 1 false), (9, .touch 0 0 0)] : List (Nat × Ev)), p.1 < q.1 → q.1 < j →
        ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs shp hj => (evsSjCex_no_preempt hj).elim
  have hpre1 : ∀ j c₀ hs shp, xSjCex.event j = some (.preempt c₀ 1 hs shp) →
      ∀ p ∈ ([(6, .endCtx 1 0), (8, .tick 1 1 false), (10, .touch 1 0 0)] : List (Nat × Ev)), j < p.1 →
      (∃ m, p.2 = .recv 1 m) ∨ p.2 = .crash ∨
        ∃ k, j < k ∧ k < p.1 ∧ xSjCex.event k = some .crash :=
    fun j c₀ hs shp hj => (evsSjCex_no_preempt hj).elim
  have hpre21 : ∀ j c₀ hs shp, xSjCex.event j = some (.preempt c₀ 1 hs shp) →
      ∀ p ∈ ([(6, .endCtx 1 0), (8, .tick 1 1 false), (10, .touch 1 0 0)] : List (Nat × Ev)), p.1 < j →
      (∀ q ∈ ([(6, .endCtx 1 0), (8, .tick 1 1 false), (10, .touch 1 0 0)] : List (Nat × Ev)),
        p.1 < q.1 → q.1 < j →
        ∃ m, q.2 = .recv 1 m) →
      (∃ m, p.2 = .recv 1 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 1 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 1 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 1 pc r v h :=
    fun j c₀ hs shp hj => (evsSjCex_no_preempt hj).elim
  have hspawn1 : ∀ p ∈ ([(6, .endCtx 1 0), (8, .tick 1 1 false), (10, .touch 1 0 0)] : List (Nat × Ev)),
      p.2 ≠ .crash → ∃ s c₀ d, xSjCex.event s = some (.spawn c₀ 1 d) ∧ Hb xSjCex s p.1 ∧
        ¬ xSjCex.CrashBetween s p.1 := by
    intro p hp _
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · refine ⟨5, 0, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, .endCtx 1 0, by omega, rfl,
        rfl, rfl, rfl⟩))), fun hcr => ?_⟩
      obtain ⟨k, hk, -, -⟩ := hcr
      exact (evsSjCex_no_crash hk).elim
    · refine ⟨5, 0, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, .tick 1 1 false, by omega,
        rfl, rfl, rfl, rfl⟩))), fun hcr => ?_⟩
      obtain ⟨k, hk, -, -⟩ := hcr
      exact (evsSjCex_no_crash hk).elim
    · refine ⟨5, 0, 0, rfl, Hb.sw (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, .touch 1 0 0, by omega,
        rfl, rfl, rfl, rfl⟩))), fun hcr => ?_⟩
      obtain ⟨k, hk, -, -⟩ := hcr
      exact (evsSjCex_no_crash hk).elim
  refine ⟨⟨ofList_wellFormed_any, rfl, sjCex_runtime,
    fun i l v hi => (evsSjCex_no_fault hi).elim,
    fun i hi => (evsSjCex_no_crash hi).elim,
    fun hm => absurd hm (by rw [hmca]; exact Bool.false_ne_true),
    fun i cell w hi => (evsSjCex_no_noise hi).elim,
    fun i l hi => (evsSjCex_no_writeBack hi).elim,
    fun i l hi => (evsSjCex_no_drain hi).elim,
    fun i hh e hi => (evsSjCex_no_devWrite hi).elim, ?_, rfl⟩,
    rfl, fun i c m hi => (evsSjCex_no_recv hi).elim,
    fun i hh e a d hi => (evsSjCex_no_access hi).elim,
    fun i l v hi => (evsSjCex_no_fault hi).elim,
    fun i c base size gen owner label kind purpose du ly shp hi =>
      (evsSjCex_no_alloc hi).elim⟩
  · intro c
    by_cases hc0 : c = 0
    · subst hc0
      exact ⟨[(0, .tick 0 1 false), (1, .touch 0 0 0), (2, .send 0 ⟨1, 0, 1⟩ 0 false none),
          (3, .tick 0 1 false), (4, .touch 0 0 0), (5, .spawn 0 1 0),
          (7, .tick 0 1 false), (9, .touch 0 0 0)], sjCex_eventsOf_zero,
        fun _ => ⟨sjCex_thread0 hE hdur htouch tcell, fun hne => absurd rfl hne, hpre0, hpre20⟩,
        fun ht => absurd ht (by rw [hout 0]; exact Bool.false_ne_true)⟩
    · by_cases hc1 : c = 1
      · subst hc1
        exact ⟨[(6, .endCtx 1 0), (8, .tick 1 1 false), (10, .touch 1 0 0)], sjCex_eventsOf_one,
          fun _ => ⟨sjCex_thread1 hE hdur htouch (fun d _ => tcell d), fun _ => hspawn1, hpre1, hpre21⟩,
          fun ht => absurd ht (by rw [hout 1]; exact Bool.false_ne_true)⟩
      · have hpreC : ∀ j c₀ hs shp, xSjCex.event j = some (.preempt c₀ c hs shp) →
            ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
            (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
              ∃ k, j < k ∧ k < p.1 ∧ xSjCex.event k = some .crash :=
          fun j c₀ hs shp hj => (evsSjCex_no_preempt hj).elim
        have hpreC2 : ∀ j c₀ hs shp, xSjCex.event j = some (.preempt c₀ c hs shp) →
            ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
            (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
            (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
              (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
              ∃ pc r v h, p.2 = .glitch c pc r v h :=
          fun j c₀ hs shp hj => (evsSjCex_no_preempt hj).elim
        exact ⟨[], sjCex_eventsOf_empty hc0 hc1,
          fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
          fun ht => absurd ht (by rw [hout c]; exact Bool.false_ne_true)⟩

/-- At the exhibited hardware choice the interleaving execution is an execution
    of B at `p_spawnjoin` under the model `M0`, the rows of the program hold,
    and the hardware is fault-free. -/
theorem sjCex_witness :
    ∃ (M : CodeModel) (h : Hw), M.elaborate = elaborateText ∧ M.rowsHold p_spawnjoin h ∧
      M.execsB p_spawnjoin { h with isolated := fun _ => false, wall := h.wall } xSjCex ∧
      h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hplat, hfault, hcpu, -, hblind, -, -, -, -, -, -, hdur, htouch, -, htcell,
    -, hmca, hholds⟩ := refHwExists
  have hE0 : M0.elaborate = elaborateText := rfl
  have hrows : M0.rowsHold p_spawnjoin h := by
    apply rowsHold_of _ hplat
    · rw [pSpawnJoin_text.2.2.1, hblind]
      exact blind_osZero.symm
    · intro i hi
      rw [pSpawnJoin_rowsOf hE0] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hcpu
      · exact hfault
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  refine ⟨M0, h, hE0, hrows, ?_, hfault, hcpu⟩
  apply sjCex_execsB hE0
  · intro ins w v
    show h.dur ins w v = 1
    rw [hdur]
  · intro w ins t
    show h.touch w ins t = 0
    rw [htouch]
  · intro d
    show h.timingCell d = 0
    rw [htcell]
  · exact hmca
  · intro c
    show (Decl.ofText p_spawnjoin).outside c = false
    exact pSpawnJoin_declAt.1 c

end Gabbro.Core.Goal.M1
