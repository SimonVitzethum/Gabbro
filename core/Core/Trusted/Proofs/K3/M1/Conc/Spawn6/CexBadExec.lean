module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Code
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Untimed
public import Core.Trusted.Proofs.K3.PG.FormsB
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  A concrete execution of machine B at `p_spawnjoin` in which context `1`'s
  touch stands before context `0`'s touch at the shared timing cell `0`
  (assignment K3-W6b r3): events `0` to `4` are context `0`'s `const`, its
  first send and their ticks and touches; at `5` context `0` spawns context
  `1`, at `6` context `1` ends, at `7` context `1` ticks, at `8` context `0`
  ticks, at `9` context `1` touches and at `10` context `0` touches. Under
  hardware whose duration at timing state `w` is `w + 1`, whose touch at `w`
  is `w + 1` and whose timing cell is constantly `0`, the tick durations are
  `1, 2, 3, 3` and the touch values `1, 2, 3, 4` in index order; this list is
  an `execsB` execution (proved in `CexBadThread`). Swapping the two touches
  at `9` and `10` does not give a continuation (proved in `CexBadSwap`).
-/

/-- The eleven events of the touch-order execution at `p_spawnjoin`. -/
def evsSjBad : List Ev :=
  [.tick 0 1 false, .touch 0 0 1, .send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 2 false,
   .touch 0 0 2, .spawn 0 1 0, .endCtx 1 0, .tick 1 3 false, .tick 0 3 false,
   .touch 1 0 3, .touch 0 0 4]

/-- The interleaving execution, built from its event list. -/
def xSjBad : Execution := Execution.ofList evsSjBad (domainsOfText p_spawnjoin)
  (durableOfText p_spawnjoin)

/-- Every event of the touch-order list is one of its eleven forms. -/
theorem evsSjBad_cases {i : Nat} {e : Ev} (h : evsSjBad[i]? = some e) :
    e = .tick 0 1 false ∨ e = .touch 0 0 1 ∨ e = .send 0 ⟨1, 0, 1⟩ 0 false none ∨
    e = .tick 0 2 false ∨ e = .touch 0 0 2 ∨ e = .spawn 0 1 0 ∨ e = .endCtx 1 0 ∨
    e = .tick 1 3 false ∨ e = .tick 0 3 false ∨ e = .touch 1 0 3 ∨
    e = .touch 0 0 4 := by
  have hm : e ∈ evsSjBad := List.mem_of_getElem? h
  simp only [evsSjBad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))

theorem evsSjBad_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} {shp : Nat} (hi : evsSjBad[i]? = some (.alloc c b s g o l k p du ly shp)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsSjBad[i]? = some (.access hh e a d)) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_fault {i l v : Nat} (hi : evsSjBad[i]? = some (.fault l v)) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_crash {i : Nat} (hi : evsSjBad[i]? = some .crash) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_writeBack {i l : Nat} (hi : evsSjBad[i]? = some (.writeBack l)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_drain {i l : Nat} (hi : evsSjBad[i]? = some (.drainDev l)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsSjBad[i]? = some (.devWrite hh e)) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_noise {i cell w : Nat} (hi : evsSjBad[i]? = some (.noise cell w)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_preempt {i c c' shp : Nat} {hs : List Handle}
    (hi : evsSjBad[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_lockWait {i c l : Nat} (hi : evsSjBad[i]? = some (.lockWait c l)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_join {i c c' : Nat} (hi : evsSjBad[i]? = some (.join c c')) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_lockAcquire {i c l r : Nat}
    (hi : evsSjBad[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_recv {i c : Nat} {m : Message} (hi : evsSjBad[i]? = some (.recv c m)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjBad_no_switch {i c d shp : Nat} (hi : evsSjBad[i]? = some (.switchDomain c d shp)) :
    False := by
  have hc := evsSjBad_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

/-- The timing state at cell `0` before index `j` of the touch-order execution
    is the fold of its first `j` events. -/
theorem sjBad_uarchAt_take (j : Nat) (hj : j ≤ 11) :
    xSjBad.uarchAt j 0 =
      (evsSjBad.take j).foldl
        (fun w e => e.setsCell.elim w (fun p => if p.1 = 0 then p.2 else w)) 0 :=
  swap_uarchAt_eq_take_fold (cell := 0) (l := evsSjBad) (fun i _ => rfl) j hj

/-- The timing state at cell `0` before each index of the touch-order list:
    `0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 4` at indices `0` to `11`. -/
theorem sjBad_uarchAt_values (j : Nat) (hj : j ≤ 11) :
    xSjBad.uarchAt j 0 = ([0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 4] : List Nat).getD j 0 := by
  rw [sjBad_uarchAt_take j hj]
  interval_cases j <;> rfl

/-- The runtime of the interleaving execution: no allocation, access, lock, join
    or crash occurs, so every runtime clause is vacuous as at `runtimeSpawn6`. -/
theorem sjBad_runtime : Runtime xSjBad := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      xSjBad.event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => evsSjBad_no_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      xSjBad.event k = some (.access hh e a d) → False :=
    fun hk => evsSjBad_no_access hk
  have hnoCrash : ∀ {k : Nat}, xSjBad.event k = some .crash → False :=
    fun hk => evsSjBad_no_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      xSjBad.event k = some (.lockWait c l) → False :=
    fun hk => evsSjBad_no_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      xSjBad.event k = some (.join c c') → False :=
    fun hk => evsSjBad_no_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      xSjBad.event k = some (.lockAcquire c l r) → False :=
    fun hk => evsSjBad_no_lockAcquire hk
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, _, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, _, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ _ ha _ =>
      (hnoAlloc ha).elim,
    ?_, fun j hh e a d w hj => (hnoAcc hj).elim,
    fun i j c c' l r r' hi => (hnoAcq hi).elim,
    fun j hh e a d hj => (hnoAcc hj).elim,
    fun k i hk => (hnoCrash hk).elim,
    fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun i j hi _ h => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun j hh e a d w v hj => (hnoAcc hj).elim⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
  intro j hh e a d i hj
  exact (hnoAcc hj).elim

/-- Context `0` is in domain `0` at every index of the interleaving execution: no
    domain switch stands in the list and no spawn of context `0` does. -/
theorem sjBad_domainAt_zero (i : Nat) : xSjBad.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · intro s d' shp _ hsw
    exact (evsSjBad_no_switch hsw).elim
  · intro s c0 d' hsp
    have hc := evsSjBad_cases hsp
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase | hcase <;> cases hcase
  · show domainsOfText p_spawnjoin 0 = 0
    simp only [pSpawnJoin_text.1, pSpawnJoinD, domainsOfText, List.foldl_cons, List.foldl_nil]

/-- Context `1` is in domain `0` at its end event: the spawn at index `5`
    happens-before it and is the last spawn of context `1` before it. -/
theorem sjBad_domainAt_one_end : xSjBad.DomainAt 1 6 0 := by
  refine Or.inr ⟨?_, Or.inl ⟨5, 0, rfl, ?_, ?_⟩⟩
  · intro s d' shp _ hsw
    exact (evsSjBad_no_switch hsw).elim
  · exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, .endCtx 1 0, by omega, rfl, rfl, rfl, rfl⟩)))
  · intro t c1 d' _ hhb5 hhb6
    have h1 := (ofList_wellFormed_any (evs := evsSjBad) (dom := domainsOfText p_spawnjoin)
      (dur := durableOfText p_spawnjoin)).hbForward 5 t hhb5
    have h2 := (ofList_wellFormed_any (evs := evsSjBad) (dom := domainsOfText p_spawnjoin)
      (dur := durableOfText p_spawnjoin)).hbForward t 6 hhb6
    omega

theorem sjBad_eventsOf_zero :
    xSjBad.EventsOf 0 [(0, .tick 0 1 false), (1, .touch 0 0 1),
      (2, .send 0 ⟨1, 0, 1⟩ 0 false none), (3, .tick 0 2 false), (4, .touch 0 0 2),
      (5, .spawn 0 1 0), (8, .tick 0 3 false), (10, .touch 0 0 4)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSjBad[a]? = some ea →
      evsSjBad[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSjBad a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi11 : i < 11 := (List.getElem_of_getElem? hi).1
    interval_cases i
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_self
    · have he : e = .touch 0 0 1 := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have he : e = .send 0 ⟨1, 0, 1⟩ 0 false none := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have he : e = .tick 0 2 false := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))
    · have he : e = .touch 0 0 2 := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · have he : e = .spawn 0 1 0 := Option.some.inj hi.symm
      subst he
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · have he : e = .endCtx 1 0 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((1 : Nat) = 0)) hctx).elim
      · cases hcr
    · have he : e = .tick 1 3 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((1 : Nat) = 0)) hctx).elim
      · cases hcr
    · have he : e = .tick 0 3 false := Option.some.inj hi.symm
      subst he
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · have he : e = .touch 1 0 3 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((1 : Nat) = 0)) hctx).elim
      · cases hcr
    · have he : e = .touch 0 0 4 := Option.some.inj hi.symm
      subst he
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_cons_self
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact hpo (by omega) rfl rfl rfl rfl rfl
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;>
            exact hpo (by omega) rfl rfl rfl rfl rfl
        · apply List.Pairwise.cons
          · intro p hp
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
          · apply List.Pairwise.cons
            · intro p hp
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
            · apply List.Pairwise.cons
              · intro p hp
                simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
              · apply List.Pairwise.cons
                · intro p hp
                  simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
                  subst hp
                  exact hpo (by omega) rfl rfl rfl rfl rfl
                · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil)
                    List.Pairwise.nil

theorem sjBad_eventsOf_one :
    xSjBad.EventsOf 1 [(6, .endCtx 1 0), (7, .tick 1 3 false), (9, .touch 1 0 3)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSjBad[a]? = some ea →
      evsSjBad[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSjBad a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi11 : i < 11 := (List.getElem_of_getElem? hi).1
    interval_cases i
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .touch 0 0 1 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .send 0 ⟨1, 0, 1⟩ 0 false none := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .tick 0 2 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .touch 0 0 2 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .spawn 0 1 0 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .endCtx 1 0 := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_self
    · have he : e = .tick 1 3 false := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have he : e = .tick 0 3 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .touch 1 0 3 := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have he : e = .touch 0 0 4 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- A context other than `0` and `1` has no events in the interleaving list. -/
theorem sjBad_eventsOf_empty {c : Ctx} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    xSjBad.EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc := evsSjBad_cases hi
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdisj with ⟨hctx, -⟩ | hcr <;>
    first
      | exact (hc0 hctx.symm).elim
      | exact (hc1 hctx.symm).elim
      | cases hcr

end Gabbro.Core.Goal.M1
