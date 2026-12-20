module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Code
public import Core.Trusted.Proofs.K3.PG.FormsB
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  A concrete execution of machine B at `p_spawnjoin` in which the tick and touch
  of context `0`'s spawn instruction and the tick and touch of context `1`'s stop
  interleave (assignment K3-W6b, B leg): events `0` to `4` are context `0`'s
  `const`, its first send and their ticks and touches; at `5` context `0` spawns
  context `1`, at `6` context `1` ends, at `7` and `8` the two contexts tick, at
  `9` and `10` they touch. Under hardware with constant duration `1`, constant
  touch `0` and timing cell `0` this list is an `execsB` execution (proved in
  `CexSjThread`), so every prefix step from the empty prefix is a step of
  `implB`. The interleaving is the pattern `A1 B1 A2 B2 A3 B3` of two atoms.
-/

/-- The eleven events of the interleaving execution at `p_spawnjoin`. -/
def evsSjCex : List Ev :=
  [.tick 0 1 false, .touch 0 0 0, .send 0 ⟨1, 0, 1⟩ 0 false none, .tick 0 1 false,
   .touch 0 0 0, .spawn 0 1 0, .endCtx 1 0, .tick 0 1 false, .tick 1 1 false,
   .touch 0 0 0, .touch 1 0 0]

/-- The interleaving execution, built from its event list. -/
def xSjCex : Execution := Execution.ofList evsSjCex (domainsOfText p_spawnjoin)
  (durableOfText p_spawnjoin)

/-- Every event of the interleaving list is one of its eleven forms. -/
theorem evsSjCex_cases {i : Nat} {e : Ev} (h : evsSjCex[i]? = some e) :
    e = .tick 0 1 false ∨ e = .touch 0 0 0 ∨ e = .send 0 ⟨1, 0, 1⟩ 0 false none ∨
    e = .spawn 0 1 0 ∨ e = .endCtx 1 0 ∨ e = .tick 1 1 false ∨ e = .touch 1 0 0 := by
  have hm : e ∈ evsSjCex := List.mem_of_getElem? h
  simp only [evsSjCex, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

theorem evsSjCex_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} {shp : Nat} (hi : evsSjCex[i]? = some (.alloc c b s g o l k p du ly shp)) :
    False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsSjCex[i]? = some (.access hh e a d)) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_fault {i l v : Nat} (hi : evsSjCex[i]? = some (.fault l v)) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_crash {i : Nat} (hi : evsSjCex[i]? = some .crash) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_writeBack {i l : Nat} (hi : evsSjCex[i]? = some (.writeBack l)) :
    False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_drain {i l : Nat} (hi : evsSjCex[i]? = some (.drainDev l)) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evsSjCex[i]? = some (.devWrite hh e)) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_noise {i cell w : Nat} (hi : evsSjCex[i]? = some (.noise cell w)) :
    False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_preempt {i c c' shp : Nat} {hs : List Handle}
    (hi : evsSjCex[i]? = some (.preempt c c' hs shp)) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_lockWait {i c l : Nat} (hi : evsSjCex[i]? = some (.lockWait c l)) :
    False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_join {i c c' : Nat} (hi : evsSjCex[i]? = some (.join c c')) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_lockAcquire {i c l r : Nat}
    (hi : evsSjCex[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_recv {i c : Nat} {m : Message} (hi : evsSjCex[i]? = some (.recv c m)) :
    False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

theorem evsSjCex_no_switch {i c d shp : Nat} (hi : evsSjCex[i]? = some (.switchDomain c d shp)) :
    False := by
  have hc := evsSjCex_cases hi
  rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;>
    simp only [reduceCtorEq] at hcase

/-- The timing cell `0` stands at `0` before every index of the interleaving list:
    its touches all leave `0` and no other event sets a cell. -/
theorem sjCex_uarchAt_zero : ∀ j, xSjCex.uarchAt j 0 = 0 := by
  intro j
  have hstep : ∀ (w : Nat) (i : Nat), w = 0 →
      ((xSjCex.event i).bind Ev.setsCell).elim w (fun p => if p.1 = 0 then p.2 else w) = 0 := by
    intro w i hw
    subst hw
    cases hi : xSjCex.event i with
    | none => rfl
    | some e =>
      have hc := evsSjCex_cases hi
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  induction j with
  | zero => rfl
  | succ n ih =>
    have hfold : (List.range (n + 1)).foldl
        (fun w i => ((xSjCex.event i).bind Ev.setsCell).elim w
          (fun p => if p.1 = 0 then p.2 else w)) 0 = 0 := by
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hpre : (List.range n).foldl
          (fun w i => ((xSjCex.event i).bind Ev.setsCell).elim w
            (fun p => if p.1 = 0 then p.2 else w)) 0 = 0 := ih
      rw [hpre]
      exact hstep _ _ rfl
    exact hfold

/-- The runtime of the interleaving execution: no allocation, access, lock, join
    or crash occurs, so every runtime clause is vacuous as at `runtimeSpawn6`. -/
theorem sjCex_runtime : Runtime xSjCex := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      xSjCex.event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => evsSjCex_no_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      xSjCex.event k = some (.access hh e a d) → False :=
    fun hk => evsSjCex_no_access hk
  have hnoCrash : ∀ {k : Nat}, xSjCex.event k = some .crash → False :=
    fun hk => evsSjCex_no_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      xSjCex.event k = some (.lockWait c l) → False :=
    fun hk => evsSjCex_no_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      xSjCex.event k = some (.join c c') → False :=
    fun hk => evsSjCex_no_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      xSjCex.event k = some (.lockAcquire c l r) → False :=
    fun hk => evsSjCex_no_lockAcquire hk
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
theorem sjCex_domainAt_zero (i : Nat) : xSjCex.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · intro s d' shp _ hsw
    exact (evsSjCex_no_switch hsw).elim
  · intro s c0 d' hsp
    have hc := evsSjCex_cases hsp
    rcases hc with hcase | hcase | hcase | hcase | hcase | hcase | hcase <;> cases hcase
  · show domainsOfText p_spawnjoin 0 = 0
    simp only [pSpawnJoin_text.1, pSpawnJoinD, domainsOfText, List.foldl_cons, List.foldl_nil]

/-- Context `1` is in domain `0` at its end event: the spawn at index `5`
    happens-before it and is the last spawn of context `1` before it. -/
theorem sjCex_domainAt_one_end : xSjCex.DomainAt 1 6 0 := by
  refine Or.inr ⟨?_, Or.inl ⟨5, 0, rfl, ?_, ?_⟩⟩
  · intro s d' shp _ hsw
    exact (evsSjCex_no_switch hsw).elim
  · exact Hb.sw (Or.inr (Or.inr (Or.inl ⟨0, 1, 0, .endCtx 1 0, by omega, rfl, rfl, rfl, rfl⟩)))
  · intro t c1 d' _ hhb5 hhb6
    have h1 := (ofList_wellFormed_any (evs := evsSjCex) (dom := domainsOfText p_spawnjoin)
      (dur := durableOfText p_spawnjoin)).hbForward 5 t hhb5
    have h2 := (ofList_wellFormed_any (evs := evsSjCex) (dom := domainsOfText p_spawnjoin)
      (dur := durableOfText p_spawnjoin)).hbForward t 6 hhb6
    omega

theorem sjCex_eventsOf_zero :
    xSjCex.EventsOf 0 [(0, .tick 0 1 false), (1, .touch 0 0 0),
      (2, .send 0 ⟨1, 0, 1⟩ 0 false none), (3, .tick 0 1 false), (4, .touch 0 0 0),
      (5, .spawn 0 1 0), (7, .tick 0 1 false), (9, .touch 0 0 0)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSjCex[a]? = some ea →
      evsSjCex[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSjCex a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi11 : i < 11 := (List.getElem_of_getElem? hi).1
    interval_cases i
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_self
    · have he : e = .touch 0 0 0 := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have he : e = .send 0 ⟨1, 0, 1⟩ 0 false none := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))
    · have he : e = .touch 0 0 0 := Option.some.inj hi.symm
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
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · have he : e = .tick 1 1 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((1 : Nat) = 0)) hctx).elim
      · cases hcr
    · have he : e = .touch 0 0 0 := Option.some.inj hi.symm
      subst he
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      apply List.mem_cons_of_mem
      exact List.mem_cons_self
    · have he : e = .touch 1 0 0 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((1 : Nat) = 0)) hctx).elim
      · cases hcr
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

theorem sjCex_eventsOf_one :
    xSjCex.EventsOf 1 [(6, .endCtx 1 0), (8, .tick 1 1 false), (10, .touch 1 0 0)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSjCex[a]? = some ea →
      evsSjCex[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSjCex a b := by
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
    · have he : e = .touch 0 0 0 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .send 0 ⟨1, 0, 1⟩ 0 false none := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .touch 0 0 0 := Option.some.inj hi.symm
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
    · have he : e = .tick 0 1 false := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .tick 1 1 false := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · have he : e = .touch 0 0 0 := Option.some.inj hi.symm
      subst he
      rcases hdisj with ⟨hctx, -⟩ | hcr
      · exact ((by decide : ¬ ((0 : Nat) = 1)) hctx).elim
      · cases hcr
    · have he : e = .touch 1 0 0 := Option.some.inj hi.symm
      subst he
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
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
theorem sjCex_eventsOf_empty {c : Ctx} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    xSjCex.EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc := evsSjCex_cases hi
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hdisj with ⟨hctx, -⟩ | hcr <;>
    first
      | exact (hc0 hctx.symm).elim
      | exact (hc1 hctx.symm).elim
      | cases hcr

end Gabbro.Core.Goal.M1
