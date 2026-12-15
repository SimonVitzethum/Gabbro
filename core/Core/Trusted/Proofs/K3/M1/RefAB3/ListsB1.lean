module

public import Core.Trusted.Proofs.K3.M1.RefAB2.ListsA21
public import Core.Trusted.Proofs.K3.PG.FormsB
public import Core.Trusted.Proofs.K3.B.NoiseExec
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  B-side refuters (NV:230), infrastructure: an execution of B built from a
  three-event list (one instruction, its tick and its touch) or the doubled
  ask execution, assembled into `execsB` from its thread, followed by the
  `AskOnce` refutation on the ask-twice text `r8` and the `SpawnsConfined`
  refutation on the spawn-`0` text `r6`.
-/

/-- The `ask` event of the ask refuter at question `0`. -/
def askEv8 : Ev := .ask 0 0

/-- The spawn event of the spawn refuter: context `0` spawns context `0`. -/
def spawnEv6 : Ev := .spawn 0 0 0

/-- The events of the two asks of `r8`, each with tick and touch. -/
def evsAsk8 : List Ev := [askEv8, tickEvN, touchEvN, askEv8, tickEvN, touchEvN]

/-- The execution of the two asks of `r8`. -/
def xAsk8 : Execution := Execution.ofList evsAsk8 (fun _ => 0) (durableOfText r8)

/-- The events of the spawn of `r6`, with tick and touch. -/
def evsSpawn6 : List Ev := [spawnEv6, tickEvN, touchEvN]

/-- The execution of the spawn of `r6`. -/
def xSpawn6 : Execution := Execution.ofList evsSpawn6 (fun _ => 0) (durableOfText r6)

/-- Every event of the ask list is one of its three events. -/
theorem evsAsk8_cases {i : Nat} {e : Ev} (h : evsAsk8[i]? = some e) :
    e = askEv8 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsAsk8 := List.mem_of_getElem? h
  simp only [evsAsk8, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- Every event of the spawn list is one of its three events. -/
theorem evsSpawn6_cases {i : Nat} {e : Ev} (h : evsSpawn6[i]? = some e) :
    e = spawnEv6 ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsSpawn6 := List.mem_of_getElem? h
  simp only [evsSpawn6, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

/-- No allocation stands in the ask list. -/
theorem evsAsk8_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} (hi : evsAsk8[i]? = some (.alloc c b s g o l k p du ly)) :
    False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the ask list. -/
theorem evsAsk8_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsAsk8[i]? = some (.access hh e a d)) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the ask list. -/
theorem evsAsk8_no_fault {i l v : Nat} (hi : evsAsk8[i]? = some (.fault l v)) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the ask list. -/
theorem evsAsk8_no_crash {i : Nat} (hi : evsAsk8[i]? = some .crash) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the ask list. -/
theorem evsAsk8_no_writeBack {i l : Nat} (hi : evsAsk8[i]? = some (.writeBack l)) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the ask list. -/
theorem evsAsk8_no_noise {i cell w : Nat} (hi : evsAsk8[i]? = some (.noise cell w)) :
    False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the ask list. -/
theorem evsAsk8_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsAsk8[i]? = some (.preempt c c' hs)) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the ask list. -/
theorem evsAsk8_no_lockWait {i c l : Nat} (hi : evsAsk8[i]? = some (.lockWait c l)) :
    False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the ask list. -/
theorem evsAsk8_no_join {i c c' : Nat} (hi : evsAsk8[i]? = some (.join c c')) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the ask list. -/
theorem evsAsk8_no_lockAcquire {i c l r : Nat}
    (hi : evsAsk8[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the ask list. -/
theorem evsAsk8_no_recv {i c : Nat} {m : Message} (hi : evsAsk8[i]? = some (.recv c m)) :
    False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No domain switch stands in the ask list. -/
theorem evsAsk8_no_switch {i c d : Nat} (hi : evsAsk8[i]? = some (.switchDomain c d)) :
    False := by
  have hc := evsAsk8_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No allocation stands in the spawn list. -/
theorem evsSpawn6_no_alloc {i : Nat} {c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} (hi : evsSpawn6[i]? = some (.alloc c b s g o l k p du ly)) :
    False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No access stands in the spawn list. -/
theorem evsSpawn6_no_access {i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsSpawn6[i]? = some (.access hh e a d)) : False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the spawn list. -/
theorem evsSpawn6_no_fault {i l v : Nat} (hi : evsSpawn6[i]? = some (.fault l v)) : False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the spawn list. -/
theorem evsSpawn6_no_crash {i : Nat} (hi : evsSpawn6[i]? = some .crash) : False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the spawn list. -/
theorem evsSpawn6_no_writeBack {i l : Nat} (hi : evsSpawn6[i]? = some (.writeBack l)) :
    False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No noise stands in the spawn list. -/
theorem evsSpawn6_no_noise {i cell w : Nat} (hi : evsSpawn6[i]? = some (.noise cell w)) :
    False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the spawn list. -/
theorem evsSpawn6_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsSpawn6[i]? = some (.preempt c c' hs)) : False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the spawn list. -/
theorem evsSpawn6_no_lockWait {i c l : Nat} (hi : evsSpawn6[i]? = some (.lockWait c l)) :
    False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No join stands in the spawn list. -/
theorem evsSpawn6_no_join {i c c' : Nat} (hi : evsSpawn6[i]? = some (.join c c')) : False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No lock acquire stands in the spawn list. -/
theorem evsSpawn6_no_lockAcquire {i c l r : Nat}
    (hi : evsSpawn6[i]? = some (.lockAcquire c l r)) : False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No receive stands in the spawn list. -/
theorem evsSpawn6_no_recv {i c : Nat} {m : Message} (hi : evsSpawn6[i]? = some (.recv c m)) :
    False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- No domain switch stands in the spawn list. -/
theorem evsSpawn6_no_switch {i c d : Nat} (hi : evsSpawn6[i]? = some (.switchDomain c d)) :
    False := by
  have hc := evsSpawn6_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [spawnEv6, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- The runtime of the ask execution: no allocation, access, lock, join or crash
    occurs, so every runtime clause is vacuous except the crashes, which the
    canonical handoff edges order. -/
theorem runtimeAsk8 : Runtime xAsk8 := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      xAsk8.event k = some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => evsAsk8_no_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      xAsk8.event k = some (.access hh e a d) → False :=
    fun hk => evsAsk8_no_access hk
  have hnoCrash : ∀ {k : Nat}, xAsk8.event k = some .crash → False :=
    fun hk => evsAsk8_no_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      xAsk8.event k = some (.lockWait c l) → False :=
    fun hk => evsAsk8_no_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      xAsk8.event k = some (.join c c') → False :=
    fun hk => evsAsk8_no_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      xAsk8.event k = some (.lockAcquire c l r) → False :=
    fun hk => evsAsk8_no_lockAcquire hk
  have hwf := ofList_wellFormed_any (evs := evsAsk8) (dom := fun _ => 0)
    (dur := durableOfText r8)
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ ha _ =>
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

/-- The runtime of the spawn execution, by the same vacuity. -/
theorem runtimeSpawn6 : Runtime xSpawn6 := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      xSpawn6.event k = some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => evsSpawn6_no_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      xSpawn6.event k = some (.access hh e a d) → False :=
    fun hk => evsSpawn6_no_access hk
  have hnoCrash : ∀ {k : Nat}, xSpawn6.event k = some .crash → False :=
    fun hk => evsSpawn6_no_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      xSpawn6.event k = some (.lockWait c l) → False :=
    fun hk => evsSpawn6_no_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      xSpawn6.event k = some (.join c c') → False :=
    fun hk => evsSpawn6_no_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      xSpawn6.event k = some (.lockAcquire c l r) → False :=
    fun hk => evsSpawn6_no_lockAcquire hk
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ ha _ =>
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

/-- Context `0` is in domain `0` at every index of the ask execution. -/
theorem domainAtAsk8 (i : Nat) : xAsk8.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (evsAsk8_no_switch hsw).elim
  · intro s c0 d' hsp
    have hc := evsAsk8_cases hsp
    rcases hc with hcase | hcase | hcase <;>
      simp only [askEv8, tickEvN, touchEvN, reduceCtorEq] at hcase

/-- Context `0` is in domain `0` at every index of the spawn execution. -/
theorem domainAtSpawn6_zero : xSpawn6.DomainAt 0 0 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (evsSpawn6_no_switch hsw).elim
  · intro s c0 d' hsp hhb
    have hlt := (ofList_wellFormed_any (evs := evsSpawn6) (dom := fun _ => 0)
      (dur := durableOfText r6)).hbForward s 0 hhb
    omega

/-- The events of context `0` in the ask execution are its six events. -/
theorem eventsOfAsk8_zero :
    xAsk8.EventsOf 0 [(0, askEv8), (1, tickEvN), (2, touchEvN), (3, askEv8), (4, tickEvN),
      (5, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsAsk8[a]? = some ea →
      evsAsk8[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xAsk8 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi6 : i < 6 := (List.getElem_of_getElem? hi).1
    have hc := evsAsk8_cases hi
    rcases hc with rfl | rfl | rfl <;> interval_cases i <;>
      first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        | (rw [show xAsk8.event 0 = some askEv8 from rfl] at hi; cases hi)
        | (rw [show xAsk8.event 1 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xAsk8.event 2 = some touchEvN from rfl] at hi; cases hi)
        | (rw [show xAsk8.event 3 = some askEv8 from rfl] at hi; cases hi)
        | (rw [show xAsk8.event 4 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xAsk8.event 5 = some touchEvN from rfl] at hi; cases hi)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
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
            · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- The events of context `0` in the spawn execution are its three events. -/
theorem eventsOfSpawn6_zero :
    xSpawn6.EventsOf 0 [(0, spawnEv6), (1, tickEvN), (2, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSpawn6[a]? = some ea →
      evsSpawn6[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSpawn6 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evsSpawn6_cases hi
    rcases hc with rfl | rfl | rfl <;> interval_cases i <;>
      first
        | exact List.mem_cons_self
        | exact List.mem_cons_of_mem _ List.mem_cons_self
        | exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        | (rw [show xSpawn6.event 0 = some spawnEv6 from rfl] at hi; cases hi)
        | (rw [show xSpawn6.event 1 = some tickEvN from rfl] at hi; cases hi)
        | (rw [show xSpawn6.event 2 = some touchEvN from rfl] at hi; cases hi)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- A positive context has no events in a list whose events all lie in
    context `0` and none of which is a crash. -/
theorem eventsOf_empty_of_ctx0 {evs : List Ev} {dom : Ctx → Nat} {dur : Option (Nat × Nat)}
    {c : Ctx} (hc : c ≠ 0)
    (hctx0 : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e.ctx = 0)
    (hnoCrash : ∀ (i : Nat), evs[i]? ≠ some (.crash : Ev)) :
    (Execution.ofList evs dom dur).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  rcases hdisj with ⟨hctx, -⟩ | hcr
  · exact absurd (hctx.symm.trans (hctx0 i e hi)) hc
  · exact (hnoCrash i (hcr ▸ hi)).elim

/-- The thread of context `0` for the spawn of `r6`: the spawn, its tick and
    its touch. -/
theorem threadSpawn6 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xSpawn6 (M.code r6) hw 0 (TCtl.init (M.code r6) 0)
      [(0, spawnEv6), (1, tickEvN), (2, touchEvN)] := by
  have hcode : M.code r6 = elaborateText r6 :=
    code_eq_elaborate hE (devices_printNil r6_textOk r6_ne)
  have hpc : (TCtl.init (M.code r6) 0).pc = 0 := by
    show (M.code r6).entry 0 = 0
    rw [hcode]
    exact entry_printTextOf_default (fun d hd => absurd hd List.not_mem_nil)
      r6_textOk r6_ne 0 (by rfl)
  have hinstr : (M.code r6).instr (TCtl.init (M.code r6) 0).pc = some (.spawn 0 0) := by
    rw [hpc, hcode]
    have h0 := elaborateText_printTextOf_instr r6_textOk r6_ne (i := 0)
      (s := .spawn (.num 0) 0) (by simp only [r6S, List.getElem?_cons_zero])
    simpa only [r6, elaborateStmt, elaborateOperand, List.length_nil] using h0
  have hemits : Emits xSpawn6 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt)
      (.spawn 0 0) spawnEv6
      (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next) :=
    Emits.spawn 0 0
  have hrest : Thread xSpawn6 (M.code r6) hw 0
      { ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next with
        owed := some ⟨.spawn 0 0,
          (TCtl.init (M.code r6) 0).view (.spawn 0 0),
          (TCtl.init (M.code r6) 0).touchOf
            (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
            (.spawn 0 0), hw.timingCell 0, 0, false⟩ }
      [(1, tickEvN), (2, touchEvN)] := by
    have hu : xSpawn6.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xSpawn6 (M.code r6) hw 0
        { ((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next with
          owed := some ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, true⟩ }
        [(2, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xSpawn6.uarchAt 2 (hw.timingCell 0)) (.spawn 0 0)
            ((TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xSpawn6 (M.code r6) hw 0 _ ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, true⟩
        2 [] rfl rfl (Thread.done _)
    rw [show tickEvN = .tick 0 (hw.dur (.spawn 0 0) 0
        ((TCtl.init (M.code r6) 0).view (.spawn 0 0))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick xSpawn6 (M.code r6) hw 0 _ ⟨.spawn 0 0,
            (TCtl.init (M.code r6) 0).view (.spawn 0 0),
            (TCtl.init (M.code r6) 0).touchOf
              (((TCtl.init (M.code r6) 0).atJoin (M.code r6).joinAt).next)
              (.spawn 0 0), hw.timingCell 0, 0, false⟩
        1 [(2, touchEvN)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits domainAtSpawn6_zero hrest

end Gabbro.Core.Goal.M1.RefAB3
