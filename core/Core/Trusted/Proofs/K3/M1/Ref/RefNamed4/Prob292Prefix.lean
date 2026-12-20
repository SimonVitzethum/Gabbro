module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed2.Prob290Text
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The prefix executions of the loop texts over B (NV:292, kinds `0` to `2`):
  the execution whose events alternate tick and touch of context `0`, reading
  no answer and synchronising never.
-/

/-- The `i`-th event of the loop: a tick at even indices, a touch at odd ones. -/
def loopEv (i : Nat) : Ev := if i % 2 = 0 then .tick 0 1 false else .touch 0 0 0

/-- The first `n` loop events. -/
def loopEvs (n : Nat) : List Ev := (List.range n).map loopEv

/-- The prefix execution of length `n`. -/
def prefixExec (n : Nat) : Execution := Execution.ofList (loopEvs n) (fun _ => 0) none

/-- The event pairs of the loop execution from index `b`, of length `m`. -/
def suffixPairs (b m : Nat) : List (Nat × Ev) :=
  (List.range' b m).map (fun i => (i, loopEv i))

/-- The event pairs of context `0` in the prefix execution of length `n`. -/
def loopPairs (n : Nat) : List (Nat × Ev) := suffixPairs 0 n

theorem loopPairs_length (n : Nat) : (loopPairs n).length = n := by
  simp only [loopPairs, suffixPairs, List.length_map, List.length_range']

theorem loopEv_cases (i : Nat) :
    loopEv i = .tick 0 1 false ∨ loopEv i = .touch 0 0 0 := by
  unfold loopEv
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem prefixExec_event {n i : Nat} (hi : i < n) :
    (prefixExec n).event i = some (loopEv i) := by
  simp only [prefixExec, loopEvs, Execution.ofList, List.getElem?_map,
    List.getElem?_range, hi, ↓reduceIte, Option.map_some]

theorem loopEvs_cases {n i : Nat} {e : Ev} (h : (loopEvs n)[i]? = some e) :
    e = .tick 0 1 false ∨ e = .touch 0 0 0 := by
  have hi : i < n := by
    simpa only [loopEvs, List.length_map, List.length_range] using
      (List.getElem_of_getElem? h).1
  have he : e = loopEv i := by
    have h2 : (loopEvs n)[i]? = some (loopEv i) := by
      simp only [loopEvs, List.getElem?_map, List.getElem?_range, hi, ↓reduceIte,
        Option.map_some]
    rw [h2] at h
    exact Option.some_inj.mp h.symm
  rw [he]
  exact loopEv_cases i

theorem noLoop_alloc {n i c b s g o l p du shp : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : (loopEvs n)[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_crash {n i : Nat} (hi : (loopEvs n)[i]? = some .crash) : False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_fault {n i l v : Nat} (hi : (loopEvs n)[i]? = some (.fault l v)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_noise {n i cell w : Nat} (hi : (loopEvs n)[i]? = some (.noise cell w)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_writeBack {n i l : Nat} (hi : (loopEvs n)[i]? = some (.writeBack l)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_drainDev {n i l : Nat} (hi : (loopEvs n)[i]? = some (.drainDev l)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_devWrite {n i : Nat} {hh : Handle} {e : Event}
    (hi : (loopEvs n)[i]? = some (.devWrite hh e)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_lockWait {n i c l : Nat} (hi : (loopEvs n)[i]? = some (.lockWait c l)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_lockAcquire {n i c l r : Nat}
    (hi : (loopEvs n)[i]? = some (.lockAcquire c l r)) : False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_join {n i c c' : Nat} (hi : (loopEvs n)[i]? = some (.join c c')) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_spawn {n i c c' d : Nat} (hi : (loopEvs n)[i]? = some (.spawn c c' d)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_preempt {n i c c' : Nat} {hs : List Handle}
    (hi : (loopEvs n)[i]? = some (.preempt c c' hs)) : False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_switch {n i c d : Nat} (hi : (loopEvs n)[i]? = some (.switchDomain c d)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_access {n i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : (loopEvs n)[i]? = some (.access h e a d)) : False := by
  have hc := loopEvs_cases hi
  rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase

theorem noLoop_recv {n i c : Nat} {m : Message}
    (hi : (loopEvs n)[i]? = some (.recv c m)) : False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

theorem noLoop_require {n i c p : Nat} (hi : (loopEvs n)[i]? = some (.require c p)) :
    False := by
  have hc := loopEvs_cases hi
  rcases hc with h | h <;> simp only [reduceCtorEq] at h

/-- No event of a prefix execution synchronises. -/
theorem noLoop_sw (n : Nat) : ∀ i j, ¬ Sw (prefixExec n) i j := by
  intro i j hsw
  have hnoA : ∀ {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (prefixExec n).event k = some (.access h e a d) → False :=
    fun hk => noLoop_access hk
  have hnoC : ∀ {k : Nat}, (prefixExec n).event k = some .crash → False :=
    fun hk => noLoop_crash hk
  rcases hsw with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨-, hh⟩ := h
    rcases hh with h | h | h | h | h | h | h | h | h
    · obtain ⟨c, c', l, r, hi, -⟩ := h
      have hc := loopEvs_cases hi
      rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨c, c', p, hi, hj⟩ := h
      exact noLoop_require hj
    · obtain ⟨c, d, hh, a, shp, e, hi, -⟩ := h
      have hc := loopEvs_cases hi
      rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨⟨e, hi⟩, hj⟩ := h
      exact hnoC hj
    · obtain ⟨c, d, hh, shp, e, hi, -⟩ := h
      have hc := loopEvs_cases hi
      rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨c, hh, d, sz, a, shp, c2, b, s2, g, o, l, k, p2, du, ly, -, -, -, shp2, hj, -, -⟩ := h
      exact noLoop_alloc hj
    · obtain ⟨c, q, m, hi, -⟩ := h
      have hc := loopEvs_cases hi
      rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
    · obtain ⟨hi, ⟨e, hj⟩⟩ := h
      exact hnoC hi
    · obtain ⟨c, c', l, hi, -⟩ := h
      exact noLoop_lockWait hi
  · obtain ⟨c, c', d, e, -, hi, -⟩ := h
    exact noLoop_spawn hi
  · obtain ⟨c, c', -, hj, -⟩ := h
    exact noLoop_join hj
  · obtain ⟨-, hor⟩ := h
    rcases hor with hor | hor
    · obtain ⟨c, c', hs, e, hj, -⟩ := hor
      exact noLoop_preempt hj
    · obtain ⟨c, c', hs, c'', hj, -⟩ := hor
      exact noLoop_preempt hj
  · obtain ⟨hh, e, a, d, c, h2, hi, hj, -, -, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨hh, e, c, h2, hi, hj, -, -, -, -⟩ := h
    have hc := loopEvs_cases hi
    rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
  · obtain ⟨hh, cg, ddg, ag, shpg, cg', h2, hi, hj, -, -, -, -, -, -⟩ := h
    have hc := loopEvs_cases hi
    rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
  · obtain ⟨hh, csh, ddsh, shpsh, csh', h2, hi, hj, -, -, -, -, -, -⟩ := h
    have hc := loopEvs_cases hi
    rcases hc with hcase | hcase <;> simp only [reduceCtorEq] at hcase
  · obtain ⟨hh, e, l, hw, -⟩ := h
    exact noLoop_devWrite hw.1

/-- A prefix execution is well formed. -/
theorem prefixExec_wellFormed (n : Nat) : (prefixExec n).WellFormed :=
  ofList_wellFormed (loopEvs n) (fun _ => 0) (noLoop_sw n)

/-- The runtime of a prefix execution: only ticks and touches occur. -/
theorem runtimePrefix (n : Nat) : Runtime (prefixExec n) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (prefixExec n).event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => noLoop_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (prefixExec n).event k = some (.access hh e a d) → False :=
    fun hk => noLoop_access hk
  have hnoCrash : ∀ {k : Nat}, (prefixExec n).event k = some .crash → False :=
    fun hk => noLoop_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (prefixExec n).event k = some (.lockWait c l) → False :=
    fun hk => noLoop_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (prefixExec n).event k = some (.join c c') → False :=
    fun hk => noLoop_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (prefixExec n).event k = some (.lockAcquire c l r) → False :=
    fun hk => noLoop_lockAcquire hk
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, shp, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, shp, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ _ _ ha _ =>
      (hnoAlloc ha).elim,
    ?_, fun j hh e a d w hj => (hnoAcc hj).elim,
    fun i j c c' l r r' hi => (hnoAcq hi).elim,
    fun j hh e a d hj => (hnoAcc hj).elim,
    fun k i hk => (hnoCrash hk).elim,
    fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun i j hi _ => by
        obtain ⟨hh, e, a, d, ha, -⟩ := hi
        exact (hnoAcc ha).elim,
      fun j hh e a d w v hj => (hnoAcc hj).elim⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
  intro j hh e a d i hj
  exact (hnoAcc hj).elim

/-- A prefix execution is multi-copy atomic under any outside reading. -/
theorem mcaPrefix (n : Nat) {outside : Ctx → Bool} :
    (prefixExec n).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (prefixExec n).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact noLoop_access hi
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact noLoop_access hi
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (noLoop_access hj).elim
  · intro j hh e a d v hj
    exact (noLoop_access hj).elim

/-- Context `0` is in domain `0` throughout a prefix execution. -/
theorem domainAtPrefix (n i : Nat) : (prefixExec n).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (noLoop_switch hsw).elim
  · intro s c0 d' hsp
    exact (noLoop_spawn hsp).elim

/-- The events of a positive context in a prefix execution: none. -/
theorem eventsOfPrefix_ne (n : Nat) {c : Ctx} (hc : c ≠ 0) :
    (prefixExec n).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc2 := loopEvs_cases hi
  rcases hc2 with rfl | rfl
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [reduceCtorEq] at hcr

/-- The events of context `0` in a prefix execution are its loop events. -/
theorem eventsOfPrefix_zero (n : Nat) :
    (prefixExec n).EventsOf 0 (loopPairs n) := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → (loopEvs n)[a]? = some ea →
      (loopEvs n)[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb (prefixExec n) a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    have hin : i < n := by
      simpa only [loopEvs, List.length_map, List.length_range] using
        (List.getElem_of_getElem? hi).1
    rw [prefixExec_event hin] at hi
    cases hi
    exact List.mem_map.mpr ⟨i, List.mem_range'.mpr
      ⟨i, hin, by simp only [Nat.one_mul, Nat.zero_add]⟩, rfl⟩
  · intro p hp
    simp only [loopPairs, suffixPairs, List.mem_map, List.mem_range'] at hp
    obtain ⟨j, ⟨i, hi, hji⟩, rfl⟩ := hp
    simp only [Nat.one_mul, Nat.zero_add] at hji
    subst hji
    refine ⟨prefixExec_event hi, Or.inl ⟨?_, ?_⟩⟩
    · unfold loopEv
      split <;> rfl
    · unfold loopEv
      split <;> rfl
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hin : i < n := by
      have hh : i < (loopPairs n).length := hi
      rw [loopPairs_length] at hh
      exact hh
    have hjn : j < n := by
      have hh : j < (loopPairs n).length := hj
      rw [loopPairs_length] at hh
      exact hh
    have hgi : (loopPairs n)[i]'(by simp only [loopPairs_length]; exact hin) =
        (i, loopEv i) := by
      simp only [loopPairs, suffixPairs, List.getElem_map, List.getElem_range',
        Nat.zero_add, Nat.one_mul]
    have hgj : (loopPairs n)[j]'(by simp only [loopPairs_length]; exact hjn) =
        (j, loopEv j) := by
      simp only [loopPairs, suffixPairs, List.getElem_map, List.getElem_range',
        Nat.zero_add, Nat.one_mul]
    rw [hgi, hgj]
    refine hpo (ea := loopEv i) (eb := loopEv j) hij ?_ ?_ ?_ ?_ ?_
    · simp only [loopEvs, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
        Option.map_some]
    · simp only [loopEvs, List.getElem?_map, List.getElem?_range, hjn, ↓reduceIte,
        Option.map_some]
    · unfold loopEv
      split <;> split <;> rfl
    · unfold loopEv
      split <;> rfl
    · unfold loopEv
      split <;> rfl

/-- The timing cell `0` is in state `0` before every event of a prefix execution. -/
theorem prefixExec_uarch0 (n : Nat) : ∀ i, i ≤ n → (prefixExec n).uarchAt i 0 = 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hfold : ((List.range i).foldl
        (fun w j => (((prefixExec n).event j).bind Ev.setsCell).elim w
          (fun p => if p.1 = 0 then p.2 else w)) 0) = 0 := ih (by omega)
    show (prefixExec n).uarchAt (i + 1) 0 = 0
    simp only [Execution.uarchAt, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hfold]
    have hev : (prefixExec n).event i = some (loopEv i) :=
      prefixExec_event (by omega)
    rw [hev]
    unfold loopEv
    split <;> rfl

end Gabbro.Core.Goal.M1.RefNamed
