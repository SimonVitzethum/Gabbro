module

public import Core.Trusted.Proofs.K3.NoiseB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  Satisfiability of the middle-step forms on B against the genuine execution set
  (`fun x => ∃ w, M0.execsB p0 {h with isolated := fun _ => false, wall := w} x`, not a
  singleton): units paths of context `0` with interspersed noise and with an interspersed
  write-back. The path form is the satisfiable core: after the touch the next step of the
  thread is the silent tick of the jump, so the path does not end a unit there.
-/

/-- The write-back event between the send and its tick, at word `0`. -/
def wbEvN : Ev := .writeBack 0

/-- The event list with the write-back between the send and its tick. -/
def evsWB : List Ev := [sendEvN, wbEvN, tickEvN, touchEvN]

/-- The execution with the write-back between the send and its tick. -/
def xWB : Execution := Execution.ofList evsWB (fun _ => 0) none

theorem evsWB_cases {i : Nat} {e : Ev} (h : evsWB[i]? = some e) :
    e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsWB := List.mem_of_getElem? h
  simp only [evsWB, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))


theorem xWB_eventsOf_zero :
    xWB.EventsOf 0 [(0, sendEvN), (2, tickEvN), (3, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsWB[a]? = some ea →
      evsWB[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xWB a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi4 : i < 4 := (List.getElem_of_getElem? hi).1
    have hc := evsWB_cases hi
    rcases hc with rfl | rfl | rfl | rfl
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show xWB.event 1 = some wbEvN from rfl] at hi
        cases hi
      · rw [show xWB.event 2 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xWB.event 3 = some touchEvN from rfl] at hi
        cases hi
    · rcases hdisj with ⟨-, hofw⟩ | hcr
      · simp only [wbEvN, Ev.ofHw, reduceCtorEq] at hofw
      · simp only [wbEvN, reduceCtorEq] at hcr
    · interval_cases i
      · rw [show xWB.event 0 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xWB.event 1 = some wbEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show xWB.event 3 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xWB.event 0 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xWB.event 1 = some wbEvN from rfl] at hi
        cases hi
      · rw [show xWB.event 2 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- The events of context `0` in the plain execution, with their indices. -/
theorem xPlain_eventsOf_zero :
    xPlain.EventsOf 0 [(0, sendEvN), (1, tickEvN), (2, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsPlain[a]? = some ea →
      evsPlain[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xPlain a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evsPlain_cases hi
    rcases hc with rfl | rfl | rfl | rfl
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show xPlain.event 1 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xPlain.event 2 = some touchEvN from rfl] at hi
        cases hi
    · rcases hdisj with ⟨-, hofw⟩ | hcr
      · simp only [wbEvN, Ev.ofHw, reduceCtorEq] at hofw
      · simp only [wbEvN, reduceCtorEq] at hcr
    · interval_cases i
      · rw [show xPlain.event 0 = some sendEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show xPlain.event 2 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xPlain.event 0 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xPlain.event 1 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
        subst hp
        exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- A hardware choice satisfying the rows of `p0`, unit durations and touches, one timing cell,
    and the outside touching every timing cell. -/
theorem hwNoise_erfuellbar : ∃ h : Hw, M0.rowsHold p0 h ∧
    (∀ ins w v, h.dur ins w v = 1) ∧ (∀ w ins t, h.touch w ins t = 0) ∧
    (∀ d, h.timingCell d = 0) ∧ (∀ cell, h.outsideTouches cell = true) := by
  obtain ⟨h0, hh0⟩ := Hw.CryptoOk_erfuellbar
  set h : Hw := { h0 with
    pageWords := 512, dur := fun _ _ _ => 1, touch := fun _ _ _ => 0,
    wall := fun tl => tl.foldl (fun acc p => acc + p.2) 0, timingCell := fun _ => 0,
    storeBypass := false, bufferSampling := false, specBarrier := true,
    specFollowsCode := true, cpuFaults := false, faults := false, crashes := false,
    dmaCoherent := true, iommuFlushOnRevoke := true, persistAtomic8 := true,
    blindHost := false, outsideTouches := fun _ => true, specWindow := 0 } with hhdef
  refine ⟨h, ⟨?_, ?_, ?_⟩, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · intro i hi
    rw [p0_rowsOf] at hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · show h.cpuFaults = false
      rfl
    · show h.faults = false
      rfl
  · refine ⟨hh0, ⟨9, rfl⟩, fun _ _ _ => Nat.zero_lt_one, rfl, ?_, rfl, rfl, rfl⟩
    intro tl x
    show tl.foldl (fun acc p => acc + p.2) 0 + x.2 ≤ (tl ++ [x]).foldl (fun acc p => acc + p.2) 0
    rw [List.foldl_append]
    exact Nat.le_refl _
  · show h.blindHost = ((S.osCatalogue (osOfText p0)).map fun c => c.io.blind).getD false
    rw [p0_blind_false]
theorem memWB_no_access {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evs[i]? = some (.access h e a d)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No allocation stands in a list whose events are the four gate events. -/
theorem memWB_no_alloc {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c b s g o l p du : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (hi : evs[i]? = some (.alloc c b s g o l k p du ly)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No crash stands in a list whose events are the four gate events. -/
theorem memWB_no_crash {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i : Nat} (hi : evs[i]? = some .crash) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No answer stands in a list whose events are the four gate events. -/
theorem memWB_no_recv {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c : Nat} {m : Message} (hi : evs[i]? = some (.recv c m)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No fault stands in a list whose events are the four gate events. -/
theorem memWB_no_fault {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i l v : Nat} (hi : evs[i]? = some (.fault l v)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in a list whose events are the four gate events. -/
theorem memWB_no_lockWait {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c l : Nat} (hi : evs[i]? = some (.lockWait c l)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No lock acquisition stands in a list whose events are the four gate events. -/
theorem memWB_no_lockAcquire {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c l r : Nat} (hi : evs[i]? = some (.lockAcquire c l r)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No join stands in a list whose events are the four gate events. -/
theorem memWB_no_join {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c c' : Nat} (hi : evs[i]? = some (.join c c')) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No spawn stands in a list whose events are the four gate events. -/
theorem memWB_no_spawn {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c c' d : Nat} (hi : evs[i]? = some (.spawn c c' d)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in a list whose events are the four gate events. -/
theorem memWB_no_preempt {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c c' : Nat} {hs : List Handle} (hi : evs[i]? = some (.preempt c c' hs)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No domain switch stands in a list whose events are the four gate events. -/
theorem memWB_no_switch {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {i c d : Nat} (hi : evs[i]? = some (.switchDomain c d)) : False := by
  have hc := hmem i _ hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No event of the four gate events synchronises: there is no access reading a write, no handoff
    shape, no spawn, end or forced exit. -/
theorem memWB_no_sw {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e →
      e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN) :
    ∀ i j, ¬ Sw (Execution.ofList evs (fun _ => 0) none) i j := by
  intro i j hsw
  have hnoA : ∀ {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs (fun _ => 0) none).event k = some (.access h e a d) → False :=
    fun hk => memWB_no_access hmem hk
  have hnoC : ∀ {k : Nat}, (Execution.ofList evs (fun _ => 0) none).event k = some .crash → False :=
    fun hk => memWB_no_crash hmem hk
  rcases hsw with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨-, hh⟩ := h
    rcases hh with h | h | h | h | h | h | h | h | h
    · obtain ⟨c, c', l, r, hi, -⟩ := h
      have hc := hmem i _ hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, c', p, hi, -⟩ := h
      have hc := hmem i _ hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, d, hh, a, e, hi, -⟩ := h
      have hc := hmem i _ hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨⟨e, hi⟩, hj⟩ := h
      exact hnoC hj
    · obtain ⟨c, d, hh, e, hi, -⟩ := h
      have hc := hmem i _ hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, hh, d, sz, a, c2, b, s2, g, o, l, k, p2, du, ly, -, -, -, hj, -⟩ := h
      exact memWB_no_alloc hmem hj
    · obtain ⟨c, q, m, hi, -⟩ := h
      have hc := hmem i _ hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, wbEvN, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hi, ⟨e, hj⟩⟩ := h
      exact hnoC hi
    · obtain ⟨c, c', l, hi, -⟩ := h
      exact memWB_no_lockWait hmem hi
  · obtain ⟨c, c', d, e, -, hi, -⟩ := h
    exact memWB_no_spawn hmem hi
  · obtain ⟨c, c', -, hj, -⟩ := h
    exact memWB_no_join hmem hj
  · obtain ⟨-, hor⟩ := h
    rcases hor with hor | hor
    · obtain ⟨c, c', hs, e, hj, -⟩ := hor
      exact memWB_no_preempt hmem hj
    · obtain ⟨c, c', hs, c'', hj, -⟩ := hor
      exact memWB_no_preempt hmem hj

/-- An execution whose events are the four gate events is multi-copy atomic under any outside
    reading: no access is sequentially consistent and no outside access occurs. -/
theorem memWB_mca {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {outside : Ctx → Bool} :
    (Execution.ofList evs (fun _ => 0) none).MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ (Execution.ofList evs (fun _ => 0) none).IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact memWB_no_access hmem hi
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact memWB_no_access hmem hi
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (memWB_no_access hmem hj).elim
  · intro j hh e a d v hj
    exact (memWB_no_access hmem hj).elim

/-- The runtime of an execution whose events are the four gate events: no allocation, access, lock
    or crash occurs, so every runtime clause is vacuous, and the sequentially consistent order is
    the index order. -/
theorem memWB_runtime {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e →
      e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN) :
    Runtime (Execution.ofList evs (fun _ => 0) none) := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (Execution.ofList evs (fun _ => 0) none).event k =
        some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => memWB_no_alloc hmem hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (Execution.ofList evs (fun _ => 0) none).event k = some (.access hh e a d) → False :=
    fun hk => memWB_no_access hmem hk
  have hnoCrash : ∀ {k : Nat}, (Execution.ofList evs (fun _ => 0) none).event k = some .crash →
      False :=
    fun hk => memWB_no_crash hmem hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      (Execution.ofList evs (fun _ => 0) none).event k = some (.lockWait c l) → False :=
    fun hk => memWB_no_lockWait hmem hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      (Execution.ofList evs (fun _ => 0) none).event k = some (.join c c') → False :=
    fun hk => memWB_no_join hmem hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      (Execution.ofList evs (fun _ => 0) none).event k = some (.lockAcquire c l r) → False :=
    fun hk => memWB_no_lockAcquire hmem hk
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

/-- Context `0` is in domain `0` at every index of an execution whose events are the four gate
    events: no spawn or domain switch occurs, and its starting domain is `0`. -/
theorem memWB_domainAt_zero {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    (i : Nat) :
    (Execution.ofList evs (fun _ => 0) none).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (memWB_no_switch hmem hsw).elim
  · intro s c0 d' hsp
    exact (memWB_no_spawn hmem hsp).elim

/-- The events of a positive context in an execution whose events are the four gate events: none,
    since every gate event has context `0` or is hardware noise in no program order. -/
theorem memWB_eventsOf_ne_zero {evs : List Ev}
    (hmem : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e = sendEvN ∨ e = wbEvN ∨ e = tickEvN ∨ e = touchEvN)
    {c : Ctx} (hc : c ≠ 0) :
    (Execution.ofList evs (fun _ => 0) none).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc4 := hmem i e hi
  rcases hc4 with rfl | rfl | rfl | rfl
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [sendEvN, reduceCtorEq] at hcr
  · rcases hdisj with ⟨-, hofw⟩ | hcr
    · simp only [wbEvN, Ev.ofHw, reduceCtorEq] at hofw
    · simp only [wbEvN, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [tickEvN, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [touchEvN, reduceCtorEq] at hcr

end Gabbro.Core.Goal

end Gabbro.Core.Goal
