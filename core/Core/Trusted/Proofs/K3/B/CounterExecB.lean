module

public import Core.Trusted.Proofs.K3.B.NoiseB
public import Core.Trusted.Proofs.K3.A.PortableA
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The counterexample execution for sequential consistency at `p0` (assignment K3-B5): the send of
  context `0`, then an answer arriving at it, then the tick and touch the send instruction owes.
  An answer may arrive between the send and its tick in a thread of B (`Thread.answer` applies at
  any control, owed tick included), so the untimed thread of context `0` here is
  `[send, recv, tick]`: the tick is not adjacent to its send. The execution is an execution of
  `p0` in B under the gate hardware of `NoiseB` (unit durations and touches, one timing cell):
  the tick charges the cell state `0`, which the send and the answer leave untouched.
-/

/-- The answer arriving at context `0` between the send and its tick: question and label `0`,
    payload `0`. -/
def recvEv : Ev := .recv 0 ⟨0, 0, 0⟩

/-- The events of the counterexample execution: send, answer, tick, touch. -/
def evsSC : List Ev := [sendEvN, recvEv, tickEvN, touchEvN]

/-- The counterexample execution. -/
def xSC : Execution := Execution.ofList evsSC (fun _ => 0) none

/-- Every event of the counterexample list is one of its four events. -/
theorem evsSC_cases {i : Nat} {e : Ev} (h : evsSC[i]? = some e) :
    e = sendEvN ∨ e = recvEv ∨ e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evsSC := List.mem_of_getElem? h
  simp only [evsSC, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- No access stands in the counterexample list. -/
theorem evsSC_no_access {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evsSC[i]? = some (.access h e a d)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No allocation stands in the counterexample list. -/
theorem evsSC_no_alloc {i c b s g o l p du : Nat} {k : CellKind} {ly : Nat → Option (Nat × Nat)}
    (hi : evsSC[i]? = some (.alloc c b s g o l k p du ly)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No crash stands in the counterexample list. -/
theorem evsSC_no_crash {i : Nat} (hi : evsSC[i]? = some .crash) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No fault stands in the counterexample list. -/
theorem evsSC_no_fault {i l v : Nat} (hi : evsSC[i]? = some (.fault l v)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No lock wait stands in the counterexample list. -/
theorem evsSC_no_lockWait {i c l : Nat} (hi : evsSC[i]? = some (.lockWait c l)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No lock acquisition stands in the counterexample list. -/
theorem evsSC_no_lockAcquire {i c l r : Nat} (hi : evsSC[i]? = some (.lockAcquire c l r)) :
    False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No join stands in the counterexample list. -/
theorem evsSC_no_join {i c c' : Nat} (hi : evsSC[i]? = some (.join c c')) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No spawn stands in the counterexample list. -/
theorem evsSC_no_spawn {i c c' d : Nat} (hi : evsSC[i]? = some (.spawn c c' d)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No forced exit stands in the counterexample list. -/
theorem evsSC_no_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evsSC[i]? = some (.preempt c c' hs)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No domain switch stands in the counterexample list. -/
theorem evsSC_no_switch {i c d : Nat} (hi : evsSC[i]? = some (.switchDomain c d)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No write-back stands in the counterexample list. -/
theorem evsSC_no_writeBack {i l : Nat} (hi : evsSC[i]? = some (.writeBack l)) : False := by
  have hc := evsSC_cases hi
  rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
    touchEvN, reduceCtorEq] at hcase

/-- No event of the counterexample list synchronises. -/
theorem evsSC_no_sw : ∀ i j, ¬ Sw xSC i j := by
  intro i j hsw
  have hnoA : ∀ {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat},
      xSC.event k = some (.access h e a d) → False :=
    fun hk => evsSC_no_access hk
  have hnoC : ∀ {k : Nat}, xSC.event k = some .crash → False :=
    fun hk => evsSC_no_crash hk
  rcases hsw with h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨-, hh⟩ := h
    rcases hh with h | h | h | h | h | h | h | h | h
    · obtain ⟨c, c', l, r, hi, -⟩ := h
      have hc := evsSC_cases hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, c', p, hi, -⟩ := h
      have hc := evsSC_cases hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, d, hh, a, e, hi, -⟩ := h
      have hc := evsSC_cases hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨⟨e, hi⟩, hj⟩ := h
      exact hnoC hj
    · obtain ⟨c, d, hh, e, hi, -⟩ := h
      have hc := evsSC_cases hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨c, hh, d, sz, a, c2, b, s2, g, o, l, k, p2, du, ly, -, -, -, hj, -⟩ := h
      exact evsSC_no_alloc hj
    · obtain ⟨c, q, m, hi, -⟩ := h
      have hc := evsSC_cases hi
      rcases hc with hcase | hcase | hcase | hcase <;> simp only [sendEvN, recvEv, tickEvN,
        touchEvN, reduceCtorEq] at hcase
    · obtain ⟨hi, ⟨e, hj⟩⟩ := h
      exact hnoC hi
    · obtain ⟨c, c', l, hi, -⟩ := h
      exact evsSC_no_lockWait hi
  · obtain ⟨c, c', d, e, -, hi, -⟩ := h
    exact evsSC_no_spawn hi
  · obtain ⟨c, c', -, hj, -⟩ := h
    exact evsSC_no_join hj
  · obtain ⟨-, hor⟩ := h
    rcases hor with hor | hor
    · obtain ⟨c, c', hs, e, hj, -⟩ := hor
      exact evsSC_no_preempt hj
    · obtain ⟨c, c', hs, c'', hj, -⟩ := hor
      exact evsSC_no_preempt hj

/-- The counterexample execution is multi-copy atomic under any outside reading: no access is
    sequentially consistent and no outside access occurs. -/
theorem evsSC_mca {outside : Ctx → Bool} : xSC.MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ xSC.IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact evsSC_no_access hi
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact evsSC_no_access hi
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi hj _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (evsSC_no_access hj).elim
  · intro j hh e a d v hj
    exact (evsSC_no_access hj).elim

/-- The runtime of the counterexample execution: no allocation, access, lock or crash occurs, so
    every runtime clause is vacuous, and the sequentially consistent order is the index order. -/
theorem evsSC_runtime : Runtime xSC := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      xSC.event k = some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => evsSC_no_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      xSC.event k = some (.access hh e a d) → False :=
    fun hk => evsSC_no_access hk
  have hnoCrash : ∀ {k : Nat}, xSC.event k = some .crash → False :=
    fun hk => evsSC_no_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      xSC.event k = some (.lockWait c l) → False :=
    fun hk => evsSC_no_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      xSC.event k = some (.join c c') → False :=
    fun hk => evsSC_no_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      xSC.event k = some (.lockAcquire c l r) → False :=
    fun hk => evsSC_no_lockAcquire hk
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

/-- Context `0` is in domain `0` at every index of the counterexample execution: no spawn or
    domain switch occurs, and its starting domain is `0`. -/
theorem evsSC_domainAt_zero (i : Nat) : xSC.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (evsSC_no_switch hsw).elim
  · intro s c0 d' hsp
    exact (evsSC_no_spawn hsp).elim

/-- The events of a positive context in the counterexample execution: none, since every event of
    the list has context `0` or is hardware noise in no program order. -/
theorem evsSC_eventsOf_ne_zero {c : Ctx} (hc : c ≠ 0) : xSC.EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc4 := evsSC_cases hi
  rcases hc4 with rfl | rfl | rfl | rfl
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [sendEvN, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [recvEv, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [tickEvN, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [touchEvN, reduceCtorEq] at hcr

/-- The events of context `0` in the counterexample execution, with their indices. -/
theorem evsSC_eventsOf_zero :
    xSC.EventsOf 0 [(0, sendEvN), (1, recvEv), (2, tickEvN), (3, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evsSC[a]? = some ea →
      evsSC[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb xSC a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi4 : i < 4 := (List.getElem_of_getElem? hi).1
    have hc := evsSC_cases hi
    rcases hc with rfl | rfl | rfl | rfl
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show xSC.event 1 = some recvEv from rfl] at hi
        cases hi
      · rw [show xSC.event 2 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xSC.event 3 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xSC.event 0 = some sendEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show xSC.event 2 = some tickEvN from rfl] at hi
        cases hi
      · rw [show xSC.event 3 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xSC.event 0 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xSC.event 1 = some recvEv from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [show xSC.event 3 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show xSC.event 0 = some sendEvN from rfl] at hi
        cases hi
      · rw [show xSC.event 1 = some recvEv from rfl] at hi
        cases hi
      · rw [show xSC.event 2 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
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

/-- The thread of context `0` for the counterexample execution: the send instruction, an answer
    arriving while its tick is still owed, its tick (at index `2`, the cell state the tick
    requires being the initial `0` the send and the answer leave untouched), and its touch. -/
theorem threadSC {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread xSC (M0.code p0) hw 0 (TCtl.init (M0.code p0) 0)
      [(0, sendEvN), (1, recvEv), (2, tickEvN), (3, touchEvN)] := by
  have hpc : (TCtl.init (M0.code p0) 0).pc = 0 := p0_code_entry 0
  have hinstr : (M0.code p0).instr (TCtl.init (M0.code p0) 0).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc, p0_code_instr]
    simp only [↓reduceIte]
  have hemits : Emits xSC hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt |>.view ins')) 0 0
      ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt)
      (.send 0 0 0 0 false none) sendEvN
      ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next :=
    Emits.send 0 0 0 0 false none none rfl
  have hdom : xSC.DomainAt 0 0 0 := evsSC_domainAt_zero 0
  have hrest : Thread xSC (M0.code p0) hw 0
      { ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next with
        owed := some ⟨.send 0 0 0 0 false none,
          (TCtl.init (M0.code p0) 0).view (.send 0 0 0 0 false none),
          (TCtl.init (M0.code p0) 0).touchOf
            ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next
            (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ }
      [(1, recvEv), (2, tickEvN), (3, touchEvN)] := by
    have hu : xSC.uarchAt 2 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread xSC (M0.code p0) hw 0
        { ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next with
          owed := some ⟨.send 0 0 0 0 false none,
            (TCtl.init (M0.code p0) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M0.code p0) 0).touchOf
              ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩ }
        [(3, touchEvN)] := by
      rw [show touchEvN = .touch 0 (hw.timingCell 0)
          (hw.touch (xSC.uarchAt 3 (hw.timingCell 0)) (.send 0 0 0 0 false none)
            ((TCtl.init (M0.code p0) 0).touchOf
              ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next
              (.send 0 0 0 0 false none))) from by
        simp only [touchEvN, tcell 0, htouch]]
      exact @Thread.touch xSC (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            (TCtl.init (M0.code p0) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M0.code p0) 0).touchOf
              ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, true⟩ 3 [] rfl rfl (Thread.done _)
    have hticked : Thread xSC (M0.code p0) hw 0
        { ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next with
          owed := some ⟨.send 0 0 0 0 false none,
            (TCtl.init (M0.code p0) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M0.code p0) 0).touchOf
              ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ }
        [(2, tickEvN), (3, touchEvN)] := by
      rw [show tickEvN = .tick 0 (hw.dur (.send 0 0 0 0 false none) 0
          ((TCtl.init (M0.code p0) 0).view (.send 0 0 0 0 false none))) from by
        simp only [tickEvN, hdur]]
      exact @Thread.tick xSC (M0.code p0) hw 0 _ ⟨.send 0 0 0 0 false none,
            (TCtl.init (M0.code p0) 0).view (.send 0 0 0 0 false none),
            (TCtl.init (M0.code p0) 0).touchOf
              ((TCtl.init (M0.code p0) 0).atJoin (M0.code p0).joinAt).next
              (.send 0 0 0 0 false none), hw.timingCell 0, 0, false⟩ 2 [(3, touchEvN)]
            rfl rfl hu htick
    exact @Thread.answer xSC (M0.code p0) hw 0 _ 1 ⟨0, 0, 0⟩
      [(2, tickEvN), (3, touchEvN)] hticked
  exact Thread.emit 0 0 rfl hinstr hemits hdom hrest

/-- The counterexample execution is an execution of `p0` in B under the gate hardware. -/
theorem xSC_execsB {hw : Hw} (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0)
    (htouches : ∀ cell, hw.outsideTouches cell = true) :
    M0.execsB p0 hw xSC := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hdomains, -⟩ :=
    p0_decl
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlabel⟩ :=
    p0_decl
  have houtside : ∀ c, (M0.decl p0).outside c = false := fun c => p0_decl.1 c
  have hpre : ∀ j c₀ hs, xSC.event j = some (.preempt c₀ 0 hs) → ∀ p ∈ ([(0, sendEvN),
        (1, recvEv), (2, tickEvN), (3, touchEvN)] : List (Nat × Ev)), j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        xSC.event k = some .crash :=
    fun j c₀ hs hj => (evsSC_no_preempt hj).elim
  have hpre2 : ∀ j c₀ hs, xSC.event j = some (.preempt c₀ 0 hs) → ∀ p ∈ ([(0, sendEvN),
        (1, recvEv), (2, tickEvN), (3, touchEvN)] : List (Nat × Ev)), p.1 < j →
      (∀ q ∈ ([(0, sendEvN), (1, recvEv), (2, tickEvN), (3, touchEvN)] : List (Nat × Ev)),
        p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (evsSC_no_preempt hj).elim
  refine ⟨⟨ofList_wellFormed evsSC _ evsSC_no_sw, ?_, evsSC_runtime,
    fun i l v hi => (evsSC_no_fault hi).elim,
    fun i hi => (evsSC_no_crash hi).elim, fun _ => evsSC_mca,
    fun i cell w _ => htouches cell,
    fun i l hi => (evsSC_no_writeBack hi).elim, ?_, rfl⟩,
    (p0_selections.2.2.1).symm, ?_, fun i hh e a d hi _ => (evsSC_no_access hi).elim,
    fun i l v hi => (evsSC_no_fault hi).elim,
    fun i c base size gen owner label kind purpose du ly hi =>
      (evsSC_no_alloc hi).elim⟩
  · funext c
    exact (hdomains c).symm
  · intro c
    by_cases hc : c = 0
    · subst hc
      exact ⟨[(0, sendEvN), (1, recvEv), (2, tickEvN), (3, touchEvN)], evsSC_eventsOf_zero,
        fun _ => ⟨threadSC hdur htouch tcell, fun hne => absurd rfl hne, hpre, hpre2⟩,
        fun ht => absurd ht (by rw [houtside 0]; exact Bool.false_ne_true)⟩
    · have hpreC : ∀ j c₀ hs, xSC.event j = some (.preempt c₀ c hs) →
          ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
            xSC.event k = some .crash :=
        fun j c₀ hs hj => (evsSC_no_preempt hj).elim
      have hpreC2 : ∀ j c₀ hs, xSC.event j = some (.preempt c₀ c hs) →
          ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
          (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
          (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch c cell w) ∨
            (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
            ∃ pc r v h, p.2 = .glitch c pc r v h :=
        fun j c₀ hs hj => (evsSC_no_preempt hj).elim
      exact ⟨[], evsSC_eventsOf_ne_zero hc,
        fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC, hpreC2⟩,
        fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩
  · intro i c m hi
    have hi4 : i < 4 := (List.getElem_of_getElem? hi).1
    interval_cases i
    · rw [show xSC.event 0 = some sendEvN from rfl] at hi
      cases hi
    · rw [show xSC.event 1 = some recvEv from rfl] at hi
      simp only [recvEv, Ev.recv.injEq, Message.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact ⟨(hlabel 0).symm, by show (0 : Nat) < 2 ^ 64; omega⟩
    · rw [show xSC.event 2 = some tickEvN from rfl] at hi
      cases hi
    · rw [show xSC.event 3 = some touchEvN from rfl] at hi
      cases hi

/-- The surviving events of the counterexample list for context `0`, untimed: the send, the
    answer and the tick -- the tick not adjacent to its send. -/
theorem threadSurvEvs_evsSC : threadSurvEvs evsSC 0 = [sendEvN, recvEv, .tick 0 0] := by
  simp only [threadSurvEvs, threadSurvEv, evsSC, sendEvN, recvEv, tickEvN, touchEvN,
    List.filterMap_cons, List.filterMap_nil, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed,
    ↓reduceIte, ite_true, ite_false, Bool.true_eq_false, List.nil_append, Option.toList_some,
    Option.toList_none, and_true, true_and, List.cons_append]

/-- The untimed thread of context `0` in the counterexample execution. -/
theorem xSC_threadIs : xSC.ThreadIs Ev.untimed 0 [sendEvN, recvEv, .tick 0 0] :=
  threadIs_ofList_iff.mpr threadSurvEvs_evsSC

end Gabbro.Core.Goal
