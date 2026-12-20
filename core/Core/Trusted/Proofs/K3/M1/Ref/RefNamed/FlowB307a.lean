module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.FlowA
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The flows refuter over B (NV:307): the same label-`1` sending loop as NV:305, with
  the one-send execution of B. Its send event is witnessed by `ShadowVisits.here` at
  the empty shadow, whose send label is `1` outside channel `0` at level `0`.
-/

/-- The send event of `r305` at the all-zero control, carrying label `1`. -/
def sendEv305 : Ev := .send 0 ⟨0, 1, 0⟩ 0 false none

/-- The tick of the send instruction, charged duration `1`. -/
def tickEv305 : Ev := .tick 0 1 false

/-- The touch of the send instruction on timing cell `0`, leaving it in state `0`. -/
def touchEv305 : Ev := .touch 0 0 0

/-- The event list of one send instruction without noise. -/
def evs305 : List Ev := [sendEv305, tickEv305, touchEv305]

/-- The execution of one send instruction of `r305` without noise. -/
def x305 : Execution := Execution.ofList evs305 (fun _ => 0) none

/-- The empty header of `r305` is printable. -/
theorem r305_declPrintable : ∀ d ∈ ([] : List DeclLine), DeclPrintable d :=
  fun d hd => by cases hd

/-- Every event of the list is one of its three events. -/
theorem evs305_cases {i : Nat} {e : Ev} (h : evs305[i]? = some e) :
    e = sendEv305 ∨ e = tickEv305 ∨ e = touchEv305 := by
  have hm : e ∈ evs305 := List.mem_of_getElem? h
  simp only [evs305, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The events of the list, as a universally quantified membership fact. -/
theorem evs305_mem : ∀ (i : Nat) (e : Ev), evs305[i]? = some e →
    e = sendEv305 ∨ e = tickEv305 ∨ e = touchEv305 :=
  fun i e hi => evs305_cases hi

theorem no305_access {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evs305[i]? = some (.access h e a d)) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_alloc {i c b s g o l p du shp : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evs305[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_crash {i : Nat} (hi : evs305[i]? = some .crash) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_recv {i c : Nat} {m : Message} (hi : evs305[i]? = some (.recv c m)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_fault {i l v : Nat} (hi : evs305[i]? = some (.fault l v)) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_noise {i cell w : Nat} (hi : evs305[i]? = some (.noise cell w)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_lockWait {i c l : Nat} (hi : evs305[i]? = some (.lockWait c l)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_lockAcquire {i c l r : Nat} (hi : evs305[i]? = some (.lockAcquire c l r)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_join {i c c' : Nat} (hi : evs305[i]? = some (.join c c')) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_spawn {i c c' d : Nat} (hi : evs305[i]? = some (.spawn c c' d)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evs305[i]? = some (.preempt c c' hs)) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_switch {i c d : Nat} (hi : evs305[i]? = some (.switchDomain c d)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_writeBack {i l : Nat} (hi : evs305[i]? = some (.writeBack l)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_drainDev {i l : Nat} (hi : evs305[i]? = some (.drainDev l)) :
    False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

theorem no305_devWrite {i : Nat} {h : Handle} {e : Event}
    (hi : evs305[i]? = some (.devWrite h e)) : False := by
  have hc := evs305_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase

/-- No event of the three synchronises: there is no access reading a write, no handoff
    shape, no spawn, end or forced exit. -/
theorem no305_sw : ∀ i j, ¬ Sw x305 i j := by
  intro i j hsw
  have hnoA : ∀ {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x305.event k = some (.access h e a d) → False :=
    fun hk => no305_access hk
  have hnoC : ∀ {k : Nat}, x305.event k = some .crash → False :=
    fun hk => no305_crash hk
  rcases hsw with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨-, hh⟩ := h
    rcases hh with h | h | h | h | h | h | h | h | h
    · obtain ⟨c, c', l, r, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨c, c', p, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨c, d, hh, a, shp, e, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨⟨e, hi⟩, hj⟩ := h
      exact hnoC hj
    · obtain ⟨c, d, hh, shp, e, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨c, hh, d, sz, a, shp, c2, b, s2, g, o, l, k, p2, du, ly, -, -, -, shp2, hj, -, -⟩ := h
      exact no305_alloc hj
    · obtain ⟨c, q, m, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨hi, ⟨e, hj⟩⟩ := h
      exact hnoC hi
    · obtain ⟨c, c', l, hi, -⟩ := h
      exact no305_lockWait hi
  · obtain ⟨c, c', d, e, -, hi, -⟩ := h
    exact no305_spawn hi
  · obtain ⟨c, c', -, hj, -⟩ := h
    exact no305_join hj
  · obtain ⟨-, hor⟩ := h
    rcases hor with hor | hor
    · obtain ⟨c, c', hs, e, hj, -⟩ := hor
      exact no305_preempt hj
    · obtain ⟨c, c', hs, c'', hj, -⟩ := hor
      exact no305_preempt hj
  · obtain ⟨hh, e, a, d, c, h2, hi, hj, -, -, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨hh, e, c, h2, hi, hj, -, -, -, -⟩ := h
    have hc := evs305_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
  · obtain ⟨hh, cg, ddg, ag, shpg, cg', h2, hi, hj, -, -, -, -, -, -⟩ := h
    have hc := evs305_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
  · obtain ⟨hh, csh, ddsh, shpsh, csh', h2, hi, hj, -, -, -, -, -, -⟩ := h
    have hc := evs305_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
  · obtain ⟨hh, e, l, hw, -⟩ := h
    exact no305_devWrite hw.1

/-- The runtime of the one-send execution: no allocation, access, lock or crash occurs,
    so every runtime clause is vacuous, and the sequentially consistent order is the
    index order. -/
theorem runtime305 : Runtime x305 := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      x305.event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => no305_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x305.event k = some (.access hh e a d) → False :=
    fun hk => no305_access hk
  have hnoCrash : ∀ {k : Nat}, x305.event k = some .crash → False :=
    fun hk => no305_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      x305.event k = some (.lockWait c l) → False :=
    fun hk => no305_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      x305.event k = some (.join c c') → False :=
    fun hk => no305_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      x305.event k = some (.lockAcquire c l r) → False :=
    fun hk => no305_lockAcquire hk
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

/-- The one-send execution is multi-copy atomic under any outside reading: no access
    is sequentially consistent and no outside access occurs. -/
theorem mca305 {outside : Ctx → Bool} : x305.MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ x305.IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact no305_access hi
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact no305_access hi
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (no305_access hj).elim
  · intro j hh e a d v hj
    exact (no305_access hj).elim

/-- Context `0` is in domain `0` at every index of the one-send execution: no spawn or
    domain switch occurs, and its starting domain is `0`. -/
theorem domainAt305 (i : Nat) : x305.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (no305_switch hsw).elim
  · intro s c0 d' hsp
    exact (no305_spawn hsp).elim

/-- The events of a positive context in the one-send execution: none, since every
    event has context `0`. -/
theorem eventsOf305_ne {c : Ctx} (hc : c ≠ 0) : x305.EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc3 := evs305_cases hi
  rcases hc3 with rfl | rfl | rfl
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [sendEv305, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [tickEv305, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [touchEv305, reduceCtorEq] at hcr

/-- The events of context `0` in the one-send execution, with their indices. -/
theorem eventsOf305_zero :
    x305.EventsOf 0 [(0, sendEv305), (1, tickEv305), (2, touchEv305)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evs305[a]? = some ea →
      evs305[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb x305 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    have hc := evs305_cases hi
    rcases hc with rfl | rfl | rfl
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show x305.event 1 = some tickEv305 from rfl] at hi
        cases hi
      · rw [show x305.event 2 = some touchEv305 from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show x305.event 0 = some sendEv305 from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show x305.event 2 = some touchEv305 from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show x305.event 0 = some sendEv305 from rfl] at hi
        cases hi
      · rw [show x305.event 1 = some tickEv305 from rfl] at hi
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

end Gabbro.Core.Goal.M1.RefNamed
