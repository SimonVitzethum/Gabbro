module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Fault314Text
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The mark execution over B (NV:314): three events of context `0` — the mark
  of point `3`, its tick and its touch. Every execution of `r314mark` begins
  with this mark, fault-free ones included, so the declared detection point
  is marked by a fault-free execution.
-/

/-- The mark event. -/
def markEv314 : Ev := .mark 0 3

/-- Its tick. -/
def tickEv314 : Ev := .tick 0 1 false

/-- Its touch. -/
def touchEv314 : Ev := .touch 0 0 0

/-- The three events of the mark execution. -/
def evs314 : List Ev := [markEv314, tickEv314, touchEv314]

/-- The mark execution over B. -/
def y314 : Execution := Execution.ofList evs314 (fun _ => 0) none

theorem evs314_cases {i : Nat} {e : Ev} (h : evs314[i]? = some e) :
    e = markEv314 ∨ e = tickEv314 ∨ e = touchEv314 := by
  have hm : e ∈ evs314 := List.mem_of_getElem? h
  simp only [evs314, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem no314_alloc {i c b s g o l p du shp : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evs314[i]? = some (.alloc c b s g o l k p du ly shp)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_crash {i : Nat} (hi : evs314[i]? = some .crash) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_fault {i l v : Nat} (hi : evs314[i]? = some (.fault l v)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_noise {i cell w : Nat} (hi : evs314[i]? = some (.noise cell w)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_writeBack {i l : Nat} (hi : evs314[i]? = some (.writeBack l)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_drainDev {i l : Nat} (hi : evs314[i]? = some (.drainDev l)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_undRead {i l v : Nat} (hi : evs314[i]? = some (.undRead l v)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_undWrite {i l v : Nat} (hi : evs314[i]? = some (.undWrite l v)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_undSet {i c pc r v : Nat} {hh : Handle} {npc : Nat}
    (hi : evs314[i]? = some (.undSet c pc r v hh npc)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_copyOut {i l v : Nat} (hi : evs314[i]? = some (.copyOut l v)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_physObs {i l v : Nat} (hi : evs314[i]? = some (.physObs l v)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_restore {i : Nat} (hi : evs314[i]? = some .restore) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_devWrite {i : Nat} {hh : Handle} {e : Event}
    (hi : evs314[i]? = some (.devWrite hh e)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_lockWait {i c l : Nat} (hi : evs314[i]? = some (.lockWait c l)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_lockAcquire {i c l r : Nat} (hi : evs314[i]? = some (.lockAcquire c l r)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_join {i c c' : Nat} (hi : evs314[i]? = some (.join c c')) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_spawn {i c c' d : Nat} (hi : evs314[i]? = some (.spawn c c' d)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evs314[i]? = some (.preempt c c' hs)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_switch {i c d : Nat} (hi : evs314[i]? = some (.switchDomain c d)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_access {i : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : evs314[i]? = some (.access h e a d)) : False := by
  have hc := evs314_cases hi
  rcases hc with hcase | hcase | hcase <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase

theorem no314_recv {i c : Nat} {m : Message}
    (hi : evs314[i]? = some (.recv c m)) : False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

theorem no314_require {i c p : Nat} (hi : evs314[i]? = some (.require c p)) :
    False := by
  have hc := evs314_cases hi
  rcases hc with h | h | h <;>
    simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at h

/-- No event of the mark execution synchronises. -/
theorem no314_sw : ∀ i j, ¬ Sw y314 i j := by
  intro i j hsw
  have hnoA : ∀ {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat},
      y314.event k = some (.access h e a d) → False :=
    fun hk => no314_access hk
  have hnoC : ∀ {k : Nat}, y314.event k = some .crash → False :=
    fun hk => no314_crash hk
  rcases hsw with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨-, hh⟩ := h
    rcases hh with h | h | h | h | h | h | h | h | h
    · obtain ⟨c, c', l, r, hi, -⟩ := h
      have hc := evs314_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
    · obtain ⟨c, c', p, hi, hj⟩ := h
      exact no314_require hj
    · obtain ⟨c, d, hh, a, shp, e, hi, -⟩ := h
      have hc := evs314_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
    · obtain ⟨⟨e, hi⟩, hj⟩ := h
      exact hnoC hj
    · obtain ⟨c, d, hh, shp, e, hi, -⟩ := h
      have hc := evs314_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
    · obtain ⟨c, hh, d, sz, a, shp, c2, b, s2, g, o, l, k, p2, du, ly, -, -, -, shp2, hj, -, -⟩ := h
      exact no314_alloc hj
    · obtain ⟨c, q, m, hi, -⟩ := h
      have hc := evs314_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
    · obtain ⟨hi, ⟨e, hj⟩⟩ := h
      exact hnoC hi
    · obtain ⟨c, c', l, hi, -⟩ := h
      exact no314_lockWait hi
  · obtain ⟨c, c', d, e, -, hi, -⟩ := h
    exact no314_spawn hi
  · obtain ⟨c, c', -, hj, -⟩ := h
    exact no314_join hj
  · obtain ⟨-, hor⟩ := h
    rcases hor with hor | hor
    · obtain ⟨c, c', hs, e, hj, -⟩ := hor
      exact no314_preempt hj
    · obtain ⟨c, c', hs, c'', hj, -⟩ := hor
      exact no314_preempt hj
  · obtain ⟨hh, e, a, d, c, h2, hi, hj, -, -, -, -⟩ := h
    exact hnoA hi
  · obtain ⟨hh, e, c, h2, hi, hj, -, -, -, -⟩ := h
    have hc := evs314_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
  · obtain ⟨hh, cg, ddg, ag, shpg, cg', h2, hi, hj, -, -, -, -, -, -⟩ := h
    have hc := evs314_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
  · obtain ⟨hh, csh, ddsh, shpsh, csh', h2, hi, hj, -, -, -, -, -, -⟩ := h
    have hc := evs314_cases hi
    rcases hc with hcase | hcase | hcase <;>
      simp only [markEv314, tickEv314, touchEv314, reduceCtorEq] at hcase
  · obtain ⟨hh, e, l, hw, -⟩ := h
    exact no314_devWrite hw.1

/-- The mark execution is well formed. -/
theorem y314_wellFormed : y314.WellFormed :=
  ofList_wellFormed evs314 (fun _ => 0) no314_sw

/-- The runtime of the mark execution: no allocation, access, lock or crash
    occurs, so every runtime clause is vacuous. -/
theorem runtime314 : Runtime y314 := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      y314.event k = some (.alloc c b s g o l kk p du ly shp) → False :=
    fun hk => no314_alloc hk
  have hnoAcc : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      y314.event k = some (.access hh e a d) → False :=
    fun hk => no314_access hk
  have hnoCrash : ∀ {k : Nat}, y314.event k = some .crash → False :=
    fun hk => no314_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      y314.event k = some (.lockWait c l) → False :=
    fun hk => no314_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      y314.event k = some (.join c c') → False :=
    fun hk => no314_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      y314.event k = some (.lockAcquire c l r) → False :=
    fun hk => no314_lockAcquire hk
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

/-- The mark execution is multi-copy atomic under any outside reading. -/
theorem mca314 {outside : Ctx → Bool} : y314.MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ y314.IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact no314_access hi
    · obtain ⟨hh, e, a, d, hi, -⟩ := hk
      exact no314_access hi
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi _ => (hnoSc i hi).elim, fun i j hi _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj
    exact (no314_access hj).elim
  · intro j hh e a d v hj
    exact (no314_access hj).elim

/-- Context `0` is in domain `0` at every index of the mark execution. -/
theorem domainAt314 (i : Nat) : y314.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (no314_switch hsw).elim
  · intro s c0 d' hsp
    exact (no314_spawn hsp).elim

/-- The events of a positive context in the mark execution: none. -/
theorem eventsOf314_ne {c : Ctx} (hc : c ≠ 0) : y314.EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc3 := evs314_cases hi
  rcases hc3 with rfl | rfl | rfl
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [markEv314, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [tickEv314, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · exact absurd hctx.symm hc
    · simp only [touchEv314, reduceCtorEq] at hcr

/-- The event pairs of context `0` in the mark execution. -/
def pairs314 : List (Nat × Ev) :=
  [(0, markEv314), (1, tickEv314), (2, touchEv314)]

/-- The events of context `0` in the mark execution are its three events. -/
theorem eventsOf314_zero :
    y314.EventsOf 0 [(0, markEv314), (1, tickEv314), (2, touchEv314)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evs314[a]? = some ea →
      evs314[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb y314 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    have hi3 : i < 3 := (List.getElem_of_getElem? hi).1
    interval_cases i
    · rw [show y314.event 0 = some markEv314 from rfl] at hi; cases hi
      exact List.mem_cons_self
    · rw [show y314.event 1 = some tickEv314 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [show y314.event 2 = some touchEv314 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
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

/-- The timing cell `0` is in state `0` before every event of the mark execution. -/
theorem y314_uarch0 : ∀ i, i ≤ 2 → y314.uarchAt i 0 = 0 := by
  intro i hi
  interval_cases i <;> rfl

/-- The thread control at the start of the mark execution. -/
noncomputable def tM0 {M : CodeModel} : TCtl := TCtl.init (M.code r314mark) 0

/-- After the mark. -/
noncomputable def tM1 {M : CodeModel} : TCtl :=
  ((tM0 (M := M)).atJoin (M.code r314mark).joinAt).next

/-- The thread of context `0` for the mark execution. -/
theorem thread314 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread y314 (M.code r314mark) hw 0 (tM0 (M := M))
      [(0, markEv314), (1, tickEv314), (2, touchEv314)] := by
  have hpc : (tM0 (M := M)).pc = 2 := by
    simp only [tM0, TCtl.init, r314mark_entry_all hE]
  have hinstr : (M.code r314mark).instr (tM0 (M := M)).pc = some (.mark 3) := by
    rw [hpc]
    simp only [r314mark_code hE, ↓reduceIte]
  have hemits : Emits y314 hw (fun ins' => hw.dur ins' 0
        (((tM0 (M := M)).atJoin (M.code r314mark).joinAt).view ins')) 0 0
      ((tM0 (M := M)).atJoin (M.code r314mark).joinAt)
      (.mark 3) markEv314 ((tM0 (M := M)).atJoin (M.code r314mark).joinAt).next :=
    Emits.mark 3
  have h2 : Thread y314 (M.code r314mark) hw 0
      { tM1 (M := M) with owed := some ⟨.mark 3,
          (tM0 (M := M)).view (.mark 3),
          (tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3),
          hw.timingCell 0, 0, true⟩ } [(2, touchEv314)] := by
    nth_rewrite 1 [show touchEv314 = .touch 0 (hw.timingCell 0)
        (hw.touch (y314.uarchAt 2 (hw.timingCell 0)) (.mark 3)
          ((tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3))) from by
      simp only [touchEv314, tcell 0, htouch]]
    exact @Thread.touch y314 (M.code r314mark) hw 0
      { tM1 (M := M) with owed := some ⟨.mark 3, (tM0 (M := M)).view (.mark 3),
          (tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3), hw.timingCell 0, 0, true⟩ }
      ⟨.mark 3, (tM0 (M := M)).view (.mark 3),
        (tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3), hw.timingCell 0, 0, true⟩
      2 [] rfl rfl (Thread.done _)
  have h1 : Thread y314 (M.code r314mark) hw 0
      { tM1 (M := M) with owed := some ⟨.mark 3,
          (tM0 (M := M)).view (.mark 3),
          (tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3),
          hw.timingCell 0, 0, false⟩ } [(1, tickEv314), (2, touchEv314)] := by
    nth_rewrite 1 [show tickEv314 = .tick 0
        (hw.dur (.mark 3) 0 ((tM0 (M := M)).view (.mark 3))) false from by
      simp only [tickEv314, hdur]]
    exact @Thread.tick y314 (M.code r314mark) hw 0
      { tM1 (M := M) with owed := some ⟨.mark 3, (tM0 (M := M)).view (.mark 3),
          (tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3), hw.timingCell 0, 0, false⟩ }
      ⟨.mark 3, (tM0 (M := M)).view (.mark 3),
        (tM0 (M := M)).touchOf (tM1 (M := M)) (.mark 3), hw.timingCell 0, 0, false⟩
      1 [(2, touchEv314)] rfl rfl (by rw [tcell 0]; exact y314_uarch0 1 (by omega)) h2
  exact Thread.emit 0 0 rfl hinstr hemits (domainAt314 0) h1

/-- NV:314: a refused well-formed text breaking masked faults over B. -/
theorem k3m1_nv314 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r314mark = false) :
    ∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      (M.decl p).faults = some (k, pt) ∧
      ¬ FaultsMasked (M.execsB p h) (M.decl p).outside k pt := by
  obtain ⟨h0, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h0.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h0.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h0.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r314mark h0 := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r314mark_rowsOf hE] at hi
      cases hi
    · rw [r314mark_os (M := M)]
      exact hblindH
  have hy314 : M.execsB r314mark h0 y314 := by
    refine ⟨⟨y314_wellFormed, ?_, runtime314,
      fun i l v hi => (no314_fault hi).elim,
      fun i l v hi => (no314_undRead hi).elim,
      fun i l v hi => (no314_undWrite hi).elim,
      fun i c pc r v hh npc hi => (no314_undSet hi).elim,
      fun i l v hi => (no314_copyOut hi).elim,
      fun i l v hi => (no314_physObs hi).elim,
      fun i hi => (no314_restore hi).elim,
      fun i hi => (no314_crash hi).elim,
      fun _ => mca314,
      fun i cell w hi => (no314_noise hi).elim,
      fun i l hi => (no314_writeBack hi).elim,
      fun i l hi => (no314_drainDev hi).elim,
      fun i hh e hi => (no314_devWrite hi).elim, ?_, rfl⟩,
      r314mark_durable_none.symm, ?_, ?_,
      fun i l v hi => (no314_fault hi).elim,
      fun i c b s g o l kk p du ly shp hi => (no314_alloc hi).elim⟩
    · funext c
      exact (r314mark_domains (M := M) c).symm
    · intro c
      by_cases hc : c = 0
      · subst hc
        refine ⟨[(0, markEv314), (1, tickEv314), (2, touchEv314)], eventsOf314_zero,
          fun _ => ⟨thread314 hE hdur htouch htcell, fun hne => (hne rfl).elim,
          fun j c₀ hs hj => (no314_preempt hj).elim,
          fun j c₀ hs hj => (no314_preempt hj).elim⟩,
          fun ht => absurd ht (by rw [r314mark_outside (M := M) 0]; exact Bool.false_ne_true)⟩
      · refine ⟨[], eventsOf314_ne hc, fun _ => ⟨Thread.done _,
          fun _ p hp => absurd hp List.not_mem_nil,
          fun j c₀ hs hj => (no314_preempt hj).elim,
          fun j c₀ hs hj => (no314_preempt hj).elim⟩,
          fun ht => absurd ht (by rw [r314mark_outside (M := M) c]; exact Bool.false_ne_true)⟩
    · intro i c m hi
      exact (no314_recv hi).elim
    · intro i hh e a d hi
      exact (no314_access hi).elim
  refine ⟨r314mark, h0, 1, some 3,
    by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r314mark_wellFormed, hrows, r314mark_faults, ?_⟩
  intro hFM
  exact hFM.1 3 rfl y314 hy314
    (fun i l v hi => (no314_fault hi).elim) 0 0 rfl

end Gabbro.Core.Goal.M1.RefNamed
