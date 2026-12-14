module

public import Core.Trusted.Proofs.K3.M1.RefNamed.FlowA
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

theorem no305_alloc {i c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evs305[i]? = some (.alloc c b s g o l k p du ly)) : False := by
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

/-- No event of the three synchronises: there is no access reading a write, no handoff
    shape, no spawn, end or forced exit. -/
theorem no305_sw : ∀ i j, ¬ Sw x305 i j := by
  intro i j hsw
  have hnoA : ∀ {k : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat},
      x305.event k = some (.access h e a d) → False :=
    fun hk => no305_access hk
  have hnoC : ∀ {k : Nat}, x305.event k = some .crash → False :=
    fun hk => no305_crash hk
  rcases hsw with h | h | h | h | h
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
    · obtain ⟨c, d, hh, a, e, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨⟨e, hi⟩, hj⟩ := h
      exact hnoC hj
    · obtain ⟨c, d, hh, e, hi, -⟩ := h
      have hc := evs305_cases hi
      rcases hc with hcase | hcase | hcase <;>
        simp only [sendEv305, tickEv305, touchEv305, reduceCtorEq] at hcase
    · obtain ⟨c, hh, d, sz, a, c2, b, s2, g, o, l, k, p2, du, ly, -, -, -, hj, -⟩ := h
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

/-- The runtime of the one-send execution: no allocation, access, lock or crash occurs,
    so every runtime clause is vacuous, and the sequentially consistent order is the
    index order. -/
theorem runtime305 : Runtime x305 := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      x305.event k = some (.alloc c b s g o l kk p du ly) → False :=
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

/-- The thread of context `0` for the one-send execution: the send instruction, its
    tick and its touch. -/
theorem thread305 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread x305 (M.code r305) hw 0 (TCtl.init (M.code r305) 0)
      [(0, sendEv305), (1, tickEv305), (2, touchEv305)] := by
  have hpc : (TCtl.init (M.code r305) 0).pc = 0 := by
    simp only [TCtl.init, r305_entry hE]
  have hinstr : (M.code r305).instr (TCtl.init (M.code r305) 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpc, r305_code hE]
    simp only [↓reduceIte]
  have hemits0 : Emits x305 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt)
      (.send 0 0 1 0 false none)
      (.send 0 ⟨((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).reg 0,
        joinLabel (joinLabel (joinLabel 1
          (((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).lab 0))
          (if false && ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).rel 0
            then 0 else ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).lab 0))
        (((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).ctlLab),
        ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).reg 0⟩
        0 false none)
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next :=
    Emits.send 0 0 1 0 false none none rfl
  rw [show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).reg 0 = 0 from rfl,
    show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).lab 0 = 0 from rfl,
    show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).rel 0 = false from rfl,
    show ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).ctlLab = 0 from rfl] at hemits0
  simp only [joinLabel, Nat.or_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hemits0
  have hemits : Emits x305 hw (fun ins' => hw.dur ins' 0
        ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt |>.view ins')) 0 0
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt)
      (.send 0 0 1 0 false none) sendEv305
      ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next := hemits0
  have hdom : x305.DomainAt 0 0 0 := domainAt305 0
  have hrest : Thread x305 (M.code r305) hw 0
      { ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next with
        owed := some ⟨.send 0 0 1 0 false none,
          (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
          (TCtl.init (M.code r305) 0).touchOf
            ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
            (.send 0 0 1 0 false none), hw.timingCell 0, 0, false⟩ }
      [(1, tickEv305), (2, touchEv305)] := by
    have hu : x305.uarchAt 1 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    have htick : Thread x305 (M.code r305) hw 0
        { ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next with
          owed := some ⟨.send 0 0 1 0 false none,
            (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
            (TCtl.init (M.code r305) 0).touchOf
              ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
              (.send 0 0 1 0 false none), hw.timingCell 0, 0, true⟩ }
        [(2, touchEv305)] := by
      rw [show touchEv305 = .touch 0 (hw.timingCell 0)
          (hw.touch (x305.uarchAt 2 (hw.timingCell 0)) (.send 0 0 1 0 false none)
            ((TCtl.init (M.code r305) 0).touchOf
              ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
              (.send 0 0 1 0 false none))) from by
        simp only [touchEv305, tcell 0, htouch]]
      exact @Thread.touch x305 (M.code r305) hw 0 _ ⟨.send 0 0 1 0 false none,
            (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
            (TCtl.init (M.code r305) 0).touchOf
              ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
              (.send 0 0 1 0 false none), hw.timingCell 0, 0, true⟩ 2 [] rfl rfl
            (Thread.done _)
    rw [show tickEv305 = .tick 0 (hw.dur (.send 0 0 1 0 false none) 0
        ((TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none))) false from by
      simp only [tickEv305, hdur]]
    exact @Thread.tick x305 (M.code r305) hw 0 _ ⟨.send 0 0 1 0 false none,
          (TCtl.init (M.code r305) 0).view (.send 0 0 1 0 false none),
          (TCtl.init (M.code r305) 0).touchOf
            ((TCtl.init (M.code r305) 0).atJoin (M.code r305).joinAt).next
            (.send 0 0 1 0 false none), hw.timingCell 0, 0, false⟩ 1
          [(2, touchEv305)] rfl rfl hu htick
  exact Thread.emit 0 0 rfl hinstr hemits hdom hrest

/-- NV:307: a refused well-formed text breaking the flow leg over B. -/
theorem k3m1_nv307 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r305 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ¬ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level := by
  obtain ⟨h, hplat, -, -, -, hblindH, -, -, -, -, -, -, hdurEq, htouchEq, -, htcellEq,
    hholds⟩ := refHwExists
  have hdur : ∀ ins w v, h.dur ins w v = 1 := fun ins w v => by simp only [hdurEq]
  have htouch : ∀ w ins t, h.touch w ins t = 0 := fun w ins t => by simp only [htouchEq]
  have htcell : ∀ d, h.timingCell d = 0 := fun d => by simp only [htcellEq]
  have hrows : M.rowsHold r305 h := by
    refine ⟨?_, hplat, ?_⟩
    · intro i hi
      rw [r305_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · have hmem7 : (7 : Nat) ∈ [3, 5, 7, 10, 12, 15] :=
          List.mem_cons_of_mem 3 (List.mem_cons_of_mem 5 List.mem_cons_self)
        exact hholds 7 hmem7
      · have hmem3 : (3 : Nat) ∈ [3, 5, 7, 10, 12, 15] := List.mem_cons_self
        exact hholds 3 hmem3
    · have hos : osOfText r305 = 0 := by
        show osOfText (printTextOf [] r305S) = 0
        rw [osOfText_printTextOf r305_declPrintable r305_textOk r305_ne]
        rfl
      rw [hblindH, hos]
      rfl
  have hthread : Thread x305 (M.code r305) h 0 (TCtl.init (M.code r305) 0)
      [(0, sendEv305), (1, tickEv305), (2, touchEv305)] :=
    thread305 hE hdur htouch htcell
  have hpre : ∀ j c₀ hs, x305.event j = some (.preempt c₀ 0 hs) →
      ∀ p ∈ [(0, sendEv305), (1, tickEv305), (2, touchEv305)], j < p.1 →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
        x305.event k = some .crash :=
    fun j c₀ hs hj => (no305_preempt hj).elim
  have hpre2 : ∀ j c₀ hs, x305.event j = some (.preempt c₀ 0 hs) →
      ∀ p ∈ [(0, sendEv305), (1, tickEv305), (2, touchEv305)], p.1 < j →
      (∀ q ∈ [(0, sendEv305), (1, tickEv305), (2, touchEv305)], p.1 < q.1 → q.1 < j →
        ∃ m, q.2 = .recv 0 m) →
      (∃ m, p.2 = .recv 0 m) ∨ p.2 = .crash ∨ (∃ cell w, p.2 = .touch 0 cell w) ∨
        (∃ pc n cell w sc ds, p.2 = .spec 0 pc n cell w sc ds) ∨
        ∃ pc r v h, p.2 = .glitch 0 pc r v h :=
    fun j c₀ hs hj => (no305_preempt hj).elim
  have houtside : ∀ c, (M.decl r305).outside c = false := by
    intro c
    show (Decl.ofText (printTextOf [] r305S)).outside c = false
    rw [decl_outside_printTextOf r305_declPrintable r305_textOk r305_ne]
    rfl
  have hx305 : M.execsB r305 h x305 := by
    refine ⟨⟨ofList_wellFormed evs305 _ no305_sw, ?_, runtime305,
      fun i l v hi => (no305_fault hi).elim,
      fun i hi => (no305_crash hi).elim, fun _ => mca305,
      fun i cell w hi => (no305_noise hi).elim,
      fun i l hi => (no305_writeBack hi).elim, ?_, rfl⟩,
      ?_, fun i c m hi => (no305_recv hi).elim,
      fun i hh e a d hi => (no305_access hi).elim,
      fun i l v hi => (no305_fault hi).elim,
      fun i c base size gen owner label kind purpose du ly hi =>
        (no305_alloc hi).elim⟩
    · funext c
      show (fun _ => 0) c = domainsOfText r305 c
      show (0 : Nat) = domainsOfText (printTextOf [] r305S) c
      rw [domainsOfText_printTextOf r305_declPrintable r305_textOk r305_ne]
      rfl
    · intro c
      by_cases hc : c = 0
      · subst hc
        exact ⟨[(0, sendEv305), (1, tickEv305), (2, touchEv305)], eventsOf305_zero,
          fun _ => ⟨hthread, fun hne => absurd rfl hne, hpre, hpre2⟩,
          fun ht => absurd ht (by rw [houtside 0]; exact Bool.false_ne_true)⟩
      · have hpreC : ∀ j c₀ hs, x305.event j = some (.preempt c₀ c hs) →
            ∀ p ∈ ([] : List (Nat × Ev)), j < p.1 →
            (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ ∃ k, j < k ∧ k < p.1 ∧
              x305.event k = some .crash :=
          fun j c₀ hs hj => (no305_preempt hj).elim
        have hpreC2 : ∀ j c₀ hs, x305.event j = some (.preempt c₀ c hs) →
            ∀ p ∈ ([] : List (Nat × Ev)), p.1 < j →
            (∀ q ∈ ([] : List (Nat × Ev)), p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
            (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨
              (∃ cell w, p.2 = .touch c cell w) ∨
              (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨
              ∃ pc r v h, p.2 = .glitch c pc r v h :=
          fun j c₀ hs hj => (no305_preempt hj).elim
        exact ⟨[], eventsOf305_ne hc,
          fun _ => ⟨Thread.done _, fun _ p hp => absurd hp List.not_mem_nil, hpreC,
            hpreC2⟩,
          fun ht => absurd ht (by rw [houtside c]; exact Bool.false_ne_true)⟩
    · show none = durableOfText r305
      show none = durableOfText (printTextOf [] r305S)
      rw [durableOfText_printTextOf r305_declPrintable r305_textOk r305_ne]
      rfl
  refine ⟨r305, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r305_wellFormed, hrows, ?_⟩
  intro hfk
  have hpcInit : (TCtl.init (M.code r305) 0).pc = 0 := by
    simp only [TCtl.init, r305_entry hE]
  have hinstr : (M.code r305).instr (TCtl.init (M.code r305) 0).pc =
      some (.send 0 0 1 0 false none) := by
    rw [hpcInit, r305_code hE]
    simp only [↓reduceIte]
  have hemits0 : Emits x305 h (fun ins' => h.dur ins' 0
        ((TCtl.init (M.code r305) 0).view ins')) 0 0
      (TCtl.init (M.code r305) 0) (.send 0 0 1 0 false none)
      (.send 0 ⟨(TCtl.init (M.code r305) 0).reg 0,
        joinLabel (joinLabel (joinLabel 1 ((TCtl.init (M.code r305) 0).lab 0))
          (if false && (TCtl.init (M.code r305) 0).rel 0
            then 0 else (TCtl.init (M.code r305) 0).lab 0))
        ((TCtl.init (M.code r305) 0).ctlLab),
        (TCtl.init (M.code r305) 0).reg 0⟩ 0 false none)
      (TCtl.init (M.code r305) 0).next :=
    Emits.send 0 0 1 0 false none none rfl
  rw [show (TCtl.init (M.code r305) 0).reg 0 = 0 from rfl,
    show (TCtl.init (M.code r305) 0).lab 0 = 0 from rfl,
    show (TCtl.init (M.code r305) 0).rel 0 = false from rfl,
    show (TCtl.init (M.code r305) 0).ctlLab = 0 from rfl] at hemits0
  simp only [joinLabel, Nat.or_zero, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hemits0
  have hemits : Emits x305 h (fun ins' => h.dur ins' 0
        ((TCtl.init (M.code r305) 0).view ins')) 0 0
      (TCtl.init (M.code r305) 0) (.send 0 0 1 0 false none) sendEv305
      (TCtl.init (M.code r305) 0).next := hemits0
  have hvisits : ShadowVisits x305 (M.code r305) h 0 (TCtl.init (M.code r305) 0)
      Shadow.empty [(0, sendEv305), (1, tickEv305), (2, touchEv305)]
      (TCtl.init (M.code r305) 0) Shadow.empty
      [(0, sendEv305), (1, tickEv305), (2, touchEv305)] :=
    ShadowVisits.here hthread
  have hfl : Flows ((Shadow.empty.at (TCtl.init (M.code r305) 0).pc).sendLab 0 0 1 false
      ((TCtl.init (M.code r305) 0).rel 0)) 0 :=
    hfk.1 x305 hx305 0 [(0, sendEv305), (1, tickEv305), (2, touchEv305)]
      (TCtl.init (M.code r305) 0) Shadow.empty 0 sendEv305
      [(1, tickEv305), (2, touchEv305)] (.send 0 0 1 0 false none) 0
      (TCtl.init (M.code r305) 0).next (houtside 0) eventsOf305_zero hvisits rfl
      hinstr hemits
  have hsendlab : ((Shadow.empty (α := Nat)).at (TCtl.init (M.code r305) 0).pc).sendLab 0 0 1 false
      ((TCtl.init (M.code r305) 0).rel 0) = 1 := by
    simp only [Shadow.sendLab, Shadow.at, Shadow.ctlLab, Shadow.empty, TCtl.init,
      List.filter_nil, List.foldl_nil, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Nat.or_zero, Nat.zero_or]
  rw [hsendlab] at hfl
  exact absurd hfl (by decide)

end Gabbro.Core.Goal.M1.RefNamed
