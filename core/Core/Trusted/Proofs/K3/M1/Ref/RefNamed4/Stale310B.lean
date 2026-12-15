module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Stale309Text
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The B execution of the stale-answer text (NV:310): sixteen events of context
  `0` — a constant, an ask, the first answer, a take, the payload read, the
  second answer, a second take, and the store of the register that still
  depends on the first answer.
-/

/-- A tick of duration `1` not reading arrival. -/
def tickEv310 : Ev := .tick 0 1 false

/-- A tick of duration `1` reading arrival (a take). -/
def tickTEv310 : Ev := .tick 0 1 true

/-- A touch of timing cell `0` leaving it in state `0`. -/
def touchEv310 : Ev := .touch 0 0 0

/-- The ask of question `7`. -/
def askEv310 : Ev := .ask 0 7

/-- The first answer to question `7`, as a B message: payload `1`. -/
def recvAEv310 : Ev := .recv 0 ⟨7, 0, 1⟩

/-- The second answer to question `7`, as a B message: payload `2`. -/
def recvBEv310 : Ev := .recv 0 ⟨7, 0, 2⟩

/-- The store through the initial handle: value `1` at word `0`, relaxed. -/
def accessEv310 : Ev :=
  .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1

/-- The sixteen events of the stale run over B. -/
def evs310 : List Ev :=
  [tickEv310, touchEv310, askEv310, tickEv310, touchEv310, recvAEv310, tickTEv310,
    touchEv310, tickEv310, touchEv310, recvBEv310, tickTEv310, touchEv310, accessEv310,
    tickEv310, touchEv310]

/-- The stale execution over B. -/
def x310 : Execution := Execution.ofList evs310 (fun _ => 0) none

/-- Every event of the list is one of its sixteen events. -/
theorem evs310_cases {i : Nat} {e : Ev} (h : evs310[i]? = some e) :
    e = tickEv310 ∨ e = touchEv310 ∨ e = askEv310 ∨ e = tickEv310 ∨ e = touchEv310 ∨
    e = recvAEv310 ∨ e = tickTEv310 ∨ e = touchEv310 ∨ e = tickEv310 ∨ e = touchEv310 ∨
    e = recvBEv310 ∨ e = tickTEv310 ∨ e = touchEv310 ∨ e = accessEv310 ∨
    e = tickEv310 ∨ e = touchEv310 := by
  have hm : e ∈ evs310 := List.mem_of_getElem? h
  simp only [evs310, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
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
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))

theorem no310_alloc {i c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : evs310[i]? = some (.alloc c b s g o l k p du ly)) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_crash {i : Nat} (hi : evs310[i]? = some .crash) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_fault {i l v : Nat} (hi : evs310[i]? = some (.fault l v)) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_noise {i cell w : Nat} (hi : evs310[i]? = some (.noise cell w)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_writeBack {i l : Nat} (hi : evs310[i]? = some (.writeBack l)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_lockWait {i c l : Nat} (hi : evs310[i]? = some (.lockWait c l)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_lockAcquire {i c l r : Nat} (hi : evs310[i]? = some (.lockAcquire c l r)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_join {i c c' : Nat} (hi : evs310[i]? = some (.join c c')) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_spawn {i c c' d : Nat} (hi : evs310[i]? = some (.spawn c c' d)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_preempt {i c c' : Nat} {hs : List Handle}
    (hi : evs310[i]? = some (.preempt c c' hs)) : False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

theorem no310_switch {i c d : Nat} (hi : evs310[i]? = some (.switchDomain c d)) :
    False := by
  have hc := evs310_cases hi
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [tickEv310, tickTEv310, touchEv310, askEv310, recvAEv310, recvBEv310,
      accessEv310, reduceCtorEq] at h

/-- The only access of the stale execution is its store at index `13`. -/
theorem access310_cases {j : Nat} {h : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hj : x310.event j = some (.access h e a d)) :
    j = 13 ∧ e.rf = none ∧ e.kind = .write ∧ e.order = .rlx ∧ e.ctx = 0 ∧ e.value = 1 := by
  have hj16 : j < 16 := (List.getElem_of_getElem? hj).1
  interval_cases j
  · rw [show x310.event 0 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 1 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 2 = some askEv310 from rfl] at hj; cases hj
  · rw [show x310.event 3 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 4 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 5 = some recvAEv310 from rfl] at hj; cases hj
  · rw [show x310.event 6 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 7 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 8 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 9 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 10 = some recvBEv310 from rfl] at hj; cases hj
  · rw [show x310.event 11 = some tickTEv310 from rfl] at hj; cases hj
  · rw [show x310.event 12 = some touchEv310 from rfl] at hj; cases hj
  · rw [show x310.event 13 = some accessEv310 from rfl] at hj
    simp only [accessEv310, Ev.access.injEq, Option.some.injEq] at hj
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hj
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [show x310.event 14 = some tickEv310 from rfl] at hj; cases hj
  · rw [show x310.event 15 = some touchEv310 from rfl] at hj; cases hj

/-- Every happens-before edge of the stale execution goes forward in the index
    order: program order does, and every synchronisation clause carries its
    forward index inequality. -/
theorem x310_hb_lt {a b : Nat} (h : Hb x310 a b) : a < b := by
  induction h with
  | po h => exact (ofList_po evs310 (fun _ => 0) a b).mp h |>.1
  | sw h =>
    rcases h with ⟨_, _, _, _, _, _, _, _, hi, hj, -, -, -, -, _, hlt⟩ |
      h | ⟨c, c', d, e, hlt, -, -, -, -⟩ | ⟨c, c', -, -, hlt⟩ |
      ⟨hlt, hor⟩
    · exact hlt
    · exact h.1
    · exact hlt
    · exact hlt
    · exact hlt
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

/-- The stale execution is well formed. -/
theorem x310_wellFormed : x310.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    show ((evs310[i]?).isSome = true ↔ i < evs310.length)
    constructor
    · intro h
      by_contra hc
      have hc' : evs310.length ≤ i := not_lt.mp hc
      rw [List.getElem?_eq_none_iff.mpr hc'] at h
      cases h
    · intro h
      have hne : evs310[i]? ≠ none := by
        intro he
        rw [List.getElem?_eq_none_iff] at he
        exact absurd he (not_le.mpr h)
      cases h' : evs310[i]? with
      | none => exact absurd h' hne
      | some _ => rfl
  · intro i j e1 e2 h he1 he2
    have hb := (ofList_po evs310 (fun _ => 0) i j).mp h
    obtain ⟨_, a, b, ha, hb2, hctx, _, _⟩ := hb
    have ha' : e1 = a := Option.some_inj.mp (he1 ▸ ha)
    have hb' : e2 = b := Option.some_inj.mp (he2 ▸ hb2)
    rw [ha', hb']
    exact hctx
  · intro i h
    exact absurd ((ofList_po evs310 (fun _ => 0) i i).mp h).1 (Nat.lt_irrefl i)
  · intro i j k h1 h2
    have hb1 := (ofList_po evs310 (fun _ => 0) i j).mp h1
    have hb2 := (ofList_po evs310 (fun _ => 0) j k).mp h2
    obtain ⟨lt1, a, b, ha, hb, hctx, hfa, _⟩ := hb1
    obtain ⟨lt2, c, d, hc, hd, hctx2, _, hfd⟩ := hb2
    rw [hc] at hb
    have hbc : c = b := Option.some_inj.mp hb
    subst hbc
    exact (ofList_po evs310 (fun _ => 0) i k).mpr
      ⟨Nat.lt_trans lt1 lt2, a, d, ha, hd, hctx.trans hctx2, hfa, hfd⟩
  · intro i j e1 e2 hne he1 he2 hctx hf1 hf2
    by_cases h : i < j
    · exact Or.inl ((ofList_po evs310 (fun _ => 0) i j).mpr ⟨h, e1, e2, he1, he2, hctx, hf1, hf2⟩)
    · have h' : j < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      exact Or.inr ((ofList_po evs310 (fun _ => 0) j i).mpr ⟨h', e2, e1, he2, he1, hctx.symm, hf2, hf1⟩)
  · intro i j e1 e2 h he1 he2
    have hb := (ofList_po evs310 (fun _ => 0) i j).mp h
    obtain ⟨_, a, b, ha, hb2, _, hfa, hfb⟩ := hb
    have ha' : e1 = a := Option.some_inj.mp (he1 ▸ ha)
    have hb' : e2 = b := Option.some_inj.mp (he2 ▸ hb2)
    rw [ha', hb']
    cases ha
    cases hb2
    exact ⟨hfa, hfb⟩
  · intro i j h
    simp only [x310, ofList_event] at h ⊢
    rcases h with ⟨_, ⟨c, c', l, rank, hi, hj, _⟩ | ⟨c, c', p, hi, hj⟩ | ⟨c, d, hh, a, e, hi, hj, he⟩ | ⟨⟨e, hi⟩, hj⟩ | ⟨c, d, hh, e, hi, hj, he⟩ |
      ⟨c, hh, d, sz, aa, c2, b, s, g, o, l, k, p, du, ly, hi, _, ⟨_, _, _, _, _, _, _, _, _⟩, hj, _, _⟩ | ⟨c, q, m, hi, hj, hq⟩ | ⟨hi, e, hj⟩ | ⟨c, c', lw, hi, hj⟩⟩
    · exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · exact Or.inr (Or.inl ⟨c, c', p, hi, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e, hi, hj, he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e, hi, hj, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, hh, d, hi⟩, c2, b, s, g, o, l, k, p, du, ly, hj⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hi, hj, hq⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, e, hj⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, c', lw, hi, hj⟩)))))))
  · intro k i hk _
    exact (no310_crash hk).elim
  · intro k j hk _
    exact (no310_crash hk).elim
  · intro i j h
    exact x310_hb_lt h

/-- No event of the stale execution is sequentially consistent. -/
theorem no310_sc {k : Nat} (hk : x310.IsSc k) : False := by
  obtain ⟨hh, e, a, d, hi, ho⟩ := hk
  obtain ⟨-, -, -, hord, -, -⟩ := access310_cases hi
  rw [hord] at ho
  cases ho

/-- The runtime of the stale execution: the only access is a relaxed write
    reading from nothing, and no allocation, lock, join or crash occurs. -/
theorem runtime310 : Runtime x310 := by
  have hnoAlloc : ∀ {k : Nat} {c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      x310.event k = some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => no310_alloc hk
  have hnoCrash : ∀ {k : Nat}, x310.event k = some .crash → False :=
    fun hk => no310_crash hk
  have hnoWait : ∀ {k : Nat} {c l : Nat},
      x310.event k = some (.lockWait c l) → False :=
    fun hk => no310_lockWait hk
  have hnoJoin : ∀ {k : Nat} {c c' : Nat},
      x310.event k = some (.join c c') → False :=
    fun hk => no310_join hk
  have hnoAcq : ∀ {k : Nat} {c l r : Nat},
      x310.event k = some (.lockAcquire c l r) → False :=
    fun hk => no310_lockAcquire hk
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ ha _ =>
      (hnoAlloc ha).elim,
    fun j hh e a d i hj hrf => by
      obtain ⟨-, hrfl, -, -, -, -⟩ := access310_cases hj
      rw [hrfl] at hrf; cases hrf,
    fun j hh e a d w hj hrf => by
      obtain ⟨-, hrfl, -, -, -, -⟩ := access310_cases hj
      rw [hrfl] at hrf; cases hrf,
    fun i j c c' l r r' _ hi => (hnoAcq hi).elim,
    fun j hh e a d hj hwk _ => by
      obtain ⟨-, -, hkind, -, -, -⟩ := access310_cases hj
      exact (hwk hkind).elim,
    fun k i hk => (hnoCrash hk).elim,
    fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => (no310_sc hi).elim,
      fun i j hi _ _ => (no310_sc hi).elim,
      fun j hh e a d w v hj ho => by
        obtain ⟨-, -, -, hord, -, -⟩ := access310_cases hj
        rw [hord] at ho; cases ho⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩

/-- With no outside context, the stale execution is multi-copy atomic: no event
    is sequentially consistent or an outside write. -/
theorem mca310 {outside : Ctx → Bool} (hout : ∀ c, outside c = false) :
    x310.MultiCopyAtomic outside := by
  have hnoSc : ∀ k, ¬ x310.IsScOrOutside outside k := by
    intro k hk
    rcases hk with hk | hk
    · exact no310_sc hk
    · obtain ⟨hh, e, a, d, hi, -, ho⟩ := hk
      obtain ⟨-, -, -, -, hctx, -⟩ := access310_cases hi
      rw [hctx, hout 0] at ho
      cases ho
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi _ _ => (hnoSc i hi).elim, fun i j hi _ _ => (hnoSc i hi).elim, ?_, ?_⟩
  · intro j hh e a d w v hj ho
    obtain ⟨-, -, -, hord, -, -⟩ := access310_cases hj
    rw [hord] at ho; cases ho
  · intro j hh e a d v hj ho
    obtain ⟨-, -, -, hord, -, -⟩ := access310_cases hj
    rw [hord] at ho; cases ho

/-- Context `0` is in domain `0` at every index of the stale execution. -/
theorem domainAt310 (i : Nat) : x310.DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (no310_switch hsw).elim
  · intro s c0 d' hsp
    exact (no310_spawn hsp).elim

/-- The event pairs of context `0` in the stale execution. -/
def pairs310 : List (Nat × Ev) :=
  [(0, tickEv310), (1, touchEv310), (2, askEv310), (3, tickEv310), (4, touchEv310),
    (5, recvAEv310), (6, tickTEv310), (7, touchEv310), (8, tickEv310), (9, touchEv310),
    (10, recvBEv310), (11, tickTEv310), (12, touchEv310), (13, accessEv310),
    (14, tickEv310), (15, touchEv310)]

/-- The events of a positive context in the stale execution: none. -/
theorem eventsOf310_ne {c : Ctx} (hc : c ≠ 0) : x310.EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  have hc16 := evs310_cases hi
  rcases hc16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [tickEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [touchEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [askEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [tickEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [touchEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [recvAEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [tickTEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [touchEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [tickEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [touchEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [recvBEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [tickTEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [touchEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [accessEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [tickEv310, reduceCtorEq] at hcr
  · rcases hdisj with ⟨hctx, -⟩ | hcr
    · rw [h] at hctx; exact absurd hctx.symm hc
    · rw [h] at hcr; simp only [touchEv310, reduceCtorEq] at hcr

/-- The events of context `0` in the stale execution are its sixteen events. -/
theorem eventsOf310_zero : x310.EventsOf 0 pairs310 := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evs310[a]? = some ea →
      evs310[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb x310 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    have hi16 : i < 16 := (List.getElem_of_getElem? hi).1
    interval_cases i
    · rw [show x310.event 0 = some tickEv310 from rfl] at hi; cases hi
      exact List.mem_cons_self
    · rw [show x310.event 1 = some touchEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [show x310.event 2 = some askEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rw [show x310.event 3 = some tickEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))
    · rw [show x310.event 4 = some touchEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · rw [show x310.event 5 = some recvAEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
    · rw [show x310.event 6 = some tickTEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · rw [show x310.event 7 = some touchEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · rw [show x310.event 8 = some tickEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
    · rw [show x310.event 9 = some touchEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self))))))))
    · rw [show x310.event 10 = some recvBEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
    · rw [show x310.event 11 = some tickTEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
    · rw [show x310.event 12 = some touchEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  List.mem_cons_self))))))))))
    · rw [show x310.event 13 = some accessEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
    · rw [show x310.event 14 = some tickEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    List.mem_cons_self))))))))))))
    · rw [show x310.event 15 = some touchEv310 from rfl] at hi; cases hi
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      List.mem_cons_self)))))))))))))
  · intro p hp
    simp only [pairs310, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi16 : i < 16 := by simpa [pairs310] using hi
    have hj16 : j < 16 := by simpa [pairs310] using hj
    interval_cases i <;> interval_cases j <;>
      first
        | (exfalso; omega)
        | exact hpo (by omega) rfl rfl rfl rfl rfl

end Gabbro.Core.Goal.M1.RefNamed
