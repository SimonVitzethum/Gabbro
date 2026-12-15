module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34TextG
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The prefix executions over B of the shared privacy/guessing body (NV:290/292
  kinds `3` and `4`): the ask, the answer with payload `v` at label `1`, the
  take, the payload read, then sends of `v` separated by jumps. Every prefix
  is well formed, satisfies the runtime, is multi-copy atomic, has context
  `0` in domain `0`, and extends the previous prefix.
-/

/-- An ask of question `0` by context `0`. -/
def askEv34 : Ev := .ask 0 0

/-- A tick of duration `1` not reading arrival. -/
def tickEv34 : Ev := .tick 0 1 false

/-- A tick of duration `1` reading arrival (the take). -/
def tickTEv34 : Ev := .tick 0 1 true

/-- A touch of timing cell `0` leaving it in state `0`. -/
def touchEv34 : Ev := .touch 0 0 0

/-- The answer to question `0` with payload `v` at label `1`. -/
def recvEv34 (v : Nat) : Ev := .recv 0 ⟨0, 1, v⟩

/-- The send of payload `v` on channel `0`, at label `1`. -/
def sendEv34 (v : Nat) : Ev := .send 0 ⟨0, 1, v⟩ 0 false none

/-- The event at index `i` of the shared run with answer payload `v`. -/
def ev34val (v i : Nat) : Ev :=
  if i = 0 then askEv34
  else if i = 1 then tickEv34
  else if i = 2 then touchEv34
  else if i = 3 then recvEv34 v
  else if i = 4 then tickTEv34
  else if i = 5 then touchEv34
  else if i = 6 then tickEv34
  else if i = 7 then touchEv34
  else match (i - 8) % 5 with
    | 0 => sendEv34 v
    | 1 => tickEv34
    | 2 => touchEv34
    | 3 => tickEv34
    | _ => touchEv34

/-- The first `n` events of the shared run with answer payload `v`. -/
def evs34 (v n : Nat) : List Ev := (List.range n).map (ev34val v)

/-- The prefix execution of length `n` with answer payload `v`. -/
def x34 (v n : Nat) : Execution := Execution.ofList (evs34 v n) (fun _ => 0) none

/-- The event pairs of context `0` in the prefix execution. -/
def pairs34 (v n : Nat) : List (Nat × Ev) :=
  (List.range n).map (fun i => (i, ev34val v i))

theorem ev34val_cases5 (v i : Nat) :
    ev34val v i = askEv34 ∨ ev34val v i = tickEv34 ∨ ev34val v i = touchEv34 ∨
    ev34val v i = recvEv34 v ∨ ev34val v i = tickTEv34 ∨ ev34val v i = sendEv34 v := by
  by_cases h8 : i < 8
  · interval_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · have hm : (i - 8) % 5 = 0 ∨ (i - 8) % 5 = 1 ∨ (i - 8) % 5 = 2 ∨
        (i - 8) % 5 = 3 ∨ (i - 8) % 5 = 4 := by
      have hlt := Nat.mod_lt (i - 8) (show 0 < 5 by omega)
      omega
    have h0 : ¬ i = 0 := by omega
    have h1 : ¬ i = 1 := by omega
    have h2 : ¬ i = 2 := by omega
    have h3 : ¬ i = 3 := by omega
    have h4 : ¬ i = 4 := by omega
    have h5 : ¬ i = 5 := by omega
    have h6 : ¬ i = 6 := by omega
    have h7 : ¬ i = 7 := by omega
    simp only [ev34val, h0, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
    rcases hm with hm | hm | hm | hm | hm <;> rw [hm]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem ev34val_ctx (v i : Nat) : (ev34val v i).ctx = 0 ∧ (ev34val v i).ofHw = false := by
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34] <;>
    exact ⟨rfl, rfl⟩

theorem x34_size (v n : Nat) : (x34 v n).size = n := by
  simp only [x34, ofList_size, evs34, List.length_map, List.length_range]

theorem x34_event_lt {v n i : Nat} (hi : i < n) :
    (x34 v n).event i = some (ev34val v i) := by
  show (evs34 v n)[i]? = some (ev34val v i)
  simp only [evs34, List.getElem?_map, List.getElem?_range, hi, ↓reduceIte, Option.map_some]

theorem x34_event_cases {v n i : Nat} {e : Ev} (hi : (x34 v n).event i = some e) :
    i < n ∧ e = ev34val v i := by
  have hlt : i < n := by
    have h := (List.getElem_of_getElem? hi).1
    simpa only [evs34, List.length_map, List.length_range] using h
  refine ⟨hlt, ?_⟩
  rw [x34_event_lt hlt] at hi
  exact (Option.some_inj.mp hi).symm

theorem no34_alloc {v n i c b s g o l p du : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : (x34 v n).event i = some (.alloc c b s g o l k p du ly)) : False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_crash {v n i : Nat} (hi : (x34 v n).event i = some .crash) : False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_fault {v n i l val : Nat} (hi : (x34 v n).event i = some (.fault l val)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_noise {v n i cell w : Nat} (hi : (x34 v n).event i = some (.noise cell w)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_writeBack {v n i l : Nat} (hi : (x34 v n).event i = some (.writeBack l)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_lockWait {v n i c l : Nat} (hi : (x34 v n).event i = some (.lockWait c l)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_lockAcquire {v n i c l r : Nat}
    (hi : (x34 v n).event i = some (.lockAcquire c l r)) : False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_join {v n i c c' : Nat} (hi : (x34 v n).event i = some (.join c c')) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_spawn {v n i c c' d : Nat} (hi : (x34 v n).event i = some (.spawn c c' d)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_preempt {v n i c c' : Nat} {hs : List Handle}
    (hi : (x34 v n).event i = some (.preempt c c' hs)) : False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_switch {v n i c d : Nat} (hi : (x34 v n).event i = some (.switchDomain c d)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_access {v n i : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat}
    (hi : (x34 v n).event i = some (.access hh e a d)) : False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_sc {v n k : Nat} (hk : (x34 v n).IsSc k) : False := by
  obtain ⟨hh, e, a, d, hi, -⟩ := hk
  exact no34_access hi

/-- Every happens-before edge of a prefix execution goes forward in the index
    order. -/
theorem x34_hb_lt {v n a b : Nat} (h : Hb (x34 v n) a b) : a < b := by
  induction h with
  | po h =>
    rename_i i j
    have h2 : (Execution.ofList (evs34 v n) (fun _ => 0) none).po i j := h
    rw [ofList_po] at h2
    exact h2.1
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

/-- A prefix execution is well formed. -/
theorem x34_wellFormed (v n : Nat) : (x34 v n).WellFormed := by
  show (Execution.ofList (evs34 v n) (fun _ => 0) none).WellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [ofList_event, ofList_size]
    constructor
    · intro h
      by_contra hc
      have hc' : (evs34 v n).length ≤ i := not_lt.mp hc
      rw [List.getElem?_eq_none_iff.mpr hc'] at h
      cases h
    · intro h
      have hne : (evs34 v n)[i]? ≠ none := by
        intro he
        rw [List.getElem?_eq_none_iff] at he
        exact absurd he (not_le.mpr h)
      cases h' : (evs34 v n)[i]? with
      | none => exact absurd h' hne
      | some _ => rfl
  · intro i j e1 e2 h he1 he2
    simp only [ofList_po, ofList_event] at h he1 he2
    obtain ⟨_, a, b, ha, hb2, hctx, _, _⟩ := h
    rw [he1] at ha
    rw [he2] at hb2
    have ha' : e1 = a := Option.some_inj.mp ha
    have hb' : e2 = b := Option.some_inj.mp hb2
    rw [ha', hb']
    exact hctx
  · intro i h
    rw [ofList_po] at h
    exact absurd h.1 (Nat.lt_irrefl i)
  · intro i j k h1 h2
    simp only [ofList_po] at h1 h2 ⊢
    obtain ⟨lt1, a, b, ha, hb, hctx, hfa, _⟩ := h1
    obtain ⟨lt2, c, d, hc, hd, hctx2, _, hfd⟩ := h2
    rw [hc] at hb
    have hbc : c = b := Option.some_inj.mp hb
    subst hbc
    exact ⟨Nat.lt_trans lt1 lt2, a, d, ha, hd, hctx.trans hctx2, hfa, hfd⟩
  · intro i j e1 e2 hne he1 he2 hctx hf1 hf2
    simp only [ofList_po, ofList_event] at he1 he2 ⊢
    by_cases h : i < j
    · exact Or.inl ⟨h, e1, e2, he1, he2, hctx, hf1, hf2⟩
    · have h' : j < i := lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)
      exact Or.inr ⟨h', e2, e1, he2, he1, hctx.symm, hf2, hf1⟩
  · intro i j e1 e2 h he1 he2
    simp only [ofList_po, ofList_event] at h he1 he2
    obtain ⟨_, a, b, ha, hb2, _, hfa, hfb⟩ := h
    rw [he1] at ha
    rw [he2] at hb2
    cases ha
    cases hb2
    exact ⟨hfa, hfb⟩
  · intro i j h
    simp only [ofList_event] at h ⊢
    rcases h with ⟨_, ⟨c, c', l, rank, hi, hj, _⟩ | ⟨c, c', p, hi, hj⟩ |
      ⟨c, d, hh, a, e, hi, hj, he⟩ | ⟨⟨e, hi⟩, hj⟩ | ⟨c, d, hh, e, hi, hj, he⟩ |
      ⟨c, hh, d, sz, aa, c2, b, s, g, o, l, k, p, du, ly, hi, _, ⟨_, _, _, _, _, _, _, _, _⟩,
        hj, _, _⟩ | ⟨c, q, m, hi, hj, hq⟩ | ⟨hi, e, hj⟩ | ⟨c, c', lw, hi, hj⟩⟩
    · exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · exact Or.inr (Or.inl ⟨c, c', p, hi, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e, hi, hj, he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e, hi, hj, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨c, hh, d, hi⟩, c2, b, s, g, o, l, k, p, du, ly, hj⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hi, hj, hq⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, e, hj⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', lw, hi, hj⟩)))))))
  · intro k i hk _
    exact (no34_crash hk).elim
  · intro k j hk _
    exact (no34_crash hk).elim
  · intro i j h
    exact x34_hb_lt h

/-- The runtime of a prefix execution: no allocation, access, lock, join or
    crash occurs. -/
theorem runtime34 (v n : Nat) : Runtime (x34 v n) := by
  have hnoAlloc : ∀ {k c b s g o l p du : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (x34 v n).event k = some (.alloc c b s g o l kk p du ly) → False :=
    fun hk => no34_alloc hk
  have hnoCrash : ∀ {k : Nat}, (x34 v n).event k = some .crash → False :=
    fun hk => no34_crash hk
  have hnoWait : ∀ {k c l : Nat},
      (x34 v n).event k = some (.lockWait c l) → False :=
    fun hk => no34_lockWait hk
  have hnoJoin : ∀ {k c c' : Nat},
      (x34 v n).event k = some (.join c c') → False :=
    fun hk => no34_join hk
  have hnoAcq : ∀ {k c l r : Nat},
      (x34 v n).event k = some (.lockAcquire c l r) → False :=
    fun hk => no34_lockAcquire hk
  have hnoAccess : ∀ {k : Nat} {hh : Handle} {e : Event} {a : Option Nat} {d : Nat},
      (x34 v n).event k = some (.access hh e a d) → False :=
    fun hk => no34_access hk
  refine ⟨⟨fun a b s g o l k p hc => by
      obtain ⟨c, du, ly, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ ha _ =>
      (hnoAlloc ha).elim,
    ?_, fun j hh e a d w hj hrf => (hnoAccess hj).elim,
    fun i j c c' l r r' _ hi => (hnoAcq hi).elim,
    fun j hh e a d hj hwk => (hnoAccess hj).elim,
    fun k i hk => (hnoCrash hk).elim,
    fun i j c c' l hi => (hnoWait hi).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ hw1 => (hnoWait hw1).elim,
    ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
      fun i j hi _ _ => (no34_sc hi).elim,
      fun i j hi _ _ => (no34_sc hi).elim,
      fun j hh e a d w v hj ho => (hnoAccess hj).elim⟩,
    fun j c c' hj => (hnoJoin hj).elim,
    fun a c l r ha => (hnoAcq ha).elim,
    fun w₁ w₂ c l hw1 => (hnoWait hw1).elim⟩
  intro j hh e a d i hj hrf
  exact (hnoAccess hj).elim

/-- With no outside context, a prefix execution is multi-copy atomic. -/
theorem mca34 {v n : Nat} {outside : Ctx → Bool} (hout : ∀ c, outside c = false) :
    (x34 v n).MultiCopyAtomic outside := by
  refine ⟨fun i j => i < j, fun i h => Nat.lt_irrefl i h, fun i j k h1 h2 => Nat.lt_trans h1 h2,
    fun i j hi _ _ => ?_, fun i j hi _ _ => ?_, ?_, ?_⟩
  · rcases hi with hi | hi
    · exact (no34_sc hi).elim
    · obtain ⟨hh, e, a, d, hacc, -, -⟩ := hi
      exact (no34_access hacc).elim
  · rcases hi with hi | hi
    · exact (no34_sc hi).elim
    · obtain ⟨hh, e, a, d, hacc, -, -⟩ := hi
      exact (no34_access hacc).elim
  · intro j hh e a d w v hj ho
    exact (no34_access hj).elim
  · intro j hh e a d v hj ho
    exact (no34_access hj).elim

/-- Context `0` is in domain `0` at every index of a prefix execution. -/
theorem domainAt34 (v n i : Nat) : (x34 v n).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, rfl⟩⟩
  · intro s d' _ hsw
    exact (no34_switch hsw).elim
  · intro s c0 d' hsp
    exact (no34_spawn hsp).elim

/-- The events of a positive context in a prefix execution: none. -/
theorem eventsOf34_ne {v n c : Ctx} (hc : c ≠ 0) : (x34 v n).EventsOf c [] := by
  refine ⟨?_, fun p hp => absurd hp List.not_mem_nil, List.Pairwise.nil⟩
  intro i e hi hdisj
  obtain ⟨-, rfl⟩ := x34_event_cases hi
  rcases hdisj with ⟨hctx, -⟩ | hcr
  · rw [(ev34val_ctx v i).1] at hctx
    exact absurd hctx.symm hc
  · rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at hcr <;>
      simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
        reduceCtorEq] at hcr

/-- The events of context `0` in a prefix execution are its prefix events. -/
theorem eventsOf34_zero (v n : Nat) : (x34 v n).EventsOf 0 (pairs34 v n) := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → (x34 v n).event a = some ea →
      (x34 v n).event b = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb (x34 v n) a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    refine Hb.po ?_
    show (Execution.ofList (evs34 v n) (fun _ => 0) none).po a b
    rw [ofList_po]
    exact ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi _
    obtain ⟨hin, rfl⟩ := x34_event_cases hi
    have hmem : (pairs34 v n)[i]? = some (i, ev34val v i) := by
      simp only [pairs34, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
        Option.map_some]
    exact List.mem_of_getElem? hmem
  · intro p hp
    obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
    have hin : i < n := by
      simpa only [pairs34, List.length_map, List.length_range] using hi
    have hgi : (pairs34 v n)[i]'hi = (i, ev34val v i) := by
      have h1 : (pairs34 v n)[i]? = some (i, ev34val v i) := by
        simp only [pairs34, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
          Option.map_some]
      rw [List.getElem?_eq_getElem hi] at h1
      exact Option.some_inj.mp h1
    rw [hgi] at hpi
    subst hpi
    exact ⟨x34_event_lt hin, Or.inl ⟨(ev34val_ctx v i).1, (ev34val_ctx v i).2⟩⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hin : i < n := by simpa only [pairs34, List.length_map, List.length_range] using hi
    have hjn : j < n := by simpa only [pairs34, List.length_map, List.length_range] using hj
    have hgi : (pairs34 v n)[i]'hi = (i, ev34val v i) := by
      have h1 : (pairs34 v n)[i]? = some (i, ev34val v i) := by
        simp only [pairs34, List.getElem?_map, List.getElem?_range, hin, ↓reduceIte,
          Option.map_some]
      rw [List.getElem?_eq_getElem hi] at h1
      exact Option.some_inj.mp h1
    have hgj : (pairs34 v n)[j]'hj = (j, ev34val v j) := by
      have h1 : (pairs34 v n)[j]? = some (j, ev34val v j) := by
        simp only [pairs34, List.getElem?_map, List.getElem?_range, hjn, ↓reduceIte,
          Option.map_some]
      rw [List.getElem?_eq_getElem hj] at h1
      exact Option.some_inj.mp h1
    rw [hgi, hgj]
    refine hpo hij (x34_event_lt hin) (x34_event_lt hjn) ?_ ?_ ?_
    · rw [(ev34val_ctx v i).1, (ev34val_ctx v j).1]
    · exact (ev34val_ctx v i).2
    · exact (ev34val_ctx v j).2

/-- The timing cell `0` is in state `0` before every event of a prefix
    execution. -/
theorem x34_uarch0 (v n : Nat) : ∀ i, i ≤ n → (x34 v n).uarchAt i 0 = 0 := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    have hfold : ((List.range i).foldl
        (fun w j => (((x34 v n).event j).bind Ev.setsCell).elim w
          (fun p => if p.1 = 0 then p.2 else w)) 0) = 0 := ih (by omega)
    show (x34 v n).uarchAt (i + 1) 0 = 0
    simp only [Execution.uarchAt, List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hfold]
    rw [x34_event_lt (show i < n by omega)]
    rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] <;>
      simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34, Ev.setsCell] <;>
      rfl

/-- Canonical hand-offs agree on indices below `n` for event functions that
    agree below `n`. -/
theorem canonicalHandoff_congr {a b : Nat → Option Ev} {n : Nat}
    (h : ∀ i, i < n → a i = b i) {i j : Nat} (hi : i < n) (hj : j < n) :
    canonicalHandoff a i j ↔ canonicalHandoff b i j := by
  have aux : ∀ {a b : Nat → Option Ev}, (∀ i, i < n → a i = b i) →
      canonicalHandoff a i j → canonicalHandoff b i j := by
    intro a b key hh
    obtain ⟨hlt, hdisj⟩ := hh
    refine ⟨hlt, ?_⟩
    rcases hdisj with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · obtain ⟨c, c', l, rank, e1, e2, hk⟩ := h1
      refine Or.inl ⟨c, c', l, rank, ?_, ?_, ?_⟩
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
      · intro k hk1 hk2
        rw [← key k (by omega)]
        exact hk k hk1 hk2
    · obtain ⟨c, c', p, e1, e2⟩ := h1
      refine Or.inr (Or.inl ⟨c, c', p, ?_, ?_⟩)
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, d, hh2, aa, e, e1, e2, he⟩ := h1
      refine Or.inr (Or.inr (Or.inl ⟨c, d, hh2, aa, e, ?_, ?_, he⟩))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨⟨e, e1⟩, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, ?_⟩, ?_⟩)))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, d, hh2, e, e1, e2, he⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh2, e, ?_, ?_, he⟩))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, hh2, d, sz, aa, c2, bb, s, g, o, l, kk, p, du, ly, e1, halt, hex, e2, hb1,
        hb2⟩ := h1
      obtain ⟨c', o', l', kk', p', d', ly', ea, haa⟩ := hex
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, hh2, d, sz, aa, c2, bb, s, g, o, l, kk, p, du, ly, ?_, halt,
          ⟨c', o', l', kk', p', d', ly', ?_, ?_⟩, ?_, hb1, hb2⟩)))))
      · rw [← key i hi]; exact e1
      · rw [← key aa (by omega)]; exact ea
      · intro a' c'' sz'' o'' l'' kk'' p'' d'' ly'' ha1 ha2
        rw [← key a' (by omega)]
        exact haa a' c'' sz'' o'' l'' kk'' p'' d'' ly'' ha1 ha2
      · rw [← key j hj]; exact e2
    · obtain ⟨c, q, m, e1, e2, hq⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, ?_, ?_, hq⟩))))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨e1, e, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, e, ?_⟩)))))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
    · obtain ⟨c, c', l, e1, e2⟩ := h1
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, ?_, ?_⟩)))))))
      · rw [← key i hi]; exact e1
      · rw [← key j hj]; exact e2
  exact ⟨aux h, aux (fun k hk => (h k hk).symm)⟩

/-- A prefix execution extends its predecessor. -/
theorem x34_extends_succ (v m : Nat) : (x34 v m).Extends (x34 v (m + 1)) := by
  have hev : ∀ i, i < m → (x34 v (m + 1)).event i = (x34 v m).event i := by
    intro i hi
    rw [x34_event_lt (Nat.lt_succ_of_lt hi), x34_event_lt hi]
  have hev' : ∀ i, i < (x34 v m).size → (x34 v (m + 1)).event i = (x34 v m).event i := by
    intro i hi
    rw [x34_size] at hi
    exact hev i hi
  refine ⟨by rw [x34_size, x34_size]; exact Nat.le_add_right m 1, rfl, hev', ?_⟩
  intro i j hi hj
  rw [x34_size] at hi hj
  have hpo : (x34 v (m + 1)).po i j ↔ (x34 v m).po i j := by
    show (Execution.ofList (evs34 v (m + 1)) (fun _ => 0) none).po i j ↔
      (Execution.ofList (evs34 v m) (fun _ => 0) none).po i j
    rw [ofList_po, ofList_po]
    constructor <;> rintro ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
    · have hai : i < m := hi
      have hbj : j < m := hj
      refine ⟨hlt, ea, eb, ?_, ?_, hctx, hfa, hfb⟩
      · have h1 := x34_event_lt (v := v) hai
        have h2 : (x34 v (m + 1)).event i = some ea := ha
        rw [h1] at h2
        have h3 : ea = ev34val v i := (Option.some_inj.mp h2).symm
        rw [← h3]
        exact x34_event_lt hai
      · have h1 := x34_event_lt (v := v) hbj
        have h2 : (x34 v (m + 1)).event j = some eb := hb
        rw [h1] at h2
        have h3 : eb = ev34val v j := (Option.some_inj.mp h2).symm
        rw [← h3]
        exact x34_event_lt hbj
    · refine ⟨hlt, ea, eb, ?_, ?_, hctx, hfa, hfb⟩
      · have h1 := x34_event_lt (v := v) hi
        have h2 : (x34 v m).event i = some ea := ha
        rw [h1] at h2
        have h3 : ea = ev34val v i := (Option.some_inj.mp h2).symm
        rw [← h3]
        exact x34_event_lt (Nat.lt_succ_of_lt hi)
      · have h1 := x34_event_lt (v := v) hj
        have h2 : (x34 v m).event j = some eb := hb
        rw [h1] at h2
        have h3 : eb = ev34val v j := (Option.some_inj.mp h2).symm
        rw [← h3]
        exact x34_event_lt (Nat.lt_succ_of_lt hj)
  refine ⟨hpo, ?_⟩
  have hh : ∀ k, k < m → (x34 v (m + 1)).event k = (x34 v m).event k := hev
  exact canonicalHandoff_congr hh hi hj

end Gabbro.Core.Goal.M1.RefNamed
