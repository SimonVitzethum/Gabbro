module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed5.Prob34TextG
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase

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
  unfold ev34val
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · split
      · exact Or.inr (Or.inr (Or.inl rfl))
      · split
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · split
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          · split
            · exact Or.inr (Or.inr (Or.inl rfl))
            · split
              · exact Or.inr (Or.inl rfl)
              · split
                · exact Or.inr (Or.inr (Or.inl rfl))
                · by_cases hm0 : (i - 8) % 5 = 0
                  · rw [hm0]
                    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                  · by_cases hm1 : (i - 8) % 5 = 1
                    · rw [hm1]
                      exact Or.inr (Or.inl rfl)
                    · by_cases hm2 : (i - 8) % 5 = 2
                      · rw [hm2]
                        exact Or.inr (Or.inr (Or.inl rfl))
                      · by_cases hm3 : (i - 8) % 5 = 3
                        · rw [hm3]
                          exact Or.inr (Or.inl rfl)
                        · have hm4 : (i - 8) % 5 = 4 := by
                            have hlt : (i - 8) % 5 < 5 :=
                              Nat.mod_lt _ (Nat.zero_lt_succ 4)
                            cases h : (i - 8) % 5 with
                            | zero => exact absurd h hm0
                            | succ n =>
                              cases n with
                              | zero => exact absurd h hm1
                              | succ n =>
                                cases n with
                                | zero => exact absurd h hm2
                                | succ n =>
                                  cases n with
                                  | zero => exact absurd h hm3
                                  | succ n =>
                                    cases n with
                                    | zero => rfl
                                    | succ n =>
                                      rw [h] at hlt
                                      exact absurd hlt
                                        (Nat.not_lt_of_le (Nat.le_add_left 5 n))
                          rw [hm4]
                          exact Or.inr (Or.inr (Or.inl rfl))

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

theorem no34_alloc {v n i c b s g o l p du shp : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)}
    (hi : (x34 v n).event i = some (.alloc c b s g o l k p du ly shp)) : False := by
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

theorem no34_drainDev {v n i l : Nat} (hi : (x34 v n).event i = some (.drainDev l)) :
    False := by
  obtain ⟨-, he⟩ := x34_event_cases hi
  rcases ev34val_cases5 v i with h | h | h | h | h | h <;> rw [h] at he <;>
    simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
      reduceCtorEq] at he

theorem no34_devWrite {v n i : Nat} {hh : Handle} {e : Event}
    (hi : (x34 v n).event i = some (.devWrite hh e)) :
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
      ⟨hlt, hor⟩ | ⟨_, _, _, _, _, _, -, -, -, -, hlt, -, -, -⟩ |
      ⟨_, _, _, _, -, -, -, -, hlt, -, -, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, -, -, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, hlt, -, -, -⟩ | hdrain
    · exact hlt
    · exact h.1
    · exact hlt
    · exact hlt
    · exact hlt
    · exact hlt
    · exact hlt
    · exact hlt
    · exact hlt
    · obtain ⟨h', e', l', hnew, -⟩ := hdrain
      exact hnew.2.2.2.1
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
    · obtain ⟨h', e', l', hnew, -⟩ := hdrain
      exact hnew.2.2.2.1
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
      ⟨c, hh, d, sz, aa, shp, c2, b, s, g, o, l, k, p, du, ly, hi, _, ⟨_, _, _, _, _, _, _, _, _⟩,
        shp2, hj, _, _⟩ | ⟨c, q, m, hi, hj, hq⟩ | ⟨hi, e, hj⟩ | ⟨c, c', lw, hi, hj⟩ | hdrain⟩
    · exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · exact Or.inr (Or.inl ⟨c, c', p, hi, hj⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e, hi, hj, he⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e, hi, hj, he⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨c, hh, d, shp, hi⟩, c2, b, s, g, o, l, k, p, du, ly, shp2, hj⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, q, m, hi, hj, hq⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, e, hj⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', lw, hi, hj⟩)))))))
    · obtain ⟨h', e', l', hnew, -⟩ := hdrain
      obtain ⟨-, he⟩ := x34_event_cases hnew.1
      rcases ev34val_cases5 v i with h2 | h2 | h2 | h2 | h2 | h2 <;> rw [h2] at he <;>
        simp only [askEv34, tickEv34, touchEv34, recvEv34, tickTEv34, sendEv34,
          reduceCtorEq] at he
  · intro k i hk _
    exact (no34_crash hk).elim
  · intro k j hk _
    exact (no34_crash hk).elim
  · intro i j h
    exact x34_hb_lt h

/-- The runtime of a prefix execution: no allocation, access, lock, join or
    crash occurs. -/
theorem runtime34 (v n : Nat) : Runtime (x34 v n) := by
  have hnoAlloc : ∀ {k c b s g o l p du shp : Nat} {kk : CellKind}
      {ly : Nat → Option (Nat × Nat)},
      (x34 v n).event k = some (.alloc c b s g o l kk p du ly shp) → False :=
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
      obtain ⟨c, du, ly, shp, ha⟩ := hc
      exact (hnoAlloc ha).elim, fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 hc1 =>
    by obtain ⟨c, du, ly, shp, ha⟩ := hc1; exact (hnoAlloc ha).elim⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ _ _ _ ha _ =>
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


end Gabbro.Core.Goal.M1.RefNamed
