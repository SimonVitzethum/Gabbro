module

import Core.Trusted.Proofs.Code
public import Core.Lang.M0a.Proofs.NonVacuous.Race.Tag

/-
  Two key stores that keep the same keys meet the premise of determinism.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a
open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- `lineHw` with the key store `k`. -/
def lineK (k : Nat → Nat → Nat) : Hw := { hwZero with
  hash := Nat.pair, keyOf := k, mac := fun k d => ((Nat.unpair k).1 + (Nat.unpair k).2 * d) % 2 ^ 64 }

/-- `tagHw` with the key store `k`. -/
def storeHw (k : Nat → Nat → Nat) : Hw := goodHw (lineK k) false (fun _ => 0) (fun _ => 0)

/-- The places `0` and `8`, one for the other. -/
def swap (b : Nat) : Nat := if b = 0 then 8 else if b = 8 then 0 else b

theorem swap_swap (b : Nat) : swap (swap b) = b := by
  unfold swap
  split
  · next h => rw [if_neg (by omega), if_pos rfl, h]
  · split
    · next h => rw [if_pos rfl, h]
    · rfl

theorem swap_word {b : Nat} (h : b < 2 ^ 64) : swap b < 2 ^ 64 := by
  unfold swap
  split
  · omega
  · split
    · exact Nat.two_pow_pos 64
    · exact h

/-- A key store that keeps the keys of two places the other way round keeps what the rows ask of keys. -/
theorem swapped_ok : (lineK fun b g => Nat.pair (swap b) g).CryptoOk := by
  obtain ⟨h1, h2, h3⟩ := lineHw_ok
  refine ⟨fun d₁ d₂ b g x y z w => ?_, fun b g b' g' x y z w e => ?_, fun b g d d' x y n z w => ?_⟩
  · obtain ⟨b', g', u, v, e⟩ := h1 d₁ d₂ (swap b) g x y (swap_word z) w
    refine ⟨swap b', g', swap_word u, v, ?_⟩
    show lineHw.mac (Nat.pair (swap (swap b')) g') d₁ % 2 ^ 64 = _
    rw [swap_swap]
    exact e
  · obtain ⟨u, v⟩ := h2 (swap b) g (swap b') g' (swap_word x) y (swap_word z) w e
    exact ⟨by rw [← swap_swap b, u, swap_swap], v⟩
  · obtain ⟨b', g', u, v, e, f⟩ := h3 (swap b) g d d' (swap_word x) y n z w
    refine ⟨swap b', g', swap_word u, v, ?_, ?_⟩
    · show lineHw.mac (Nat.pair (swap (swap b')) g') d % 2 ^ 64 = _
      rw [swap_swap]
      exact e
    · show lineHw.mac (Nat.pair (swap (swap b')) g') d' % 2 ^ 64 ≠ _
      rw [swap_swap]
      exact f

theorem store_run1 {n : Nat} (hn : n = 0) (d : Decl) (h0 : d.outside 0 = false) (b : Nat) (hb : b ≤ 8) :
    ∃ L, codeRuns (tagCode n) d (storeHw Nat.pair)
    (Execution.ofList L (fun _ => 0) none (fun _ => 0)) ∧ L.all (fun e => homely e && e.ctx == 0) = true ∧
      toldOf 0 L = tagTold b ∧ L[2]? = some (.alloc 0 b 1 0 0 0 .key 0 1 (fun _ => none) 0) ∧
      (L.eraseIdx 2).all (fun | .alloc .. | .allocFresh .. => false | _ => true) = true := by
  have f : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal d u := fun h1 h2 hf => by
    rw [hf 0 h1 h0] at h2; cases h2
  refine ⟨_, ⟨_, _, .cons _ (.act (c := 0) (i := .const 1 1) (f rfl rfl) h0 rfl rfl rfl (.const 1 1))
    (.cons _ (.act (c := 0) (i := .alloc 0 1 0 1 0 (fun _ => none) false) (f rfl rfl) h0 rfl rfl rfl
      (.alloc 0 1 0 1 0 (fun _ => none) false b Nat.one_pos (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) (Nat.le_trans (Nat.add_le_add_right hb 1) (Nat.le_of_ble_eq_true rfl))
        (fun _ _ h => by cases h) (Hw.inPool_none rfl)))
    (.cons _ (.act (c := 0) (i := .mac 2 0 3 n) (f rfl rfl) h0 rfl rfl rfl (.mac 2 0 3 n))
    (.cons _ (.act (c := 0) (i := .send 4 2 0 0 false none) (f rfl rfl) h0 rfl rfl rfl (.send 4 2 0 0 false none))
      (.refl _)))), rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · subst hn
    exact Eq.refl (tagTold b)
  · subst hn
    exact Eq.refl (some (Axiomatic.Ev.alloc 0 b 1 0 0 0 .key 0 1 (fun _ => none) 0))
  · subst hn
    exact Eq.refl true

theorem store_run2 {n : Nat} (hn : n = 0) (d : Decl) (h0 : d.outside 0 = false)  :
    ∃ L, codeRuns (tagCode n) d (storeHw fun b g => Nat.pair (swap b) g)
    (Execution.ofList L (fun _ => 0) none (fun _ => 0)) ∧ L.all (fun e => homely e && e.ctx == 0) = true ∧
      toldOf 0 L = tagTold 8 ∧ L[2]? = some (.alloc 0 8 1 0 0 0 .key 0 1 (fun _ => none) 0) ∧
      (L.eraseIdx 2).all (fun | .alloc .. | .allocFresh .. => false | _ => true) = true := by
  have f : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal d u := fun h1 h2 hf => by
    rw [hf 0 h1 h0] at h2; cases h2
  refine ⟨_, ⟨_, _, .cons _ (.act (c := 0) (i := .const 1 1) (f rfl rfl) h0 rfl rfl rfl (.const 1 1))
    (.cons _ (.act (c := 0) (i := .alloc 0 1 0 1 0 (fun _ => none) false) (f rfl rfl) h0 rfl rfl rfl
      (.alloc 0 1 0 1 0 (fun _ => none) false 8 Nat.one_pos (fun _ h => by cases h) (fun _ _ h => by cases h)
        (fun _ h => by cases h) (Nat.le_trans (Nat.le_refl 9) (Nat.le_of_ble_eq_true rfl))
        (fun _ _ h => by cases h) (Hw.inPool_none rfl)))
    (.cons _ (.act (c := 0) (i := .mac 2 0 3 n) (f rfl rfl) h0 rfl rfl rfl (.mac 2 0 3 n))
    (.cons _ (.act (c := 0) (i := .send 4 2 0 0 false none) (f rfl rfl) h0 rfl rfl rfl (.send 4 2 0 0 false none))
      (.refl _)))), rfl⟩, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · subst hn
    exact Eq.refl (tagTold 8)
  · subst hn
    exact Eq.refl (some (Axiomatic.Ev.alloc 0 8 1 0 0 0 .key 0 1 (fun _ => none) 0))
  · subst hn
    exact Eq.refl true

/-- **What the leg asks can be met**: two machines that keep every row and differ in their key stores, one key made at
    two places, and all the inputs alike. -/
theorem keys_agree_satisfiable (d : Decl) (h0 : d.outside 0 = false) : ∃ h h' : Hw,
    (∀ i, _root_.Gabbro.Core.Kept i → (catalogue i).holds h) ∧
    (∀ i, _root_.Gabbro.Core.Kept i → (catalogue i).holds h') ∧ h.cpuFaults = false ∧ h'.cpuFaults = false ∧
    h.keyOf ≠ h'.keyOf ∧ h.hash = h'.hash ∧ h.mac = h'.mac ∧ ∃ x y,
      codeRuns (tagCode 0) d h x ∧ codeRuns (tagCode 0) d h' y ∧
      (∃ θ, InputsAgree d.outside x y 0 θ ∧ KeysAgree x h.keyOf h'.keyOf θ) ∧
      ∃ i b size g o l p, x.Created i b size g o l .key p := by
  obtain ⟨L, r, a, t, m, k⟩ := store_run1 rfl d h0 0 (Nat.zero_le _)
  obtain ⟨L', r', a', t', -, -⟩ := store_run2 rfl d h0
  have c : ∀ {L : List Axiomatic.Ev}, L.all (fun e => homely e && e.ctx == 0) = true →
      ∀ e ∈ L, homely e = true ∧ e.ctx = 0 :=
    fun a e he => ⟨(Bool.and_eq_true_iff.mp (List.all_eq_true.mp a e he)).1,
      beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp a e he)).2⟩
  have H : Homely d.outside (Execution.ofList L (fun _ => 0) none (fun _ => 0)) L :=
    ⟨fun _ => rfl, fun e he => ⟨(c a e he).1, (c a e he).2 ▸ h0⟩⟩
  have H' : Homely d.outside (Execution.ofList L' (fun _ => 0) none (fun _ => 0)) L' :=
    ⟨fun _ => rfl, fun e he => ⟨(c a' e he).1, (c a' e he).2 ▸ h0⟩⟩
  have e : instBase (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0)) 0 0 = 8 ∧
      instGen (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0)) 0 0 = 0 := by
    unfold instBase instGen
    rw [Equiv.swap_apply_left, Nat.unpair_pair]
    exact ⟨rfl, rfl⟩
  have e' : Ev.renamed (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0))
      (.alloc 0 0 1 0 0 0 .key 0 0 (fun _ => none) 0) = .alloc 0 8 1 0 0 0 .key 0 0 (fun _ => none) 0 := by
    show Axiomatic.Ev.alloc 0 (instBase _ 0 0) 1 (instGen _ 0 0) 0 0 .key 0 0 (fun _ => none) 0 = _
    rw [e.1, e.2]
  have t2 : (toldOf 0 L).map (Option.map (Ev.renamed (Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0)))) = toldOf 0 L' := by
    rw [t, t']
    unfold tagTold
    simp only [List.map_cons, List.map_nil, Option.map_some, Option.map_none, e']
  have only : ∀ i, i ≠ 2 → ∀ v, L[i]? = some v →
      (match v with | .alloc .. | .allocFresh .. => false | _ => true) = true := by
    intro i hi v hv
    refine List.all_eq_true.mp k v (List.mem_eraseIdx_iff_getElem?.mpr ⟨i, hi, hv⟩)
  refine ⟨storeHw Nat.pair, storeHw fun b g => Nat.pair (swap b) g, fun i k => goodHw_row lineHw_ok _ _ _ k,
    fun i k => goodHw_row swapped_ok _ _ _ k, rfl, rfl, fun q => ?_, rfl, rfl, _, _, r, r',
    ⟨Equiv.swap (Nat.pair 0 0) (Nat.pair 8 0), ⟨Equiv.injective _, fun k vs vs' g g' => ?_⟩,
      fun i b size g o l p hc => ?_⟩, 2, 0, 1, 0, 0, 0, 0, .inl ⟨_, _, _, _, m⟩⟩
  · have q1 : Nat.pair 0 0 = Nat.pair 8 0 := congrFun (congrFun q 0) 0
    exact absurd (Nat.pair_eq_pair.mp q1).1 (by omega)
  · rw [H.view g, H'.view g']
    by_cases h2 : k = 0
    · subst h2; rw [t2]; exact .inl (List.prefix_refl _)
    · have : toldOf k L = [] := by
        unfold toldOf Port.thread
        rw [List.filter_eq_nil_iff.mpr fun e he h => h2 ((Port.seenBy_iff.mp h).1.symm.trans (c a e he).2)]
        rfl
      rw [this]; exact .inl List.nil_prefix
  · by_cases hi : i = 2
    · subst hi
      rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩
      · have z := m.symm.trans hc
        injection z with z
        injection z with _ z1 _ z2
        subst z1 z2
        rw [e.1, e.2]
        rfl
      · have z := m.symm.trans hc
        cases z
    · rcases hc with ⟨_, _, _, _, hc⟩ | ⟨_, _, _, _, _, hc⟩
      · cases only i hi _ hc
      · cases only i hi _ hc

end Gabbro.Core.Lang.M0a
