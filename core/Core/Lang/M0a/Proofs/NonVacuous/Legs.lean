module

public import Core.Trusted.Proofs.Goal.Dma.DmaSatisfiable4
public import Core.Trusted.Proofs.Goal.Dma.DmaSatisfiable3
public import Core.Trusted.Proofs.Goal.DmaSatisfiable2

/-
  The clauses of `ErasesOrdered` and `Typed` about the writes of a device, as the leg has them: each holds of
  an execution with such a write and fails of another.
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

theorem not_taken {x : Execution} {c j : Nat} (h : ∀ k a b hs shp, x.event k ≠ some (.preempt a b hs shp)) :
    ¬ x.TakenOver c j :=
  fun ⟨k, hs, shp, _, h1, _⟩ => h k _ _ hs shp h1

theorem erases_write : ∃ x : Execution, (∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → x.StartedAt e.ctx i → ¬ x.TakenOver e.ctx j → h'.base = h.base →
    h'.gen = h.gen → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h e c h', x.event i = some (.devWrite h e) ∧ x.event j = some (.erase c h') ∧ x.StartedAt e.ctx i ∧
      ¬ x.TakenOver e.ctx j ∧ h'.base = h.base ∧ h'.gen = h.gen := by
  refine ⟨dmaEraseDevExHb, fun i j h e c h' hi hj _ _ _ _ => ?_, 0, 1, _, _, _, _, rfl, rfl, .inl rfl,
    not_taken fun k _ _ _ _ hk => ?_, rfl, rfl⟩
  · rcases dmaEraseDevEx_cases hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases dmaEraseDevEx_cases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h1 <;> cases h2
    exact .inl (.po ⟨rfl, rfl⟩)
  · rcases dmaEraseDevEx_cases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk

theorem erases_write_refutable : ∃ x : Execution, ¬ ∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → x.StartedAt e.ctx i → ¬ x.TakenOver e.ctx j → h'.base = h.base →
    h'.gen = h.gen → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaEraseDevEx, fun h => ?_⟩
  have h1 := h 0 1 ⟨0, 0, true⟩ _ 0 ⟨0, 0, true⟩ rfl rfl (.inl rfl) (not_taken fun k _ _ _ _ hk => by
    rcases dmaEraseDevEx_cases hk with ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk) rfl rfl
  exact h1.elim dmaEraseDevEx_hb dmaEraseDevEx_hb

theorem erases_drain : ∃ x : Execution, (∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' → x.StartedAt e'.ctx w →
    ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
      l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    ∃ i j l w h' e' c h, x.event i = some (.drainDev l) ∧ x.event j = some (.erase c h) ∧
      newestDevWriteAt x.event l w i h' e' ∧ x.StartedAt e'.ctx w ∧ ¬ x.TakenOver e'.ctx j ∧
      ∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧ l < h.base + size := by
  refine ⟨dmaDrainEraseExHb, fun i j l w h' e' c h hi hj _ _ _ _ => ?_, 2, 3, 0, 1, _, _, 0, ⟨0, 0, true⟩, rfl, rfl,
    ⟨rfl, rfl, rfl, Nat.lt_succ_self 1, fun _ _ _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega),
      fun _ _ b => absurd b (by omega), fun _ _ b => absurd b (by omega), rfl⟩, .inl rfl,
    not_taken fun k _ _ _ _ hk => ?_,
    0, 1, 0, 0, .data, 0, .inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, Nat.le_refl _, Nat.one_pos⟩
  · rcases dmaDrainEraseEx_cases hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases dmaDrainEraseEx_cases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h1 <;> cases h2
    exact .inl (.po ⟨rfl, rfl⟩)
  · rcases dmaDrainEraseEx_cases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk

theorem erases_drain_refutable : ∃ x : Execution, ¬ ∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' → x.StartedAt e'.ctx w →
    ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
      l < h.base + size) → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaDrainEraseEx, fun h => ?_⟩
  have h1 : ∀ {k : Nat}, 1 < k → k < 2 → False := fun h2 h3 => absurd h3 (Nat.not_lt.mpr h2)
  have h2 := h 2 3 0 1 ⟨0, 0, true⟩ _ 0 ⟨0, 0, true⟩ rfl rfl
    ⟨rfl, rfl, rfl, Nat.lt_succ_self 1, fun w' h' e' hw1 hw2 _ _ => absurd hw2 (by omega),
      fun _ a b _ => h1 a b, fun _ a b _ => h1 a b, fun _ a b _ _ => h1 a b, rfl⟩ (.inl rfl)
    (not_taken fun k _ _ _ _ hk => by
      rcases dmaDrainEraseEx_cases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk)
    ⟨0, 1, 0, 0, .data, 0, .inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, Nat.le_refl _, Nat.one_pos⟩
  rcases h2 with h2 | h2
  · cases (dmaDrainEraseEx_hb h2).1
  · cases (dmaDrainEraseEx_hb h2).1

theorem erases_landing : ∃ x : Execution, (∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' → x.StartedAt e'.ctx w →
    ¬ x.TakenOver e'.ctx j → (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
      e'.loc < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    ∃ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) ∧ x.event j = some (.erase c h) ∧
      pendingDevWriteAt x.event e'.loc w i h' e' ∧ x.StartedAt e'.ctx w ∧ ¬ x.TakenOver e'.ctx j ∧
      ∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧ e'.loc < h.base + size := by
  refine ⟨dmaDrainEraseToExHb, fun i j h' e' v w c h hi hj _ _ _ _ => ?_, 2, 3, _, _, _, 1, 0, ⟨0, 0, true⟩, rfl, rfl,
    ⟨rfl, rfl, rfl, Nat.lt_succ_self 1, fun _ _ b => absurd b (by omega), rfl⟩, .inl rfl,
    not_taken fun k _ _ _ _ hk => ?_,
    0, 1, 0, 0, .data, 0, .inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, Nat.le_refl _, Nat.one_pos⟩
  · rcases dmaDrainEraseToEx_cases hi with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases dmaDrainEraseToEx_cases hj with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> cases h1 <;> cases h2
    exact .inl (.po ⟨rfl, rfl⟩)
  · rcases dmaDrainEraseToEx_cases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk

theorem erases_landing_refutable : ∃ x : Execution, ¬ ∀ i j h' e' v w c h,
    x.event i = some (.drainDevTo h' e' v) → x.event j = some (.erase c h) →
    pendingDevWriteAt x.event e'.loc w i h' e' → x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
      e'.loc < h.base + size) → Hb x i j ∨ Hb x j i := by
  refine ⟨dmaDrainEraseToEx, fun h => ?_⟩
  have h2 := h 2 3 ⟨0, 0, true⟩ _ 0 1 0 ⟨0, 0, true⟩ rfl rfl
    ⟨rfl, rfl, rfl, Nat.lt_succ_self 1, fun k hk1 hk2 => absurd hk2 (by omega), rfl⟩ (.inl rfl)
    (not_taken fun k _ _ _ _ hk => by
      rcases dmaDrainEraseToEx_cases hk with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ <;> cases hk)
    ⟨0, 1, 0, 0, .data, 0, .inl ⟨0, 0, fun _ => some (0, 1), 0, rfl⟩, Nat.le_refl _, Nat.one_pos⟩
  rcases h2 with h2 | h2
  · cases (dmaDrainEraseToEx_hb h2).1
  · cases (dmaDrainEraseToEx_hb h2).1

theorem typed_write : ∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      (x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨
        ∃ content, x.event n = some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧
      n < i ∧ h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code)) ∧
    ∃ i h e, x.event i = some (.devWrite h e) :=
  let ⟨x, h, h1⟩ := typed_devWrite_pos_erfuellbar
  ⟨x, fun i a e h2 => let ⟨n, c, s, o, l, k, p, d, y, q, h3, h4⟩ := h i a e h2
    ⟨n, c, s, o, l, k, p, d, y, q, .inl h3, h4⟩, h1⟩

theorem typed_write_refutable : ∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      (x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨
        ∃ content, x.event n = some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧
      n < i ∧ h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code) := by
  refine ⟨dmaTypedEx, fun h => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h1 | ⟨_, h1⟩, -⟩ := h 0 _ _ rfl <;> cases (dmaTypedEx_cases h1).2

end Gabbro.Core.Goal
