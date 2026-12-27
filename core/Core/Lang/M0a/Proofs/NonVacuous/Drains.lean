module

public import Core.Trusted.Proofs.Goal.Dma.DmaSatisfiable4
public import Core.Trusted.Proofs.Goal.Dma.DmaSatisfiable3

/-
  The conjuncts of `NonVacuous` about writes of a device and the end of a cell, as they stand there: without the premise
  of the leg that the writer runs, and without its kind.
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- A write of a device and the end of its cell in order. -/
theorem erase_write_ordered : ∃ x : Execution, (∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → h'.base = h.base → h'.gen = h.gen → Hb x i j ∨ Hb x j i) ∧
    (∃ i h e, x.event i = some (.devWrite h e)) ∧ ∃ j c h, x.event j = some (.erase c h) := by
  refine ⟨dmaEraseDevExHb, ?_, ⟨0, _, _, rfl⟩, ⟨1, 0, ⟨0, 0, true⟩, rfl⟩⟩
  intro i j h e c h' hi hj _ _
  rcases dmaEraseDevEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaEraseDevEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact .inl (Hb.po ⟨rfl, rfl⟩)

theorem erase_write_free : ∃ x : Execution, ¬ ∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → h'.base = h.base → h'.gen = h.gen → Hb x i j ∨ Hb x j i :=
  let ⟨x, h⟩ := erasesOrdered_devWrite_refutable
  ⟨x, fun h1 => h fun i j a e c b h2 h3 _ => h1 i j a e c b h2 h3⟩

/-- A drain and the end of the cell in order. -/
theorem erase_drain_ordered : ∃ x : Execution, (∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
      l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    (∃ w h e, x.event w = some (.devWrite h e)) ∧ ∃ i l, x.event i = some (.drainDev l) := by
  refine ⟨dmaDrainEraseExHb, ?_, ⟨1, _, _, rfl⟩, ⟨2, 0, rfl⟩⟩
  intro i j l w h' e' c h hi hj _ _
  rcases dmaDrainEraseEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaDrainEraseEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact .inl (Hb.po ⟨rfl, rfl⟩)

theorem erase_drain_free : ∃ x : Execution, ¬ ∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
      l < h.base + size) → Hb x i j ∨ Hb x j i :=
  let ⟨x, h⟩ := erasesOrdered_drain_refutable
  ⟨x, fun h1 => h fun i j l w a e c b h2 h3 h4 _ => h1 i j l w a e c b h2 h3 h4⟩

/-- A landing and the end of the cell in order. -/
theorem erase_landing_ordered : ∃ x : Execution, (∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
      e'.loc < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    (∃ w h e, x.event w = some (.devWrite h e)) ∧ ∃ i h e v, x.event i = some (.drainDevTo h e v) := by
  refine ⟨dmaDrainEraseToExHb, ?_, ⟨1, _, _, rfl⟩, ⟨2, _, _, _, rfl⟩⟩
  intro i j h' e' v w c h hi hj _ _
  rcases dmaDrainEraseToEx_cases hi with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
    rcases dmaDrainEraseToEx_cases hj with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
    cases he1 <;> cases he2
  exact .inl (Hb.po ⟨rfl, rfl⟩)

theorem erase_landing_free : ∃ x : Execution, ¬ ∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.erase c h) → pendingDevWriteAt x.event e'.loc w i h' e' →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
      e'.loc < h.base + size) → Hb x i j ∨ Hb x j i :=
  let ⟨x, h⟩ := erasesOrdered_drainTo_refutable
  ⟨x, fun h1 => h fun i j a e v w c b h2 h3 h4 _ => h1 i j a e v w c b h2 h3 h4⟩

/-- A write of a device inside a live cell. -/
theorem write_inside : ∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
    (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) ∧ ∃ i h e, x.event i = some (.devWrite h e) :=
  let ⟨x, h, h1⟩ := spatialAccess_devWrite_pos_erfuellbar
  ⟨x, fun i a e h2 => (h i a e h2).2, h1⟩

theorem write_outside : ∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) →
    (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code) := by
  refine ⟨dmaTypedEx, fun h => ?_⟩
  obtain ⟨-, -, n, _, _, _, _, _, hcreated, -⟩ := h 0 ⟨0, 0, true⟩ _ rfl
  rcases hcreated with ⟨c, dur, ly, shp, hn⟩ | ⟨c, dur, ly, shp, content, hn⟩
  all_goals
    obtain ⟨rfl, hev⟩ := dmaTypedEx_cases hn
    cases hev

end Gabbro.Core.Goal
