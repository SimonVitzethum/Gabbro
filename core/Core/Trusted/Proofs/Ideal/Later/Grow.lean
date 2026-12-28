module

public import Core.Trusted.Proofs.Ideal.Later.Order
public import Core.Trusted.Proofs.Memory.Order.Forward

/-
  An execution of B with ticks and touches of one context added at its end (`Execution.grow`) is well formed and goes
  on after the execution (`Later`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An index of an event added at the end. -/
def Execution.New (x : Execution) (es : List Ev) (k : Nat) : Prop := x.size ≤ k ∧ k < x.size + es.length

/-- The index in `x` of an index of the longer execution that is not new. -/
def Execution.back (x : Execution) (es : List Ev) (k : Nat) : Nat := if k < x.size then k else k - es.length

/-- The index in the longer execution of an index of `x`. -/
def Execution.ahead (x : Execution) (es : List Ev) (k : Nat) : Nat := if k < x.size then k else k + es.length

/-- `x` with the events `es` of context `c` at its end: after every event of `c` in program order. -/
def Execution.grow (x : Execution) (c : Ctx) (es : List Ev) : Execution :=
  { x with
    size := x.size + es.length
    event := fun k => if k < x.size then x.event k else es[k - x.size]?
    po := fun i j => (x.New es j ∧ i < j ∧ (x.size ≤ i ∨ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false)) ∨
      (¬ x.New es i ∧ ¬ x.New es j ∧ x.po (x.back es i) (x.back es j))
    handoff := canonicalHandoff fun k => if k < x.size then x.event k else es[k - x.size]?
    free := fun _ => none }

theorem After.canonical {x y : Execution} (L : After x y) {i j : Nat} (hi : i < x.size) (hj : j < x.size) :
    canonicalHandoff y.event i j ↔ canonicalHandoff x.event i j := by
  simp only [canonicalHandoff, L.event i hi, L.event j hj, L.ev, ne_eq]

theorem After.throughDevice {x y : Execution} (L : After x y) (fx : ∀ a b, x.po a b → a < b)
    (fy : ∀ a b, y.po a b → a < b) (hp : ∀ a b, a < b → b < x.size → (y.po a b ↔ x.po a b)) {i j : Nat}
    (hj : j < x.size) : y.ThroughDevice i j ↔ x.ThroughDevice i j :=
  ⟨ThroughDevice.carry fy (fun k hk => (L.event k hk).symm) (fun a b hb h => (hp a b (fy a b h) hb).mp h) hj,
    ThroughDevice.carry fx L.event (fun a b hb h => (hp a b (fx a b h) hb).mpr h) hj⟩

theorem After.sw {x y : Execution} (L : After x y) (hx : x.handoff = canonicalHandoff x.event)
    (hy : y.handoff = canonicalHandoff y.event) (fx : ∀ a b, x.po a b → a < b) (fy : ∀ a b, y.po a b → a < b)
    (hp : ∀ a b, a < b → b < x.size → (y.po a b ↔ x.po a b)) {i j : Nat} (hi : i < x.size) (hj : j < x.size) :
    Sw y i j ↔ Sw x i j := by
  simp only [Sw, hx, hy, L.canonical hi hj, L.event i hi, L.event j hj, L.ev, L.newest, L.pending, L.deviceAt,
    L.throughDevice fx fy hp hj, ne_eq]

section
variable {x : Execution} {c : Ctx} {es : List Ev}

theorem grow_after (hx : x.WellFormed) (hes : ∀ e ∈ es, e.aside = true) : After x (x.grow c es) where
  img0 := rfl
  ua0 := rfl
  domain0 := rfl
  durRegion := rfl
  free _ := rfl
  event k hk := if_pos hk
  none k hk := by
    cases h : x.event k with
    | none => rfl
    | some e => exact absurd ((hx.domain k).mp (by rw [h]; rfl)) (Nat.not_lt.mpr hk)
  new k e hk h := by
    rw [show (x.grow c es).event k = es[k - x.size]? from if_neg (Nat.not_lt.mpr hk)] at h
    exact hes e (List.mem_of_getElem? h)

theorem back_ahead (k : Nat) : x.back es (x.ahead es k) = k := by
  rw [Execution.ahead]
  split
  · rename_i h; exact if_pos h
  · rename_i h
    rw [Execution.back, if_neg (by omega)]
    omega

theorem not_new_ahead (k : Nat) : ¬ x.New es (x.ahead es k) := by
  rw [Execution.ahead, Execution.New]
  split <;> omega

theorem old_not_new {k : Nat} (h : k < x.size) : ¬ x.New es k ∧ x.back es k = k ∧ x.ahead es k = k :=
  ⟨fun h1 => absurd h (Nat.not_lt.mpr h1.1), if_pos h, if_pos h⟩

theorem grow_event_new {k : Nat} {e : Ev} (hk : x.size ≤ k) (h : (x.grow c es).event k = some e) :
    e ∈ es ∧ x.New es k := by
  rw [show (x.grow c es).event k = es[k - x.size]? from if_neg (Nat.not_lt.mpr hk)] at h
  refine ⟨List.mem_of_getElem? h, hk, ?_⟩
  have := (List.getElem?_eq_some_iff.mp h).1
  omega

theorem grow_old {k : Nat} {e : Ev} (hk : ¬ x.New es k) (h : (x.grow c es).event k = some e) : k < x.size := by
  by_contra h1
  exact hk (grow_event_new (Nat.le_of_not_lt h1) h).2

theorem grow_po_forward (hx : x.WellFormed) (a b : Nat) (h : (x.grow c es).po a b) : a < b := by
  rcases h with ⟨_, h, _⟩ | ⟨h1, h2, h⟩
  · exact h
  · have h := hx.hbForward _ _ (.po h)
    rw [Execution.back, Execution.back] at h
    rw [Execution.New] at h1 h2
    split at h <;> split at h <;> omega

theorem grow_po_old {a b : Nat} (hab : a < b) (hb : b < x.size) : (x.grow c es).po a b ↔ x.po a b := by
  have ha := Nat.lt_trans hab hb
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
    · exact absurd h (old_not_new hb).1
    · rwa [(old_not_new ha).2.1, (old_not_new hb).2.1] at h
  · intro h
    refine Or.inr ⟨(old_not_new ha).1, (old_not_new hb).1, ?_⟩
    rwa [(old_not_new ha).2.1, (old_not_new hb).2.1]

theorem hb_back (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hes : ∀ e ∈ es, e.aside = true)
    {i j : Nat} (h : Hb (x.grow c es) i j) : ¬ x.New es j → ¬ x.New es i ∧ Hb x (x.back es i) (x.back es j) := by
  induction h with
  | po h =>
      intro hj
      rcases h with ⟨h, _⟩ | ⟨h1, _, h2⟩
      · exact absurd h hj
      · exact ⟨h1, .po h2⟩
  | @sw i j h =>
      intro hj
      obtain ⟨h1, e, h2⟩ := h.forth (grow_po_forward hx) rfl
      have hj' := grow_old hj h2
      have hi' := Nat.lt_trans h1 hj'
      refine ⟨(old_not_new hi').1, ?_⟩
      rw [(old_not_new hi').2.1, (old_not_new hj').2.1]
      exact .sw (((grow_after hx hes).sw hh rfl (fun a b h => hx.hbForward a b (.po h)) (grow_po_forward hx)
        (fun a b => grow_po_old) hi' hj').mp h)
  | trans _ _ ih1 ih2 =>
      intro hj
      obtain ⟨h1, h2⟩ := ih2 hj
      obtain ⟨h3, h4⟩ := ih1 h1
      exact ⟨h3, .trans h4 h2⟩

theorem hb_ahead (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hes : ∀ e ∈ es, e.aside = true)
    {i j : Nat} (h : Hb x i j) : Hb (x.grow c es) (x.ahead es i) (x.ahead es j) := by
  induction h with
  | @po i j h =>
      refine .po (Or.inr ⟨not_new_ahead i, not_new_ahead j, ?_⟩)
      rw [back_ahead, back_ahead]
      exact h
  | @sw i j h =>
      obtain ⟨h1, e, h2⟩ := h.forth (fun a b h => hx.hbForward a b (.po h)) hh
      have hj := (grow_after (c := c) hx hes).lt h2
      have hi := Nat.lt_trans h1 hj
      rw [(old_not_new hi).2.2, (old_not_new hj).2.2]
      exact .sw (((grow_after hx hes).sw hh rfl (fun a b h => hx.hbForward a b (.po h)) (grow_po_forward hx)
        (fun a b => grow_po_old) hi hj).mpr h)
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem grow_forward (hx : x.WellFormed) {i j : Nat} (h : Hb (x.grow c es) i j) : i < j := by
  induction h with
  | @po i j h => exact grow_po_forward hx i j h
  | sw h => exact (h.forth (grow_po_forward hx) rfl).1
  | trans _ _ ih1 ih2 => exact Nat.lt_trans ih1 ih2

theorem grow_at (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hes : ∀ e ∈ es, e.aside = true)
    (j : Nat) : At x (x.grow c es) j (x.ahead es j) where
  same h := if_pos h
  past h := by rw [Execution.ahead, if_neg (Nat.not_lt.mpr h)]; exact Nat.le_add_right_of_le h
  hb i hi := by
    constructor
    · intro h
      have h := (hb_back hx hh hes h (not_new_ahead j)).2
      rw [back_ahead, (old_not_new hi).2.1] at h
      exact h
    · intro h
      have h := hb_ahead (c := c) hx hh hes h
      rw [(old_not_new hi).2.2] at h
      exact h
  po i hi := by
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
      · exact absurd h (not_new_ahead j)
      · rw [back_ahead, (old_not_new hi).2.1] at h; exact h
    · intro h
      refine Or.inr ⟨(old_not_new hi).1, not_new_ahead j, ?_⟩
      rw [back_ahead, (old_not_new hi).2.1]; exact h

/-- The longer execution goes on after the shorter one. -/
theorem grow_later (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event) (hes : ∀ e ∈ es, e.aside = true) :
    Later x (x.grow c es) where
  toAfter := grow_after hx hes
  late j := ⟨_, grow_at hx hh hes j⟩
  at_ j hj := by
    have h := grow_at (c := c) hx hh hes j
    rw [(old_not_new hj).2.2] at h
    exact h
  forward _ _ := grow_forward hx

theorem canonical_shape {ev : Nat → Option Ev} {i j : Nat} (h : canonicalHandoff ev i j) :
    (∃ c c' l rank, ev i = some (.lockRelease c l) ∧ ev j = some (.lockAcquire c' l rank)) ∨
    (∃ c d h a shp e, ev i = some (.grant c d h a shp) ∧ ev j = some e ∧ e.ctx = d ∧ e.ofHw = false) ∨
    ((∃ e, ev i = some e) ∧ (ev j = some .crash ∨ ev j = some .crashWarm)) ∨
    (∃ c d h shp e, ev i = some (.share c d h shp) ∧ ev j = some e ∧ e.ctx = d ∧ e.ofHw = false) ∨
    ((∃ c h d shp, ev i = some (.free c h d shp)) ∧
      ∃ c b s g o l k p d ly shp, ev j = some (.alloc c b s g o l k p d ly shp) ∨
        ∃ c b s g o l k p d ly shp content, ev j = some (.allocFresh c b s g o l k p d ly shp content)) ∨
    (∃ c q m, ev i = some (.ask c q) ∧ ev j = some (.recv c m) ∧ m.qid = q) ∨
    ((ev i = some .crash ∨ ev i = some .crashWarm) ∧ ∃ e, ev j = some e) ∨
    (∃ c c' l, ev i = some (.lockWait c l) ∧ ev j = some (.lockWait c' l)) := by
  rcases h.2 with ⟨c1, c2, l, r, h1, h2, _⟩ | h | h | h |
    ⟨c1, h, d, sz, a, shp, c2, b, s, g, o, l, k, p, du, ly, h1, _, _, shp2, h2 | ⟨_, h2⟩, _⟩ | h | h | h
  · exact Or.inl ⟨c1, c2, l, r, h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, _, _, _, h1⟩, _, _, _, _, _, _, _, _, _, _, _, Or.inl h2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, _, _, _, h1⟩, 0, 0, 0, 0, 0, 0, .data, 0, 0, fun _ => none, 0,
      Or.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, h2⟩⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem owing_hw {e : Ev} (h : e.owing = true) : e.ofHw = false := by
  cases e <;> first | rfl | (cases h; done)

/-- Ticks, touches and noise added at the end leave the execution well formed, where the ones a context did are
    of `c` and only events of `c` stand before a new one in the order. -/
theorem grow_wellFormed_of (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hes : ∀ e ∈ es, e.aside = true ∧ (e.ofHw = false → e.ctx = c))
    (mine : ∀ {i j e1 e2}, x.New es j → i < j →
      (x.size ≤ i ∨ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false) → (x.grow c es).event i = some e1 →
      (x.grow c es).event j = some e2 →
      e1.ctx = e2.ctx ∧ e1.ofHw = false ∧ e2.ofHw = false) : (x.grow c es).WellFormed := by
  have L := grow_later (c := c) hx hh fun e he => (hes e he).1
  have old : ∀ {i j}, ¬ x.New es i → ¬ x.New es j → x.po (x.back es i) (x.back es j) → ∀ {e1 e2},
      (x.grow c es).event i = some e1 → (x.grow c es).event j = some e2 →
      x.po i j ∧ x.event i = some e1 ∧ x.event j = some e2 := by
    intro i j hi hj h e1 e2 h1 h2
    have hi' := grow_old hi h1
    have hj' := grow_old hj h2
    rw [(old_not_new hi').2.1, (old_not_new hj').2.1] at h
    exact ⟨h, by rw [← L.event i hi']; exact h1, by rw [← L.event j hj']; exact h2⟩
  refine ⟨fun i => ?_, fun i j e1 e2 h h1 h2 => ?_, fun i h => ?_, fun i j k h1 h2 => ?_,
    fun i j e1 e2 hne h1 h2 hc hp1 hp2 => ?_, fun i j e1 e2 h h1 h2 => ?_, fun i j h => canonical_shape h,
    fun k i hk hik => ?_, fun k j hk hj hkj => ?_, fun i j => grow_forward hx, fun i j h => ?_⟩
  · by_cases hi : i < x.size
    · rw [L.event i hi, hx.domain i]
      exact ⟨fun h => Nat.lt_add_right _ h, fun _ => hi⟩
    · rw [show (x.grow c es).event i = es[i - x.size]? from if_neg hi]
      change _ ↔ i < x.size + es.length
      rw [Option.isSome_iff_exists]
      constructor
      · rintro ⟨e, he⟩
        have := (List.getElem?_eq_some_iff.mp he).1
        omega
      · intro h
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
  · rcases h with ⟨h, h4, h3⟩ | ⟨h3, h4, h5⟩
    · exact (mine h h4 h3 h1 h2).1
    · obtain ⟨h6, h7, h8⟩ := old h3 h4 h5 h1 h2
      exact hx.poSameCtx _ _ _ _ h6 h7 h8
  · rcases h with ⟨_, h, _⟩ | ⟨_, _, h⟩
    · exact Nat.lt_irrefl _ h
    · exact hx.poIrrefl _ h
  · rcases h2 with ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · have hij := grow_forward (c := c) (es := es) hx (.po h1)
      refine Or.inl ⟨h3, Nat.lt_trans hij h4, ?_⟩
      rcases h1 with ⟨_, _, h6⟩ | ⟨h6, h7, h8⟩
      · exact h6
      · rcases h5 with h5 | ⟨e2, h9, h10⟩
        · exact absurd ⟨h5, Nat.lt_trans h4 h3.2⟩ h7
        · have hj := L.lt h9
          have hi := Nat.lt_trans hij hj
          rw [(old_not_new hi).2.1, (old_not_new hj).2.1] at h8
          obtain ⟨e1, h11⟩ := Option.isSome_iff_exists.mp ((hx.domain i).mpr hi)
          exact Or.inr ⟨e1, h11, (hx.poSameCtx _ _ _ _ h8 h11 h9).trans h10.1, (hx.poProgram _ _ _ _ h8 h11 h9).1⟩
    · rcases h1 with ⟨h6, _⟩ | ⟨h6, _, h8⟩
      · exact absurd h6 h3
      · exact Or.inr ⟨h6, h4, hx.poTrans _ _ _ h8 h5⟩
  · have side : ∀ {i j e1 e2}, (x.grow c es).event i = some e1 → (x.grow c es).event j = some e2 → e1.ctx = e2.ctx →
        e1.ofHw = false → e2.ofHw = false → i < j → x.size ≤ j → (x.grow c es).po i j := by
      intro i j e1 e2 h1 h2 hc hp hp' hij hj
      have h3 := grow_event_new hj h2
      refine Or.inl ⟨h3.2, hij, ?_⟩
      by_cases hi : i < x.size
      · rw [L.event i hi] at h1
        exact Or.inr ⟨e1, h1, hc.trans ((hes e2 h3.1).2 hp'), hp⟩
      · exact Or.inl (Nat.le_of_not_lt hi)
    by_cases hj : j < x.size
    · by_cases hi : i < x.size
      · rw [L.event i hi] at h1
        rw [L.event j hj] at h2
        exact (hx.poTotal i j e1 e2 hne h1 h2 hc hp1 hp2).imp (L.po hi hj).mpr (L.po hj hi).mpr
      · exact Or.inr (side h2 h1 hc.symm hp2 hp1 (by omega) (Nat.le_of_not_lt hi))
    · rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact Or.inl (side h1 h2 hc hp1 hp2 h (Nat.le_of_not_lt hj))
      · exact Or.inr (side h2 h1 hc.symm hp2 hp1 h (by omega))
  · rcases h with ⟨h, h4, h3⟩ | ⟨h3, h4, h5⟩
    · exact (mine h h4 h3 h1 h2).2
    · obtain ⟨h6, h7, h8⟩ := old h3 h4 h5 h1 h2
      exact hx.poProgram _ _ _ _ h6 h7 h8
  · rw [L.ev, L.ev] at hk
    have hk' := L.ltc hk
    exact (L.hb (Nat.lt_trans hik hk') hk').mpr (hx.crashIn k i hk hik)
  · obtain ⟨e, he⟩ := hj
    by_cases hj : j < x.size
    · rw [L.ev, L.ev] at hk
      rw [L.event j hj] at he
      exact (L.hb (L.ltc hk) hj).mpr (hx.crashOut k j hk ⟨e, he⟩ hkj)
    · exact .sw (Or.inr (Or.inl ⟨hkj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, e, he⟩))))))⟩))
  · change i < x.size + es.length ∧ j < x.size + es.length
    rcases h with ⟨h, hij, _⟩ | ⟨_, _, h⟩
    · exact ⟨Nat.lt_trans hij h.2, h.2⟩
    · obtain ⟨h1, h2⟩ := hx.poIn _ _ h
      unfold Execution.back at h1 h2
      constructor
      · split at h1 <;> omega
      · split at h2 <;> omega

/-- Ticks and touches of `c` added at the end leave the execution well formed. -/
theorem grow_wellFormed (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hes : ∀ e ∈ es, e.owing = true ∧ e.ctx = c) : (x.grow c es).WellFormed := by
  have hi : ∀ e ∈ es, e.aside = true := fun e he => Ev.aside_of_owing (hes e he).1
  have mine : ∀ {k e}, (x.grow c es).event k = some e →
      (x.size ≤ k ∨ ∃ e, x.event k = some e ∧ e.ctx = c ∧ e.ofHw = false) → e.ctx = c ∧ e.ofHw = false := by
    intro k e hk h
    by_cases h1 : k < x.size
    · rcases h with h | ⟨e', h2, h3⟩
      · exact absurd h1 (Nat.not_lt.mpr h)
      · rw [(grow_later (c := c) hx hh hi).event k h1, h2] at hk
        cases hk
        exact h3
    · have h2 := hes e (grow_event_new (Nat.le_of_not_lt h1) hk).1
      exact ⟨h2.2, owing_hw h2.1⟩
  exact grow_wellFormed_of hx hh (fun e he => ⟨hi e he, fun _ => (hes e he).2⟩) fun h1 _ h3 h4 h5 =>
    ⟨(mine h4 h3).1.trans (mine h5 (.inl h1.1)).1.symm, (mine h4 h3).2, (mine h5 (.inl h1.1)).2⟩

/-- A change of a timing cell from outside added at the end leaves the execution well formed. -/
theorem noise_wellFormed (hx : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hc : ∀ i e, x.event i = some e → e.ctx = c → e.ofHw = true) (cell w : Nat) :
    (x.grow c [.noise cell w]).WellFormed :=
  grow_wellFormed_of hx hh (fun e he => by cases List.mem_singleton.mp he; exact ⟨rfl, fun h => by cases h⟩)
    fun h1 h2 h3 _ _ => by
      rcases h3 with h3 | ⟨e, h3, h4, h5⟩
      · exact absurd h1.2 (by simp only [List.length_singleton]; omega)
      · exact absurd ((hc _ e h3 h4).symm.trans h5) Bool.noConfusion

end

end Gabbro.Core.Axiomatic
