module

public import Core.Trusted.Proofs.Memory.Litmus.SeqA
import Init.Omega

/-
  The order of machine A in the litmus shapes: which accesses happens-before orders, so that a program has no race, and
  which it leaves in a race. On A a missing order never shows as an old value (`SeqA`); it shows as a race.
-/

public section

namespace Gabbro.Core.Ref.Litmus

variable {init : State} {run : Run}

/-- Step `i` comes before step `j` in the program order of the context `c`, no hardware. -/
@[expose] def Po (run : Run) (i j : Nat) : Prop :=
  i < j ∧ ∃ a b, run[i]? = some a ∧ run[j]? = some b ∧ a.ctx = b.ctx ∧ a.ofHw = false ∧ b.ofHw = false

theorem Po.hb {i j : Nat} (h : Po run i j) : StepHb run i j := by
  obtain ⟨hl, a, b, ha, hb, hc, h1, h2⟩ := h
  exact .po hl ha hb hc h1 h2

/-- The read `g` at `j` takes the word the write `f` at `i` left: it names it, and nothing in between may change it. -/
@[expose] def Finds (run : Run) (i j : Nat) (f g : Event) : Prop :=
  i < j ∧ g.rf = some (evIndex run i) ∧ f.loc = g.loc ∧ f.part = g.part ∧
    ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead g.loc g.part = false

/-- **Message passing on A**: a write before the release of a flag of normal memory happens before what follows the
    acquiring read that finds the flag, so the two accesses to the data are no race, plain ones neither. -/
theorem messageOrdered {i₁ i₂ j₁ j₂ : Nat} {hF hF' : Cap} {f g : Event} (h2 : At run i₂ hF f) (h3 : At run j₁ hF' g)
    (p1 : Po run i₁ i₂) (p2 : Po run j₁ j₂) (hf : f.kind.writes = true) (hg : g.kind ≠ .write)
    (hrel : f.order.releases = true) (hacq : g.order.acquires = true) (hr : Finds run i₂ j₁ f g)
    (hd : ¬ DeviceCell run i₂ hF.loc) : StepHb run i₁ j₂ := by
  obtain ⟨c, a, d, h2⟩ := h2
  obtain ⟨c', a', d', h3⟩ := h3
  refine .trans p1.hb (.trans (.sync ⟨hr.1, ?_⟩) p2.hb)
  iterate 8 apply Or.inr
  exact .inl ⟨_, _, _, _, _, _, _, _, _, _, h2, h3, hf, hrel, hacq, hr.2.1, hg, hr.2.2.1, hr.2.2.2.2, hr.2.2.2.1, hd⟩

/-- **A buffer handed over through a device on A**: with the order `beforeDevice` ahead of the write of the device
  word (a
    fence at `p`, or the write itself) and `afterDevice` behind the read, the buffer is no race. The doorbell, the
      status
    read and the raise of an interrupt with row 45 (`raiseOrder`) are this shape. -/
theorem deviceHandover {i₁ p i₂ j₁ q j₂ : Nat} {c c' : Ctx} {hD hD' : Cap} {f g : Event} {a a' : Option Msg} {d d'
    : Nat}
    (h2 : run[i₂]? = some (.access c hD f a d)) (h3 : run[j₁]? = some (.access c' hD' g a' d')) (p1 : Po run i₁ p)
    (ha : (p = i₂ ∧ f.order = .beforeDevice) ∨ (p < i₂ ∧ run[p]? = some (.fence c .beforeDevice)))
    (hb : (q = j₁ ∧ g.order = .afterDevice) ∨ (j₁ < q ∧ run[q]? = some (.fence c' .afterDevice)))
    (p2 : Po run q j₂) (hf : f.kind.writes = true) (hg : g.kind ≠ .write) (hr : Finds run i₂ j₁ f g)
    (hd : DeviceCell run i₂ hD.loc) : StepHb run i₁ j₂ := by
  refine .trans p1.hb (.trans (.sync ⟨?_, ?_⟩) p2.hb)
  · have := hr.1
    rcases ha with ⟨rfl, -⟩ | ⟨h, -⟩ <;> rcases hb with ⟨rfl, -⟩ | ⟨h', -⟩ <;> omega
  · iterate 20 apply Or.inr
    exact ⟨i₂, j₁, _, _, _, _, _, _, _, _, _, _, h2, h3, hr.1, hd, hf, hg, hr.2.1, hr.2.2.1, hr.2.2.2.1,
      hr.2.2.2.2, ha, hb⟩

/-- Two conflicting accesses, one of them plain, or both of the program and of different ranges (**mixed widths**),
  are a
    race of A unless happens-before orders them. -/
theorem races {i j : Nat} {h h' : Cap} {u v : Event} (hi : At run i h u) (hj : At run j h' v) (hc : Conflict u v)
    (ho : u.order = .na ∨ v.order = .na ∨ Mixed init run i j u v) (h1 : ¬ StepHb run i j) (h2 : ¬ StepHb run j i) :
    StepRace init run i j := by
  obtain ⟨c, a, d, hi⟩ := hi
  obtain ⟨c', a', d', hj⟩ := hj
  refine .inl ⟨_, _, _, _, _, _, _, _, _, _, hi, hj, hc, ?_, h1, h2⟩
  rcases ho with ho | ho | ho
  · exact .inl (by rw [ho]; rfl)
  · exact .inr (.inl (by rw [ho]; rfl))
  · exact .inr (.inr ho)

/-- The access of context `c` to the word `l`, a cell of its own. -/
@[expose] def acc (c : Ctx) (k : AccessKind) (l : Loc) (o : Order) (v : Nat) (rf : Option Nat) (p : Bytes := {}) :
    Step :=
  .access c ⟨l, 0, true⟩
    { ctx := c, kind := k, loc := l, order := o, value := v, rf := rf, width := 1, ty := 0, part := p } none 0

/-- The creation of the device word `l`. -/
@[expose] def reg (c : Ctx) (l : Loc) : Step := .alloc c l 1 0 .device 0 0 (rawLayout 1) false 0

/-- The steps of the runs below: accesses, and creations of device words. -/
@[expose] def Small (run : Run) : Prop :=
  ∀ (i : Nat) s, run[i]? = some s → (∃ c k l o v rf p, s = acc c k l o v rf p) ∨ ∃ c l, s = reg c l

/-- The access `j` takes an order from the write `i` it reads. -/
@[expose] def Takes (run : Run) (i j : Nat) : Prop :=
  ∃ c k l o v rf p c' k' o' v', i < j ∧ run[i]? = some (acc c k l o v rf p) ∧
    run[j]? = some (acc c' k' l o' v' (some (evIndex run i)) p) ∧ k.writes = true ∧
      ((o.releases = true ∧ o'.acquires = true ∧ ¬ DeviceCell run i l) ∨ (o = .beforeDevice ∧ o' = .afterDevice))

/-- An access or a creation. -/
@[expose] def plain : Step → Bool
  | .access .. | .alloc .. => true
  | _ => false

theorem Small.no (S : Small run) {i : Nat} {s : Step} (hi : run[i]? = some s) (h : plain s = false) : False := by
  rcases S i _ hi with ⟨c, k, l, o, v, rf, p, rfl⟩ | ⟨c, l, rfl⟩ <;> cases h

theorem Small.key (S : Small run) {i j : Nat} {c1 c2 : Ctx} {v1 v2 : Cap} {e1 e2 : Event} {a1 a2 : Option Msg}
    {d1 d2 : Nat} (hi : run[i]? = some (.access c1 v1 e1 a1 d1)) (hj : run[j]? = some (.access c2 v2 e2 a2 d2))
    (hw : e1.kind.writes = true) (hr : e2.rf = some (evIndex run i)) (hl : e1.loc = e2.loc) (hp : e1.part = e2.part)
    (hlt : i < j) (ho : (e1.order.releases = true ∧ e2.order.acquires = true ∧ ¬ DeviceCell run i v1.loc) ∨
      (e1.order = .beforeDevice ∧ e2.order = .afterDevice)) : Takes run i j := by
  rcases S i _ hi with ⟨c, k, l, o, v, rf, p, h⟩ | ⟨_, _, h⟩
  · rcases S j _ hj with ⟨c', k', l', o', v', rf', p', h'⟩ | ⟨_, _, h'⟩
    · cases h
      cases h'
      cases hl
      cases hp
      cases hr
      exact ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, hi, hj, hw, ho⟩
    · cases h'
  · cases h

/-- Only a read that names an earlier write takes an order from it: by the orders of both in normal memory, by the two
    device orders in a device word. -/
theorem Small.sync (S : Small run) {i j : Nat} (h : stepSync run i j) : Takes run i j := by
  obtain ⟨hlt, h⟩ := h
  rcases h with ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h | h⟩ | ⟨h | h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, hi, hj, hw, ho, ho', hr, -, hl, -, hp, hd⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _,
      h, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, h, -⟩ | ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ |
    ⟨_, _, _, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | h
  iterate 10 exact (S.no h rfl).elim
  · exact S.key hi hj hw hr hl hp hlt (.inl ⟨ho, ho', hd⟩)
  iterate 11 exact (S.no h rfl).elim
  · obtain ⟨w, r, _, _, _, _, _, _, _, _, _, _, h1, h2, hl, -, hw, -, hr, he, hp, -, ha, hb⟩ := h
    rcases ha with ⟨rfl, ha⟩ | ⟨-, ha⟩
    · rcases hb with ⟨rfl, hb⟩ | ⟨-, hb⟩
      · exact S.key h1 h2 hw hr he hp hl (.inr ⟨ha, hb⟩)
      · exact (S.no hb rfl).elim
    · exact (S.no ha rfl).elim

/-- Happens-before in such a run lies in every transitive relation that has the program order and what reads take from
    writes by their orders. -/
theorem Small.hb (S : Small run) {P : Nat → Nat → Prop} (tr : ∀ i j k, P i j → P j k → P i k)
    (po : ∀ (i j : Nat) a b, i < j → run[i]? = some a → run[j]? = some b → a.ctx = b.ctx → P i j)
    (sw : ∀ i j, Takes run i j → P i j) {i j : Nat} (h : StepHb run i j) : P i j := by
  induction h with
  | po hl ha hb hc _ _ => exact po _ _ _ _ hl ha hb hc
  | sync h => exact sw _ _ (S.sync h)
  | trans _ _ h1 h2 => exact tr _ _ _ h1 h2

variable {c d : Ctx} {X F : Loc} {p o o' p' : Order} {v w : Nat}

/-- Context `c` writes `X` and then the flag, `d` reads both new words: on A every read finds the current word. -/
@[expose] def passed (c d : Ctx) (X F : Loc) (p o o' p' : Order) (v w : Nat) : Run :=
  [acc c .write X p v none, acc c .write F o w none, acc d .read F o' w (some 1), acc d .read X p' v (some 0)]

/-- **Message passing without a releasing or an acquiring order is a race on A** where the data are plain. -/
theorem passed_race (hc : c ≠ d) (h : o.releases = false ∨ o'.acquires = false) (hp : p = .na ∨ p' = .na) :
    StepRace init (passed c d X F p o o' p' v w) 0 3 := by
  have S : Small (passed c d X F p o o' p' v w) := by
    intro i e h
    match i, h with
    | 0, h | 1, h | 2, h | 3, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
    | n + 4, h => cases h
  have hh : ∀ {i j}, StepHb (passed c d X F p o o' p' v w) i j → i < j ∧ (j ≤ 1 ∨ 2 ≤ i) := by
    intro i j hb
    refine S.hb (P := fun i j => i < j ∧ (j ≤ 1 ∨ 2 ≤ i)) (fun i j k h1 h2 => by omega) ?_ ?_ hb
    · intro i j a b hl ha hb hab
      refine ⟨hl, ?_⟩
      match i, j, ha, hb with
      | i, 0, _, _ | i, 1, _, _ => exact .inl (by omega)
      | 0, 2, ha, hb | 0, 3, ha, hb | 1, 2, ha, hb | 1, 3, ha, hb =>
        cases ha
        cases hb
        exact (hc hab).elim
      | i + 2, j, _, _ => exact .inr (by omega)
      | i, j + 4, _, hb => cases hb
    · rintro i j ⟨_, _, _, o₁, _, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
      have ho' : o₁.releases = true ∧ o₂.acquires = true := by
        rcases ho with ⟨h1, h2, -⟩ | ⟨rfl, rfl⟩
        · exact ⟨h1, h2⟩
        · exact ⟨rfl, rfl⟩
      match i, j, ha, hb with
      | i, 0, _, _ | i, 1, _, _ => exact ⟨hl, .inl (by omega)⟩
      | 0, 2, ha, hb => cases hb
      | 1, 2, ha, hb =>
        cases ha
        cases hb
        rw [ho'.1, ho'.2] at h
        rcases h with h | h <;> cases h
      | 0, 3, ha, hb =>
        cases ha
        cases hb
        obtain ⟨h1, h2⟩ := ho'
        rcases hp with rfl | rfl
        · cases h1
        · cases h2
      | 1, 3, ha, hb => cases hb
      | i + 2, j, _, _ => exact ⟨hl, .inr (by omega)⟩
      | i, j + 4, _, hb => cases hb
  refine races (init := init) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ ⟨rfl, hc, .inl rfl, rfl⟩ (hp.imp id .inl) (fun h1 => ?_)
    fun h1 => ?_ <;>
  · have := hh h1
    omega

variable {D : Loc}

/-- Context `c` writes `X` and then a word of the device, `d` reads both new words. -/
@[expose] def handed (c d : Ctx) (X D : Loc) (p o o' p' : Order) (v w : Nat) : Run :=
  [reg c D, acc c .write X p v none, acc c .write D o w none, acc d .read D o' w (some 1), acc d .read X p' v (some 0)]

/-- **A buffer handed over through a device without one of the two device orders is a race on A**, whatever other orders
    the accesses of the device word have; so is what a device wrote before it raised an interrupt without row 45
    (`raiseOrder false`). -/
theorem handed_race (hc : c ≠ d) (h : o ≠ .beforeDevice ∨ o' ≠ .afterDevice) (hp : p = .na ∨ p' = .na) :
    StepRace init (handed c d X D p o o' p' v w) 1 4 := by
  have S : Small (handed c d X D p o o' p' v w) := by
    intro i e h
    match i, h with
    | 0, h =>
      cases h
      exact .inr ⟨_, _, rfl⟩
    | 1, h | 2, h | 3, h | 4, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
    | n + 5, h => cases h
  have hd : DeviceCell (handed c d X D p o o' p' v w) 2 D := by
    refine ⟨0, by omega, rfl, fun k h1 h2 kd => ?_⟩
    obtain rfl : k = 1 := by omega
    exact nofun
  have hh : ∀ {i j}, StepHb (handed c d X D p o o' p' v w) i j → i < j ∧ (j ≤ 2 ∨ 3 ≤ i) := by
    intro i j hb
    refine S.hb (P := fun i j => i < j ∧ (j ≤ 2 ∨ 3 ≤ i)) (fun i j k h1 h2 => by omega) ?_ ?_ hb
    · intro i j a b hl ha hb hab
      refine ⟨hl, ?_⟩
      match i, j, ha, hb with
      | i, 0, _, _ | i, 1, _, _ | i, 2, _, _ => exact .inl (by omega)
      | 0, 3, ha, hb | 0, 4, ha, hb | 1, 3, ha, hb | 1, 4, ha, hb | 2, 3, ha, hb | 2, 4, ha, hb =>
        cases ha
        cases hb
        exact (hc hab).elim
      | i + 3, j, _, _ => exact .inr (by omega)
      | i, j + 5, _, hb => cases hb
    · rintro i j ⟨_, _, _, o₁, _, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
      match i, j, ha, hb with
      | i, 0, _, _ | i, 1, _, _ | i, 2, _, _ => exact ⟨hl, .inl (by omega)⟩
      | 0, 3, ha, _ | 0, 4, ha, _ => cases ha
      | 1, 3, _, hb | 2, 4, _, hb => cases hb
      | 2, 3, ha, hb =>
        cases ha
        cases hb
        rcases ho with ⟨-, -, ho⟩ | ⟨h1, h2⟩
        · exact (ho hd).elim
        · exact (h.elim (· h1) (· h2)).elim
      | 1, 4, ha, hb =>
        cases ha
        cases hb
        rcases hp with rfl | rfl <;> rcases ho with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
        · cases h1
        · cases h1
        · cases h2
        · cases h2
      | i + 3, j, _, _ => exact ⟨hl, .inr (by omega)⟩
      | i, j + 5, _, hb => cases hb
  refine races (init := init) ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩ ⟨rfl, hc, .inl rfl, rfl⟩ (hp.imp id .inl) (fun h1 => ?_)
    fun h1 => ?_ <;>
  · have := hh h1
    omega

end Gabbro.Core.Ref.Litmus
