module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Local

/-
  Two runs in which both contexts are told the same, though the first one reads two different words: the store of the
  second context is in memory in one of them only. So the image is not deterministic (`Duo.no_same`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- A step of a program alone: no outside, no fault, no crash. -/
def Plainly (e : S.SEv) : Prop :=
  (∃ k r, e = .exec k r) ∨ (∃ k m a r ps, e = .call k m a r ps) ∨ ∃ k p, e = .drain k p

/-- The step makes no key region, and any region it makes ends below `x`. -/
def Lowly (img : S.SImage) (x : Nat) (q : S.SState × S.SEv) : Prop :=
  ∀ b s l k p ly, S.STrace.op [q] img 0 = some (.alloc b s l k p ly) → k ≠ 1 ∧ b + s ≤ x

/-- And so do the marks along a lane. -/
def Lane.Shallow (L : Lane) (img : S.SImage) (x : Nat) : Prop :=
  ∀ y K (t : S.Thread) o b s l k p ly, y ≤ L.last → L.know y = some K → K.Of t → img.ann (L.base + y) = some o →
    o.read t = .alloc b s l k p ly → k ≠ 1 ∧ b + s ≤ x

/-- The marks `c` along a lane, by computation: what each allocation reads is known there. -/
def Lane.lowTest (L : Lane) (c : SCode) (x : Nat) : Bool :=
  (List.range (L.last + 1)).all fun y => match c[y]?, L.know y with
    | some (_, some (.alloc b s _ k _)), some K => match regWord K.regs b, regWord K.regs s with
      | some v, some w => !k.beq 1 && (v + w).ble x
      | _, _ => false
    | _, _ => true

theorem Lane.shallow {L : Lane} {img : S.SImage} {c : SCode} {x : Nat} (h : L.lowTest c x = true)
    (hc : ∀ y o, y ≤ L.last → img.ann (L.base + y) = some o → ∃ i, c[y]? = some (i, some o)) : L.Shallow img x := by
  intro y K t o b s l k p ly hy hk ht ha ho
  obtain ⟨i, h1⟩ := hc y o hy ha
  have h2 := List.all_eq_true.mp h y (List.mem_range.mpr (Nat.lt_succ_of_le hy))
  rw [h1, hk] at h2
  cases o with
  | alloc b' s' l' k' p' =>
    dsimp only at h2
    cases ho
    cases h3 : regWord K.regs b' with
    | none => rw [h3] at h2; cases h2
    | some v =>
      cases h4 : regWord K.regs s' with
      | none => rw [h3, h4] at h2; cases h2
      | some w =>
        rw [h3, h4] at h2
        obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h2
        rw [ht.regs _ _ h3, ht.regs _ _ h4]
        refine ⟨fun h7 => ?_, Nat.le_of_ble_eq_true h6⟩
        rw [h7] at h5
        cases h5
  | _ => cases ho

theorem foldl_still {α β : Type} {f : β → α → β} {b : β} : ∀ {l : List α}, (∀ a ∈ l, f b a = b) → l.foldl f b = b
  | [], _ => rfl
  | a :: l, h => by
    rw [List.foldl_cons, h a (.head _)]
    exact foldl_still fun x hx => h x (.tail _ hx)

section told

variable {img : S.SImage} {tr ref : S.STrace} {c i x : Nat}

theorem inner_start (h : ∀ q ∈ tr, Plainly q.2) (i : Nat) : tr.startOf i = 0 ∧ tr.startBegin i = 0 := by
  constructor
  · unfold S.STrace.startOf
    rw [List.filter_eq_nil_iff.mpr fun m _ => ?_]
    · rfl
    · cases h1 : tr[m]? with
      | none => exact Bool.false_ne_true
      | some q =>
        obtain ⟨s, e⟩ := q
        rcases h _ (List.mem_of_getElem? h1) with ⟨_, _, h2⟩ | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, h2⟩ <;>
        · cases h2
          exact Bool.false_ne_true
  · unfold S.STrace.startBegin
    refine foldl_still fun m _ => ?_
    cases h1 : tr[m]? with
    | none => rfl
    | some q =>
      obtain ⟨s, e⟩ := q
      rcases h _ (List.mem_of_getElem? h1) with ⟨_, _, h2⟩ | ⟨_, _, _, _, _, h2⟩ | ⟨_, _, h2⟩ <;>
      · cases h2
        rfl

theorem inner_inside (h : ∀ q ∈ tr, Plainly q.2) : ¬ tr.ByteFromOutside img i x := by
  rintro (⟨h1, -⟩ | ⟨m, s, e, -, -, h1, h2, -⟩)
  · rw [(inner_start h i).2] at h1
    cases h1
  · rcases h _ (List.mem_of_getElem? h1) with ⟨_, _, h3⟩ | ⟨_, _, _, _, _, h3⟩ | ⟨_, _, h3⟩ <;>
    · cases h3
      rcases h2 with ⟨_, h2⟩ | ⟨_, _, h2⟩ <;> cases h2

theorem lowly_op (hw : ∀ q ∈ tr, Lowly img x q) {b s l k p : Nat} {ly : List (Nat × Nat)}
    (h : tr.op img i = some (.alloc b s l k p ly)) : k ≠ 1 ∧ b + s ≤ x := by
  cases h4 : tr[i]? with
  | none =>
    unfold S.STrace.op at h
    rw [h4] at h
    cases h
  | some q =>
    have h5 : S.STrace.op [q] img 0 = tr.op img i := by
      unfold S.STrace.op
      rw [h4]
      rfl
    exact hw q (List.mem_of_getElem? h4) _ _ _ _ _ _ (h5.trans h)

/-- A load above everything the image keeps for itself shows its word, and tells nothing. -/
theorem load_shows (h : ∀ q ∈ tr, Plainly q.2) (hw : ∀ q ∈ tr, Lowly img x q)
    (hL : ∀ q ∈ img.decl.locks, q.2.1 + q.2.2 ≤ x)
    {s : S.SState} {k r : Nat} {t : S.Thread} {d : S.GReg} {w : S.Mem} (hi : tr[i]? = some (s, .exec k r))
    (ht : s.threads k = some t) (hc : img.code r = some (.load d w)) (hx : img.decl.ctxOf t.entry = some c)
    (ha : t.addr w = x) :
    (∃ o a, S.recordIn img tr ref c 0 i = some (o, a, [], S.read64 (t.view s.mem) x, [])) ∧
      S.inputIn img tr ref c 0 i = none := by
  have h1 : ¬ S.OwnWord img tr i (t.addr w) := by
    rw [ha]
    rintro (⟨m, b, n, l, p, ly, h2, -, -, h3⟩ | ⟨q, h2, -, h3⟩)
    · exact absurd h3 (Nat.not_lt.mpr (lowly_op hw h2).2)
    · exact absurd h3 (Nat.not_lt.mpr (hL q h2))
  constructor
  · refine ⟨S.opIn img tr ref 0 i, S.placed img tr ref 0 i (t.addr w), ?_⟩
    unfold S.recordIn
    rw [if_pos (inner_start h i).1, show tr.thread i = some k by unfold S.STrace.thread; rw [hi]; rfl]
    dsimp only
    have h6 : tr.ctx img i k = some c := by
      unfold S.STrace.ctx S.STrace.threadAt
      rw [hi]
      show (s.threads k).bind _ = _
      rw [ht]
      exact hx
    rw [if_pos h6, hi]
    dsimp only
    rw [ht, hc]
    dsimp only
    rw [if_neg h1, ha]
  · unfold S.inputIn
    rw [if_pos (inner_start h i).1, hi]
    dsimp only
    rw [ht, hc]
    exact if_neg fun ⟨_, y, _, _, _, h2⟩ => inner_inside h h2

/-- What each step of the two lanes is, and what it marks. -/
theorem Lane.Does.step {L : Lane} {k a b : Nat} {e : Nat × Nat} {q : S.SState × S.SEv} (F : L.Fit img)
    (H : L.Does k e a b q) (hs : L.Shallow img x) (hb : b ≤ L.last) :
    Plainly q.2 ∧ Lowly img x q ∧ (b ≤ L.look → Loadless img q.2) ∧
      ∀ c, img.decl.ctxOf e ≠ some c → ∃ k t, ((∃ r, q.2 = .exec k r) ∨ ∃ m a r ps, q.2 = .call k m a r ps) ∧
        q.1.threads k = some t ∧ img.decl.ctxOf t.entry ≠ some c := by
  obtain ⟨s, e'⟩ := q
  obtain ⟨y, t, K, h1, h2, h3, h4, rfl, h5, h6⟩ := H
  cases h3
  have hy := Nat.lt_of_lt_of_le h2 hb
  refine ⟨.inl ⟨_, _, rfl⟩, fun b s' l k' p ly h => ?_, fun hl k' r h => ?_, fun c hc =>
    ⟨_, t, .inl ⟨_, rfl⟩, h4, hc⟩⟩
  · have h : ((img.ann (L.base + y)).bind fun o => (s.threads k).map fun t => o.read t) = _ := h
    rw [h4] at h
    obtain ⟨o, h7, h8⟩ := Option.bind_eq_some_iff.mp h
    exact hs y K t o _ _ _ _ _ _ (Nat.le_of_lt hy) h5 h6 h7 (Option.some.inj h8)
  · cases h
    obtain ⟨i, K', K'', g1, g2, g3⟩ := F.known y hy
    rw [F.at_ _ _ g1]
    refine ⟨fun d o h => ?_, fun l o q h => ?_⟩
    · cases h
      exact absurd (F.loads _ _ _ g1) (Nat.ne_of_lt (Nat.lt_of_lt_of_le h2 hl))
    · cases h
      cases g3

theorem Ours.step {A B : Lane} {n a : Nat} {q : S.SState × S.SEv} (D : Duo A B n img) (H : Ours A B a 0 q)
    (hs : A.Shallow img x) (ha : a ≤ A.look) :
    Plainly q.2 ∧ Lowly img x q ∧ Loadless img q.2 ∧
      ∀ c, c ≠ 0 → ∃ k t, ((∃ r, q.2 = .exec k r) ∨ ∃ m a r ps, q.2 = .call k m a r ps) ∧
        q.1.threads k = some t ∧ img.decl.ctxOf t.entry ≠ some c := by
  have hl : a ≤ A.last := Nat.le_trans ha (Nat.le_of_lt D.fitA.order.2.2)
  have h0 : ∀ c, c ≠ 0 → img.decl.ctxOf (0, 0) ≠ some c := fun c hc h =>
    hc (Option.some.inj (h.symm.trans D.ctxA))
  rcases H with H | ⟨args, r, t, y, K, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨y, _, _, -, h1, -⟩
  · obtain ⟨h1, h2, h3, h4⟩ := H.step D.fitA hs hl
    exact ⟨h1, h2, h3 ha, fun c hc => h4 c (h0 c hc)⟩
  · obtain ⟨s, e⟩ := q
    cases h1
    refine ⟨.inr (.inl ⟨_, _, _, _, _, rfl⟩), fun b s' l k' p ly h => ?_, nofun, fun c hc =>
      ⟨0, t, .inr ⟨_, _, _, _, rfl⟩, h2, by rw [h3]; exact h0 c hc⟩⟩
    have h : ((s.threads 0).bind fun t => (img.ann t.rip).map fun o => o.read t) = _ := h
    rw [h2] at h
    obtain ⟨o, h8, h9⟩ := Option.map_eq_some_iff.mp h
    rw [h5] at h8
    exact hs y K t o _ _ _ _ _ _ (Nat.le_trans h4 hl) h6 h7 h8 h9
  · exact absurd h1 (Nat.not_lt_zero y)

end told

end Gabbro.Core.Lang.M0a
