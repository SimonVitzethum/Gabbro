module

public import Core.Lang.M0a.Proofs.Image.Compare.Veil.Same

/-
  What the two runs are given: the run beside gets the same answers within `ℓ` and zero for every other one, the same
  acts of the environment, and the host makes the same free choices.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {hid : Nat → Bool} {img : SImage} {Γ : Nat → Level} {os : Os} {hw : SHw} {c : OsContract} {ℓ : Nat}
  {tr tr' : STrace} {Z : Prop}

theorem filterMap_same {α β : Type} {l : List α} {f g : α → Option β} (h : ∀ a ∈ l, f a = g a) :
    l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filterMap_cons, List.filterMap_cons, h a (.head _), ih fun b hb => h b (.tail _ hb)]

/-- A thread at a call without an answer asks the same beside. -/
theorem Both.asks (h : Both img os hw ℓ Z hid Γ tr tr') {i : Nat} {s s' : SState} {e : SEv} {k : Nat}
    (h1 : tr[i]? = some (s, e)) (h2 : Mirror img ℓ hid Γ s s') (he : e = .intr k ∨ e = .miss k) :
    ∃ t t', s.threads k = some t ∧ s'.threads k = some t' ∧ t.reg .rax = t'.reg .rax ∧
      (t'.args = t.args ∨ (t.reg .rax = 1 ∧ t'.args.length = t.args.length ∧ ∀ j, j ≠ 2 →
        t'.args[j]? = t.args[j]?)) := by
  obtain ⟨u, f, hr⟩ := h.steps
  obtain ⟨v, h3, -⟩ := hr.at_ h1
  have h4 := h.known _ (List.mem_of_getElem? h1)
  have key : ∀ t, s.threads k = some t → t.done = false → img.code t.rip = some .syscall →
      ∃ t t', s.threads k = some t ∧ s'.threads k = some t' ∧ t.reg .rax = t'.reg .rax ∧
      (t'.args = t.args ∨ (t.reg .rax = 1 ∧ t'.args.length = t.args.length ∧ ∀ j, j ≠ 2 →
        t'.args[j]? = t.args[j]?)) := by
    intro t g1 g2 g3
    obtain ⟨t', g4, g5, g6, g7⟩ := h2.runs g1 g2
    obtain ⟨g8, g9⟩ := Twin.args h.veil g7 (h4 _ _ g1 g2) g3
    exact ⟨t, t', g1, g4, g8, g9.imp id (fun g => ⟨g.1, g.2.2⟩)⟩
  rcases he with rfl | rfl
  · cases h3 with
    | intr g1 g2 g3 g4 => exact key _ g1 g2 g4
  · cases h3 with
    | miss g1 g2 g3 => exact key _ g1 g2 g3

theorem Both.question (h : Both img os hw ℓ Z hid Γ tr tr') {i : Nat} {s s' : SState} {e : SEv} {k : Nat}
    (h1 : tr[i]? = some (s, e)) (h2 : Mirror img ℓ hid Γ s s') (he : e = .intr k ∨ e = .miss k) :
    ((s'.threads k).bind fun t => img.io.input (t.reg .rax) t.args) =
      (s.threads k).bind fun t => img.io.input (t.reg .rax) t.args := by
  obtain ⟨t, t', g1, g2, g3, g4⟩ := h.asks h1 h2 he
  rw [g1, g2, Option.bind_some, Option.bind_some, ← g3]
  rcases g4 with g4 | ⟨g4, -⟩
  · rw [g4]
  · rw [h.io, g4]; rfl

/-- **The host makes the same free choices beside.** -/
theorem Both.choices (h : Both img os hw ℓ Z hid Γ tr tr') : hostAnswers img tr' = hostAnswers img tr := by
  have hb : img.io.blind = true := by rw [h.io]; rfl
  have go : List.Forall₂ (fun p p' : SState × SEv => (Mirror img ℓ hid Γ p.1 p'.1 ∧ Beside img ℓ Z hid p.2 p'.2) ∧
      VeiledAt img ℓ hid Γ p.1 p.2) tr tr' := by
    refine List.forall₂_iff_get.mpr ⟨h.pair.length_eq, fun i h1 h2 => ?_⟩
    have h3 := (List.forall₂_iff_get.mp h.pair).2 i h1 h2
    exact ⟨h3, h.veiled.at_ (List.getElem?_eq_getElem h1)⟩
  refine filterMap_forall₂ go fun a b h1 => ?_
  obtain ⟨s, e⟩ := a
  obtain ⟨s', e'⟩ := b
  obtain ⟨⟨hm, h2⟩, hv⟩ := h1
  change Beside img ℓ Z hid e e' at h2
  cases h2 with
  | same e a => cases e <;> first | rfl | exact a.elim
  | @call k n r r' args args' a =>
    obtain ⟨-, -, h5, h6⟩ := a.io h.io
    dsimp only
    rw [h6, h5]
    split
    · rename_i h7
      have h8 : img.io.input n args = none := Option.isNone_iff_eq_none.mp h7
      have h9 : r' = r := by
        rcases a with ⟨-, a, -⟩ | ⟨-, -, q, a, -⟩ | ⟨-, a, -⟩
        · exact a
        · cases a.symm.trans h8
        · exact a
      have h10 : hostArgs img n args' = hostArgs img n args := by
        rcases a with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -, a1, b, -⟩
        · rw [a]
        · rw [a]
        · unfold hostArgs
          rw [h.io, a, if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
          refine List.ext_getElem? fun j => ?_
          rw [List.getElem?_mapIdx, List.getElem?_mapIdx]
          by_cases b5 : j = 2
          · subst b5
            by_cases b6 : 2 < args.length
            · rw [List.getElem?_eq_getElem b6, List.getElem?_eq_getElem (a1.symm ▸ b6)]
              rfl
            · rw [List.getElem?_eq_none (Nat.le_of_not_lt b6), List.getElem?_eq_none (a1 ▸ Nat.le_of_not_lt b6)]
          · rw [b j b5]
      rw [h9, h10]
      refine congrArg (fun x => some ((n, hostArgs img n args, x), r, [])) ?_
      cases h11 : img.io.reads n args with
      | none => rfl
      | some x =>
        have h12 := hm.threads k
        revert h12
        cases s.threads k <;> cases s'.threads k <;> intro h12
        · rfl
        · cases h12
        · cases h12
        · cases h12 with
          | some h12 =>
            refine List.map_congr_left fun o ho => ?_
            refine (SameMem.fold h12.buf hm.mem _ (hv.reads _ _ _ _ _ _ _ rfl h11 _ (Nat.le_add_right _ _) ?_)).symm
            exact Nat.add_lt_add_left (List.mem_range.mp ho) _
    · rfl
  | _ => rfl

/-- No comparison is revealed, so neither run is told one. -/
theorem Both.tolds (h : Both img os hw ℓ Z hid Γ tr tr') : tolds img tr' = tolds img tr := by
  have none' : ∀ tr : STrace, S.tolds img tr = [] := by
    intro tr
    refine List.filterMap_eq_nil_iff.mpr fun i _ => ?_
    have h1 : tr.reveals img i = none := by
      unfold STrace.reveals
      split
      · split
        · exact if_neg fun a => Bool.false_ne_true ((h.veil.told _ _).symm.trans a)
        · rfl
      · rfl
    rw [h1]
    rfl
  rw [none', none']

/-- **Every answer above `ℓ` is zero beside.** -/
theorem Both.zero (h : Both img os hw ℓ True hid Γ tr tr') : ∀ p ∈ inputs img false ℓ tr', p.2.1 = 0 ∧
    ∀ w ∈ p.2.2, ∀ b ∈ w.bytes, b = 0 := by
  intro p hp
  obtain ⟨i, -, h1⟩ := List.mem_filterMap.mp hp
  rcases h.pair.at_ i with ⟨-, h2⟩ | ⟨s, e, s', e', h3, h2, h4, h5⟩ <;> rw [h2] at h1
  · cases h1
  cases h5 with
  | same e a =>
    cases e with
    | call => exact a.elim
    | intr k =>
      dsimp only at h1
      split at h1
      · split at h1 <;> cases h1
      · cases h1
    | _ => cases h1
  | call k a =>
    dsimp only at h1
    split at h1
    · rename_i q hq
      split at h1
      · rename_i hl
        cases h1
        have hl' : ¬ Into (img.decl.qlabel q) ℓ := decide_eq_false_iff_not.mp hl
        rcases a with ⟨a, -, b⟩ | ⟨-, a, -⟩ | ⟨a, -⟩
        · rw [a] at hq
          exact (hl' (b _ hq)).elim
        · exact ⟨a trivial, nofun⟩
        · rw [h.io, a] at hq
          cases hq
      · cases h1
    · cases h1
  | _ => cases h1

/-- **The answers within `ℓ` are the same beside.** -/
theorem Both.inputs (h : Both img os hw ℓ Z hid Γ tr tr') : inputs img true ℓ tr' = inputs img true ℓ tr := by
  unfold S.inputs
  rw [h.pair.length]
  refine filterMap_same fun i _ => ?_
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h4, h5⟩ <;> rw [h1, h2]
  cases h5 with
  | same e a =>
    cases e with
    | call => exact a.elim
    | intr k =>
      obtain ⟨t, t', g1, g2, g3, g4⟩ := h.asks h1 h4 (.inl rfl)
      dsimp only
      rw [g1, g2]
      dsimp only
      rw [← g3]
      rcases g4 with g4 | ⟨g4, -⟩
      · rw [g4]
      · rw [h.io, g4]; rfl
    | _ => rfl
  | call k a =>
    dsimp only
    rw [(a.io h.io).2.2.2]
    split
    · rename_i q hq
      rcases a with ⟨-, a, -⟩ | ⟨-, -, q', a, b⟩ | ⟨a, -⟩
      · rw [a]
      · cases hq.symm.trans a
        have b' : ¬ (img.decl.qlabel q &&& ℓ = img.decl.qlabel q) := b
        rw [decide_eq_false_iff_not.mpr b']
        rfl
      · rw [h.io, a] at hq
        cases hq
    · rfl
  | _ => rfl

/-- **Every write of a party above `ℓ` is zero beside.** -/
theorem Both.quiet (h : Both img os hw ℓ True hid Γ tr tr') : ∀ p ∈ envIn img false ℓ tr', p.2.written = 0 := by
  intro p hp
  obtain ⟨i, -, h1⟩ := List.mem_filterMap.mp hp
  rcases h.pair.at_ i with ⟨-, h2⟩ | ⟨s, e, s', e', h3, h2, h4, h5⟩ <;> rw [h2] at h1
  · cases h1
  cases h5 with
  | same e a =>
    cases e with
    | outside p a' v =>
      dsimp only at h1
      split at h1
      · rename_i hl
        exact (decide_eq_false_iff_not.mp hl a).elim
      · cases h1
    | _ => cases h1
  | outside _ _ a =>
    dsimp only at h1
    split at h1
    · cases h1; exact a trivial
    · cases h1
  | _ => cases h1

/-- **What the environment does within `ℓ` is the same beside.** -/
theorem Both.env (h : Both img os hw ℓ True hid Γ tr tr') : envIn img true ℓ tr' = envIn img true ℓ tr := by
  unfold envIn
  rw [h.pair.length]
  refine filterMap_same fun i _ => ?_
  rcases h.pair.at_ i with ⟨h1, h2⟩ | ⟨s, e, s', e', h1, h2, h4, h5⟩ <;> rw [h1, h2]
  cases h5 with
  | same e a => cases e <;> rfl
  | spec _ a => rw [a trivial]
  | @outside p _ v v' _ a =>
    have a' : ¬ (img.decl.partyLabel p &&& ℓ = img.decl.partyLabel p) := a
    dsimp only
    rw [decide_eq_false_iff_not.mpr a']
    rfl
  | _ => rfl

end Gabbro.Core.S
