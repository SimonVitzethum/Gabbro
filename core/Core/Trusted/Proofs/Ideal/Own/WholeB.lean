module

public import Core.Trusted.Proofs.Ideal.Own.EventsB

/-
  Whole units follow from the guarantees on machine B (`whole_of_ruled`): every hidden step of a context touches a cell
  that context alone holds (`hidden_sole`), every event of somebody else that touches a word creates or uses a cell
  over it (`touch_user`), and between the two lies an event of the context that shows, or its end
  (`CellsKept.between`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {x : Execution}

/-- What the refinement of B needs of an execution: the memory guarantees, that a queued device write is an outside
    party's, no undeclared access (row 24), and no device reset and no warm restart alone (row 30). -/
structure Ruled (outside : Ctx → Bool) (x : Execution) : Prop where
  kept : CellsKept x
  spatial : Spatial x
  posted : ∀ w h e, x.event w = some (.devWrite h e) → outside e.ctx = true
  noRead : ∀ i l v, x.event i ≠ some (.undRead l v)
  noWrite : ∀ i l v, x.event i ≠ some (.undWrite l v)
  noReset : ∀ i d, x.event i ≠ some (.resetDev d)
  noWarm : ∀ i, x.event i ≠ some .crashWarm

/-- The event neither ends nor passes on a cell, and is no crash. -/
def Ev.quiet : Ev → Bool
  | .free .. | .quarantine .. | .revoke .. | .share .. | .grant .. | .preempt .. | .crash | .crashWarm => false
  | _ => true

theorem Ev.quiet_passesOn {e : Ev} (h : e.quiet = true) (b : Nat) : e.passesOn b = false := by
  cases e <;> first | rfl | cases h

theorem Ev.quiet_ends {e : Ev} (h : e.quiet = true) {i b g : Nat} (he : x.event i = some e) : ¬ x.Ends i b g := by
  rintro (⟨c, h', d, sh, h1, -⟩ | ⟨c, h', sh, h1, -⟩ | ⟨c, h', sh, h1, -⟩) <;> (cases he.symm.trans h1; cases h)

theorem Ev.quiet_crash {e : Ev} (h : e.quiet = true) {i : Nat} (he : x.event i = some e) : ¬ x.Crash i := by
  rintro (h1 | h1) <;> (cases he.symm.trans h1; cases h)

theorem Execution.Makes.size {c d a b s g b' s' g' : Nat} (h : x.Makes c a b s g) (h' : x.Makes d a b' s' g') :
    s = s' := by
  rcases h with ⟨o, l, k, p, du, y, sh, h⟩ | ⟨o, l, k, p, du, y, sh, n, h⟩ <;>
    rcases h' with ⟨o', l', k', p', du', y', sh', h'⟩ | ⟨o', l', k', p', du', y', sh', n', h'⟩ <;>
    (cases h.symm.trans h' <;> rfl)

/-- A cell in use was created, and has a word at its base. -/
theorem CellsKept.extent (K : CellsKept x) {i b g : Nat} (h : x.LiveAt i b g) :
    ∃ d a s, x.Makes d a b s g ∧ b ≤ b ∧ b < b + s := by
  obtain ⟨a, s, o, l, k, p, h1, -⟩ := h
  obtain ⟨d, h2⟩ := h1.makes
  exact ⟨d, a, s, h2, Nat.le_refl b, Nat.lt_add_of_pos_right (K.disjoint.1 _ _ _ _ _ _ _ _ h1).1⟩

/-- A step of a context on a live cell it holds and nobody passed on finds it alone with the cell. -/
theorem CellsKept.alone (K : CellsKept x) {i c t : Nat} {e : Ev} {h : Handle} (he : x.event i = some e)
    (hq : e.quiet = true) (hu : x.Holds c h i ∧ x.LiveAt i h.base h.gen)
    (hs : ∀ p e, p < i → x.event p = some e → e.passesOn h.base = false)
    (hc : ∃ d b s, x.Makes d b h.base s h.gen ∧ h.base ≤ t ∧ t < h.base + s) :
    ∃ a b s g, Sole x c i a b s g ∧ b ≤ t ∧ t < b + s := by
  obtain ⟨d, b, s, h1, h2, h3⟩ := hc
  obtain ⟨a, s', h4, h5⟩ := K.sole i c h hu.1 hs
  cases K.once h1 h5
  cases h1.size h5
  obtain ⟨-, h6⟩ := K.born hu.2 h5 ⟨e, he⟩
  obtain ⟨_, _, _, _, _, _, -, -, -, h7⟩ := hu.2
  refine ⟨b, h.base, s, h.gen, ⟨h5, h4, fun p e' h8 h9 => ?_, fun f h8 => ?_, fun k h8 h9 h10 => ?_⟩, h2, h3⟩
  · rcases Nat.lt_or_eq_of_le h8 with h8 | rfl
    · exact hs p e' h8 h9
    · cases he.symm.trans h9; exact Ev.quiet_passesOn hq _
  · rcases h7 f h8 with rfl | h9
    · exact (Ev.quiet_ends hq he h8).elim
    · exact K.wf.hbForward _ _ h9
  · rcases Nat.lt_or_eq_of_le h9 with h9 | rfl
    · exact h6 k h10 h8 h9
    · exact Ev.quiet_crash hq he h10

theorem or_false {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false := Bool.or_eq_false_iff.mp h

/-- **A hidden step of a context touches a cell that context alone holds.** -/
theorem hidden_sole {out : Ctx → Bool} (R : Ruled out x) {evs : List Ev} {dur : Option (Nat × Nat)} {e : Ev} {t : Nat}
    (hA : Agree x evs) (he : x.event evs.length = some e) (hv : visibleAfter dur evs e.untimed = false)
    (ht : e.touchesAt evs t = true) :
    ∃ a b s g, Sole x e.ctx evs.length a b s g ∧ b ≤ t ∧ t < b + s := by
  have K := R.kept
  cases e with
  | access h ev au d =>
      have h1 := (or_false (or_false hv).1).2
      obtain ⟨-, -, n, s, o, l, k, p, h2, h3, h4, -⟩ := R.spatial.1.1 _ h ev au d he
      obtain ⟨d', h5⟩ := h2.makes
      rw [← beq_iff_eq.mp ht]
      exact K.alone he rfl (K.uses he ⟨rfl, rfl⟩) (hA.kept h1) ⟨d', n, s, h5, h3, h4⟩
  | erase c h =>
      exact K.alone he rfl ((K.temporal.1 _ _ c h he ⟨rfl, rfl⟩).resolve_right fun h1 =>
          h1.elim (fun h1 => by obtain ⟨-, ⟨_, _, _, _, h1, -⟩, -⟩ := h1; cases he.symm.trans h1)
            fun h1 => hA.unrevoked K.wf (or_false hv).2 h1.2) (hA.kept (or_false hv).1)
        (hA.covers ht)
  | wrap c key dest =>
      have h1 := or_false hv
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · exact K.alone he rfl (K.uses (c := c) (h := key) he ⟨rfl, rfl⟩) (hA.kept h1.1)
          (hA.covers ht)
      · obtain ⟨hd, h2, h3, -, h4⟩ := K.temporal.2.1 _ _ _ _ he
        rw [← beq_iff_eq.mp ht, ← h3]
        exact K.alone he rfl ⟨h2, h4⟩ (hA.kept (h3 ▸ h1.2)) (K.extent h4)
  | ctEq c a b du fa fb told =>
      have h1 := or_false hv
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · have h2 := K.uses (c := c) (h := a) he ⟨rfl, Or.inl rfl⟩
        rw [← beq_iff_eq.mp ht]
        exact K.alone he rfl h2 (hA.kept h1.1) (K.extent h2.2)
      · have h2 := K.uses (c := c) (h := b) he ⟨rfl, Or.inr rfl⟩
        rw [← beq_iff_eq.mp ht]
        exact K.alone he rfl h2 (hA.kept h1.2) (K.extent h2.2)
  | crypto c key nonce p au du nf =>
      have h1 := or_false hv
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · exact K.alone he rfl (K.uses (c := c) (h := key) he ⟨rfl, rfl⟩)
          (hA.kept (or_false h1.1).2) (hA.covers ht)
      · cases nonce with
        | none => cases ht
        | some n =>
            obtain ⟨l, v⟩ := n
            obtain ⟨hn, h2, h3, h4⟩ := K.temporal.2.2.1 _ _ _ _ _ _ _ _ _ he
            have h5 : l = t := beq_iff_eq.mp ht
            rw [← h5, ← h3]
            exact K.alone he rfl ⟨h2, h4⟩ (hA.kept (h3 ▸ h1.2)) (K.extent h4)
  | _ => first | (cases ht; done) | cases hv

/-- Who uses a live cell it holds stands in the life of that cell. -/
theorem CellsKept.user (K : CellsKept x) {c d j t : Nat} {e : Ev} {h : Handle} (hd : d ≠ c) (he : x.event j = some e)
    (h1 : ¬ x.Crash j) (hu : x.Holds d h j ∧ x.LiveAt j h.base h.gen)
    (hc : ∃ d b s, x.Makes d b h.base s h.gen ∧ h.base ≤ t ∧ t < h.base + s) : User x c j t := by
  obtain ⟨d', b, s, h2, h3, h4⟩ := hc
  obtain ⟨_, _, _, _, _, _, -, -, -, h5⟩ := hu.2
  refine .holds hd (Nat.le_refl j) ⟨e, he⟩ hu.1 hu.2 ⟨d', h2⟩ h3 h4 (fun f hf => ?_) fun k h6 h7 h8 => ?_
  · rcases h5 f hf with rfl | h6
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (K.wf.hbForward _ _ h6)
  · cases Nat.le_antisymm h6 h7; exact h1 h8

/-- The landing of a queued device write stands in the life of the cell written. -/
theorem Ruled.landing {out : Ctx → Bool} (R : Ruled out x) {c j w : Nat} {e : Event} {h : Handle}
    (hc : out c = false) (hw : x.event w = some (.devWrite h e)) (hj : w < j) (hl : x.LiveAt w h.base h.gen)
    (hend : ¬ x.EndedBefore h.base h.gen j) (hcr : ∀ k, w < k → k < j → x.event k ≠ some .crash)
    (hq : x.event j ≠ some .crash) : User x c j e.loc := by
  have hu := R.kept.uses (c := e.ctx) (h := h) hw ⟨rfl, rfl⟩ nofun nofun
  obtain ⟨-, -, -, n, s, o, l, k, p, h2, h3, h4, -⟩ := R.spatial.1.2 _ h e hw
  obtain ⟨d', h5⟩ := h2.makes
  refine .holds (fun h6 => ?_) (Nat.le_of_lt hj) ⟨_, hw⟩ hu.1 hl ⟨d', h5⟩ h3 h4
    (fun f hf => Nat.le_of_not_lt fun h6 => hend ⟨f, h6, hf⟩) fun k h6 h7 h8 => ?_
  · have h7 := R.posted w h e hw
    rw [h6, hc] at h7; cases h7
  · rcases h8 with h8 | h8
    · rcases Nat.lt_or_eq_of_le h6 with h6 | rfl
      · rcases Nat.lt_or_eq_of_le h7 with h7 | rfl
        · exact hcr k h6 h7 h8
        · exact hq h8
      · cases hw.symm.trans h8
    · exact R.noWarm k h8

/-- **Whoever else touches a word creates, uses or gives back a cell over it.** -/
theorem touch_user {out : Ctx → Bool} (R : Ruled out x) {evs : List Ev} {e : Ev} {c j t : Nat} (hA : Agree x evs)
    (he : x.event j = some e) (hc : out c = false) (ho : e.ofHw = false → e.ctx ≠ c)
    (ht : e.touchesAt evs t = true) : User x c j t := by
  have K := R.kept
  have use : ∀ {h : Handle}, e.Uses e.ctx h → (∀ d h' du sh, e ≠ .free d h' du sh) → (∀ d h', e ≠ .erase d h') →
      e.ofHw = false → (∃ d b s, x.Makes d b h.base s h.gen ∧ h.base ≤ t ∧ t < h.base + s) → User x c j t :=
    fun hu hf hr hh h1 => K.user (ho hh) he
      (fun h2 => by rcases h2 with h2 | h2 <;> (cases he.symm.trans h2; cases hh)) (K.uses he hu hf hr) h1
  have calm : ∀ {e' : Ev}, x.event j = some e' → e'.ofHw = false → ¬ x.Crash j := fun h1 h2 h3 => by
    rcases h3 with h3 | h3 <;> (cases h1.symm.trans h3; cases h2)
  cases e with
  | alloc d b s g o l k p du y sh =>
      have h1 := decide_eq_true_iff.mp ht
      exact .makes (ho rfl) (Or.inl ⟨o, l, k, p, du, y, sh, he⟩) h1.1 h1.2
  | allocFresh d b s g o l k p du y sh n =>
      have h1 := decide_eq_true_iff.mp ht
      exact .makes (ho rfl) (Or.inr ⟨o, l, k, p, du, y, sh, n, he⟩) h1.1 h1.2
  | free d h du sh =>
      rcases K.temporal.1 j _ d h he ⟨rfl, rfl⟩ with h1 | h1
      · exact K.user (ho rfl) he (calm he rfl) h1 (hA.covers ht)
      · obtain ⟨d', b, s, h2, h3, h4⟩ := hA.covers ht
        exact .reclaims (h1.imp id fun h1 => by cases h1.1) ⟨d', h2⟩ h3 h4
  | grant d d' h au sh => exact K.user (ho rfl) he (calm he rfl) (K.confined _ _ _ _ _ _ he) (hA.covers ht)
  | share d d' h sh => exact K.user (ho rfl) he (calm he rfl) (K.shares _ _ _ _ _ he) (hA.covers ht)
  | erase d h =>
      rcases K.temporal.1 j _ d h he ⟨rfl, rfl⟩ with h1 | h1
      · exact K.user (ho rfl) he (calm he rfl) h1 (hA.covers ht)
      · obtain ⟨d', b, s, h2, h3, h4⟩ := hA.covers ht
        exact .reclaims (h1.imp id fun h1 => ⟨⟨d, he⟩, h1.2⟩) ⟨d', h2⟩ h3 h4
  | persist d h => exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl (hA.covers ht)
  | quarantine d h sh => exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl (hA.covers ht)
  | revoke d h sh => exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl (hA.covers ht)
  | protect d h sh => exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl (hA.covers ht)
  | access h ev au d =>
      obtain ⟨-, -, n, s, o, l, k, p, h2, h3, h4, -⟩ := R.spatial.1.1 _ h ev au d he
      obtain ⟨d', h5⟩ := h2.makes
      rw [beq_iff_eq.mp ht] at h3 h4
      exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl ⟨d', n, s, h5, h3, h4⟩
  | devWrite h ev =>
      obtain ⟨-, -, -, n, s, o, l, k, p, h2, h3, h4, -⟩ := R.spatial.1.2 _ h ev he
      obtain ⟨d', h5⟩ := h2.makes
      rw [beq_iff_eq.mp ht] at h3 h4
      exact use (h := h) ⟨rfl, rfl⟩ nofun nofun rfl ⟨d', n, s, h5, h3, h4⟩
  | drainDevTo h ev v =>
      obtain ⟨-, -, -, -, -, -, -, h1, h2⟩ := K.temporal
      obtain ⟨w, h3⟩ := h1 _ _ _ _ he
      obtain ⟨h4, h5, -⟩ := h2 _ _ _ _ w he h3
      rw [← beq_iff_eq.mp ht]
      exact R.landing hc h3.1 h3.2.2.2.1 h4 h5 (fun k h6 h7 => (h3.2.2.2.2.1 k h6 h7).2.1) fun h => by
        cases he.symm.trans h
  | drainDev l =>
      obtain ⟨-, -, -, -, -, h1, h2, -⟩ := K.temporal
      obtain ⟨w, h, ev, h3⟩ := h2 _ _ he
      obtain ⟨h4, h5, -⟩ := h1 _ _ w h ev he h3
      rw [← beq_iff_eq.mp ht, ← h3.2.2.1]
      exact R.landing hc h3.1 h3.2.2.2.1 h4 h5 h3.2.2.2.2.2.2.1 fun h => by cases he.symm.trans h
  | crypto d key nonce p au du nf =>
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · exact use (h := key) ⟨rfl, rfl⟩ nofun nofun rfl (hA.covers ht)
      · cases nonce with
        | none => cases ht
        | some n =>
            obtain ⟨l, v⟩ := n
            obtain ⟨hn, h2, h3, h4⟩ := K.temporal.2.2.1 _ _ _ _ _ _ _ _ _ he
            have h5 : l = t := beq_iff_eq.mp ht
            rw [← h5, ← h3]
            exact K.user (ho rfl) he (calm he rfl) ⟨h2, h4⟩ (K.extent h4)
  | wrap d key dest =>
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · exact use (h := key) ⟨rfl, rfl⟩ nofun nofun rfl (hA.covers ht)
      · obtain ⟨hd, h2, h3, -, h4⟩ := K.temporal.2.1 _ _ _ _ he
        rw [← beq_iff_eq.mp ht, ← h3]
        exact K.user (ho rfl) he (calm he rfl) ⟨h2, h4⟩ (K.extent h4)
  | ctEq d a b du fa fb told =>
      rcases Bool.or_eq_true_iff.mp ht with ht | ht
      · have h2 := K.uses (c := d) (h := a) he ⟨rfl, Or.inl rfl⟩
        rw [← beq_iff_eq.mp ht]
        exact K.user (ho rfl) he (calm he rfl) h2 (K.extent h2.2)
      · have h2 := K.uses (c := d) (h := b) he ⟨rfl, Or.inr rfl⟩
        rw [← beq_iff_eq.mp ht]
        exact K.user (ho rfl) he (calm he rfl) h2 (K.extent h2.2)
  | undRead l v => exact (R.noRead _ _ _ he).elim
  | undWrite l v => exact (R.noWrite _ _ _ he).elim
  | resetDev d => exact (R.noReset _ _ he).elim
  | _ => cases ht

end Gabbro.Core.Axiomatic
