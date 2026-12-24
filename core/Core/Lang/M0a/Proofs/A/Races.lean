module

public import Core.Lang.M0a.Proofs.A.Life

/-
  Race freedom of the runs of the stage: the program and an outside party meet at a word only when the cell of the one
  has ended before the cell of the other began, and that orders the two accesses, as far as the outside parties order
  what they pass among each other.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {outside : Ctx → Bool} {cs qs : List Nat} {init : State} {run : Run} {i j : Nat}

theorem crash_after (hf : run[j]? = some .crash) (hi : run[i]? = some r) (h : i < j) : StepHb run i j :=
  .sync ⟨h, .inr (.inr (.inr (.inl ⟨⟨r, hi⟩, .inl hf⟩)))⟩

theorem crash_before (hf : run[i]? = some .crash) (hi : run[j]? = some r) (h : i < j) : StepHb run i j :=
  .sync ⟨h, .inr (.inr (.inr (.inr (.inl ⟨.inl hf, r, hi⟩))))⟩

/-- An access of a run: its cell, live, with the word in it, and who made the cell. -/
theorem Mildly.touched (h : Mildly outside cs qs init run) {c : Ctx} {v : Cap} {e : Event} {a : Option Msg} {d : Nat}
    (hi : run[i]? = some (.access c v e a d)) : ∃ x, (init.after (run.take i)).cells v.loc = some x ∧ x.state = .live ∧
      v.gen = x.gen ∧ (v.loc ≤ e.loc ∧ e.loc < v.loc + x.size) ∧ e.ctx = c ∧ v ∈ (init.after (run.take i)).held c ∧
      (outside c = false ∧ (init.after (run.take i)).creator v.loc x.gen = c ∨
        outside c = true ∧ outside ((init.after (run.take i)).creator v.loc x.gen) = true ∧ e.order = .rlx) := by
  obtain ⟨⟨h1, x, h2, h3, h4⟩, ⟨y, h5, h6, h7⟩, _, _, _, _, _, h8, _, h9⟩ := h.steps i _ hi
  rw [h2] at h5
  cases h5
  exact ⟨x, h2, h3, h4, ⟨h6, h7⟩, h8.1, h1, h9.imp (fun h => ⟨h.1, h4 ▸ h.2⟩) fun h => ⟨h.1, h4 ▸ h.2.1, h.2.2⟩⟩

theorem inside_ne {c d : Ctx} (h1 : outside c = false) (h2 : outside d = true) : d ≠ c := fun h => by
  rw [h, h1] at h2
  cases h2

section meet

variable (h : Mildly outside cs qs init run)

include h

/-- Cells of two makers never hold a word at the same time. -/
theorem Mildly.apart_at {n b d l : Nat} {x y : Ref.Cell} (hx : (init.after (run.take n)).cells b = some x)
    (hy : (init.after (run.take n)).cells d = some y) (hxl : x.state = .live) (hyl : y.state = .live)
    (h1 : b ≤ l ∧ l < b + x.size) (h2 : d ≤ l ∧ l < d + y.size)
    (hm : (init.after (run.take n)).creator d y.gen ≠ (init.after (run.take n)).creator b x.gen) : False := by
  by_cases hb : b = d
  · subst hb
    rw [hx] at hy
    cases hy
    exact hm rfl
  · rcases (h.at_ n).apart b d x y hx hy (by rw [hxl]; exact nofun) (by rw [hyl]; exact nofun) hb with h3 | h3
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h3 h2.1))
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2.2 (Nat.le_trans h3 h1.1))

/-- An access of a context of the program before one of any other context. -/
theorem Mildly.mine_first (h1 : ∀ b, init.cells b = none) (h2 : ∀ c, init.held c = [])
    {c₀ c : Ctx} {v w : Cap} {e f : Event} {a a' : Option Msg} {d d' : Nat} (hij : i < j)
    (hi : run[i]? = some (.access c₀ v e a d)) (hj : run[j]? = some (.access c w f a' d')) (h0 : outside c₀ = false)
    (hc : c ≠ c₀) (hl : e.loc = f.loc) : StepHb run i j := by
  obtain ⟨x, h3, h4, _, h5, _, _, h6⟩ := h.touched hi
  obtain ⟨y, h7, h8, h9, h10, _, hw, h11⟩ := h.touched hj
  have hm := h6.elim And.right fun h => absurd (h0.symm.trans h.1) Bool.false_ne_true
  have ho : (init.after (run.take j)).creator w.loc y.gen ≠ c₀ := h11.elim (fun h => by rw [h.2]; exact hc) fun h =>
    inside_ne h0 h.2.1
  obtain ⟨z, h12, _, h13⟩ := h.known h2 j c w hw
  rw [h7] at h12
  cases h12
  obtain ⟨g, r, h14, h15, h16, h17, h18⟩ := h13 h9 h8
  have hgj := h18 j _ (Nat.le_refl j) hj rfl rfl
  have hig : i < g := by
    rcases Nat.lt_trichotomy i g with h | rfl | hgi
    · exact h
    · rw [hi] at h15
      cases h15
      cases h16
    · have hy := h17 i hgi (Nat.le_of_lt hij)
      obtain ⟨_, _, _, h19⟩ := h.lasts hy (Nat.le_of_lt hij)
      exact (h.apart_at h3 hy h4 h8 h5 (hl ▸ h10) (by rw [hm, ← h19 _ (Nat.le_refl _)]; exact ho)).elim
  rcases h.until h3 h4 (Nat.le_of_lt hig) with h19 | ⟨k, h19, h20, h21, h22⟩
  · exact ((h.steps g r h15).clash (h19 g (Nat.le_of_lt hig) (Nat.le_refl g)) h4 h16 h5 (hl ▸ h10)).elim
  · have hik : i < k := by
      refine Nat.lt_of_le_of_ne h19 fun he => ?_
      subst he
      rw [hi] at h22
      rcases h22 with h22 | ⟨_, _, _, _, h22, _⟩ <;> cases h22
    rcases h22 with h22 | ⟨_, via, m, sh, h22, h23, h24, _⟩
    · exact (crash_after h22 hi hik).trans (crash_before h22 hj (Nat.lt_trans h20 h14))
    · rw [hm] at h24
      subst h24
      obtain ⟨b, q, h24, h25, h26, h27⟩ := h.birth h1 h3 h4
      have still : ∀ t, b < t → t ≤ k → (init.after (run.take t)).cells v.loc = some x := fun t h28 h29 =>
        (Nat.le_total t i).elim (h27 t h28) fun h => h21 t h h29
      refine (StepHb.po hik hi h22 rfl rfl rfl).trans (.trans (.sync ⟨h20, .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨_, via, m, sh, w.loc, y.size, b, x.size, h22, ?_, Nat.lt_trans h24 hik, ?_, fun t h28 h29 sz h30 => ?_, ?_,
          ?_⟩))))))⟩) hgj)
      · rw [h15]
        exact h16
      · rw [h25, h23]
        exact h26
      · obtain ⟨p, h31, h32⟩ := Option.bind_eq_some_iff.mp h30
        rw [h23] at h32
        cases p with
        | alloc =>
          cases h32
          have := (h.steps t _ h31).2.1 x (still t h28 (Nat.le_of_lt h29))
          rw [h4] at this
          cases this
        | allocFresh => exact h.steps t _ h31
        | _ => cases h32
      · rw [h23]
        exact Nat.lt_of_le_of_lt (hl ▸ h10.1) h5.2
      · rw [h23]
        exact Nat.lt_of_le_of_lt (hl ▸ h5.1) h10.2

/-- An access of the outside before one of the program: only a crash ends the cell of the outside. -/
theorem Mildly.theirs_first (h1 : ∀ b, init.cells b = none) {c₀ c : Ctx} {v w : Cap} {e f : Event}
    {a a' : Option Msg} {d d' : Nat} (hij : i < j) (hi : run[i]? = some (.access c w f a' d'))
    (hj : run[j]? = some (.access c₀ v e a d)) (h0 : outside c₀ = false) (hc : outside c = true) (hl : e.loc = f.loc) :
    StepHb run i j := by
  obtain ⟨x, h3, h4, _, h5, _, _, h6⟩ := h.touched hj
  obtain ⟨y, h7, h8, h9, h10, _, _, h11⟩ := h.touched hi
  have hm := h6.elim And.right fun h => absurd (h0.symm.trans h.1) Bool.false_ne_true
  obtain ⟨_, ho', _⟩ := h11.elim (fun h => absurd (h.1.symm.trans hc) Bool.false_ne_true) id
  obtain ⟨g, r, h14, h15, h16, h17⟩ := h.birth h1 h3 h4
  have hig : i < g := by
    rcases Nat.lt_trichotomy i g with h | rfl | hgi
    · exact h
    · rw [hi] at h15
      cases h15
      cases h16
    · have hx := h17 i hgi (Nat.le_of_lt hij)
      obtain ⟨_, _, _, h19⟩ := h.lasts hx (Nat.le_of_lt hij)
      exact (h.apart_at hx h7 h4 h8 h5 (hl ▸ h10) (by
        rw [← h19 _ (Nat.le_refl _), hm]; exact inside_ne h0 ho')).elim
  rcases h.until h7 h8 (Nat.le_of_lt hig) with h19 | ⟨k, h19, h20, h21, h22 | ⟨_, _, _, _, _, _, h22, h23⟩⟩
  · exact ((h.steps g r h15).clash (h19 g (Nat.le_of_lt hig) (Nat.le_refl g)) h8 h16 (hl ▸ h10) h5).elim
  · have hik : i < k := by
      refine Nat.lt_of_le_of_ne h19 fun he => ?_
      subst he
      rw [hi] at h22
      cases h22
    exact (crash_after h22 hi hik).trans (crash_before h22 hj (Nat.lt_trans h20 h14))
  · rw [h22, h23] at ho'
    cases ho'

/-- Two accesses of a word in different contexts, one of them not atomic, are ordered. -/
theorem Mildly.met (h1 : ∀ b, init.cells b = none) (h2 : ∀ c, init.held c = []) {c c' : Ctx}
    {v w : Cap} {e f : Event} {a a' : Option Msg} {d d' : Nat} (hi : run[i]? = some (.access c v e a d))
    (hj : run[j]? = some (.access c' w f a' d')) (hc : Conflict e f) (ha : e.order.atomic = false ∨
      f.order.atomic = false) :
    StepHb run i j ∨ StepHb run j i := by
  obtain ⟨hl, hne, _⟩ := hc
  obtain ⟨_, _, _, _, _, rfl, _, h3⟩ := h.touched hi
  obtain ⟨_, _, _, _, _, rfl, _, h4⟩ := h.touched hj
  have hij : i ≠ j := fun he => by
    subst he
    injection Option.some.inj (hi.symm.trans hj) with _ _ h5
    exact hne (congrArg Event.ctx h5)
  rcases h3 with ⟨h3, _⟩ | ⟨h3, _, h5⟩
  · rcases Nat.lt_or_gt_of_ne hij with hij | hij
    · exact .inl (h.mine_first h1 h2 hij hi hj h3 hne.symm hl)
    · rcases h4 with ⟨h4, _⟩ | ⟨h4, _⟩
      · exact .inr (h.mine_first h1 h2 hij hj hi h4 hne hl.symm)
      · exact .inr (h.theirs_first h1 hij hj hi h3 h4 hl)
  · rcases h4 with ⟨h4, _⟩ | ⟨_, _, h6⟩
    · rcases Nat.lt_or_gt_of_ne hij with hij | hij
      · exact .inl (h.theirs_first h1 hij hi hj h4 h3 hl.symm)
      · exact .inr (h.mine_first h1 h2 hij hj hi h4 hne hl.symm)
    · rw [h5, h6] at ha
      exact ha.elim nofun nofun

/-- Only the program ends cells, and every use of such a cell is of the context that ends it. -/
theorem Mildly.used {u e : Cap} (hi : (run[i]?).bind Step.capUsed = some u) (hj : (run[j]?).bind Step.capEnded = some e)
    (hl : u.loc = e.loc) (hg : u.gen = e.gen) (hij : i < j) : StepHb run i j := by
  obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp hi
  obtain ⟨s, h3, h4⟩ := Option.bind_eq_some_iff.mp hj
  have hm := h.steps i r h1
  cases s with
  | free c via k sh =>
    cases h4
    obtain ⟨h0, _, _, h5, _⟩ := h.steps j _ h3
    have made : ∀ {c'}, Usable (init.after (run.take i)) c' u →
        (init.after (run.take i)).creator u.loc u.gen = c := by
      rintro c' ⟨_, x, h6, _, h7⟩
      obtain ⟨_, _, _, h9⟩ := h.lasts h6 (Nat.le_of_lt hij)
      rw [← h9 _ (Nat.le_of_eq h7), hl, hg, h5]
    have mine : r.ctx = c → r.ofHw = false → StepHb run i j := fun hr hw => .po hij h1 h3 hr hw rfl
    have theirs : ∀ {c'}, Usable (init.after (run.take i)) c' u →
        outside ((init.after (run.take i)).creator u.loc u.gen) = true → StepHb run i j := fun h6 h8 =>
      absurd (made h6) (inside_ne h0 h8)
    cases r with
    | access c via' ev a d =>
      cases h2
      rcases hm.2.2.2.2.2.2.2.2.2 with h6 | h6
      · exact mine (h6.2.symm.trans (made hm.1)) rfl
      · exact theirs hm.1 h6.2.1
    | free => cases h2; exact mine (hm.2.2.2.1.symm.trans (made hm.2.1)) rfl
    | grant => cases h2; exact theirs hm.2.1 hm.2.2.1
    | share => cases h2; exact theirs hm.2.1 hm.2.2.1
    | alloc | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch
      | flushDev | writeBack | spec | noise | clockJump | crash =>
      cases h2
    | _ => exact hm.elim
  | quarantine | revoke => exact (h.steps j _ h3).elim
  | _ => cases h4

/-- No step but an access reads or writes a word. -/
theorem Mildly.no_word {r : Step} {l : Loc} (hi : run[i]? = some r) : ¬ (r.ReadsMem l ∨ r.WritesMem l) := by
  have hm := h.steps i r hi
  cases r with
  | ctEq | crypto | wrap => exact hm.elim
  | _ => exact fun h => h.elim id id

/-- Race freedom, from any start without cells. -/
theorem Mildly.raceFree (h1 : ∀ b, init.cells b = none) (h2 : ∀ c, init.held c = []) :
    RaceFree init run := by
  have no : ∀ {k : Nat} {r : Step}, (∀ s, ¬ Mild outside cs qs s r) → run[k]? = some r → False := fun hr hk =>
    hr _ (h.steps _ _ hk)
  refine ⟨fun i j hr => ?_, fun i f c cap e sh h3 ho h4 hl hg h5 => ?_, fun _ _ _ _ _ _ _ h3 =>
      (no (fun _ => id) h3).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h3 => (no (fun _ => id) h3).elim, fun _ _ _ _ _ _ _ h3 => (no (fun _ => id) h3).elim,
    fun _ _ _ _ _ _ h3 => (no (fun _ => id) h3).elim⟩
  · rcases hr with ⟨_, _, _, _, _, _, _, _, _, _, h3, h4, h5, h6, h7, h8⟩ | ⟨_, _, h3, h4, h5, h6, h7, h8⟩ |
      ⟨_, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, h3, h4, _⟩ | ⟨_, _, _, h3, _, h4,
        _⟩ |
      ⟨_, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, h3, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, h3, _⟩ |
      ⟨_, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h3, _⟩ |
      ⟨_, _, _, _, _, _, h3, _⟩
    · exact (h.met h1 h2 h3 h4 h5 (h6.imp_right fun h6 => h6.elim id fun hm => absurd
        ((h.steps _ _ h3).2.2.2.2.2.2.2.2.1.1.trans (h.steps _ _ h4).2.2.2.2.2.2.2.2.1.1.symm) hm.1)).elim h7 h8
    · exact h8 (h.used h3 h4 h5 h6 h7)
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact h.no_word h3 h4
    · exact h.no_word h3 (.inr h4)
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
    · exact no (fun _ => id) h3
  · obtain ⟨s, h6, h7⟩ := Option.bind_eq_some_iff.mp h4
    have hm := h.steps f s h6
    cases s with
    | free c' via k sh' =>
      cases h7
      obtain ⟨x, h8, h9, h10⟩ := h.owed h2 ho
      obtain ⟨h11, ⟨_, y, h12, _, h13⟩, _, h14, _⟩ := hm
      obtain ⟨_, _, _, h15⟩ := h.lasts h12 (Nat.le_of_lt h5)
      refine .po h5 h6 h3 ?_ rfl rfl
      rw [← h10 (h.steps i _ h3).1, ← hl, ← hg, h15 _ (Nat.le_of_eq h13), h14]
      rfl
    | quarantine | revoke => exact hm.elim
    | _ => cases h7

end meet

end Gabbro.Core.Lang.M0a
