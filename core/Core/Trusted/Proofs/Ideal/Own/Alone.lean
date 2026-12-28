module

public import Core.Trusted.Proofs.Ideal.Own.Holders

/-
  A context alone with a cell. While it makes no visible step and is not ended (`Keeps`), a cell only it holds stays
  so (`Alone.next`), and a cell it holds and never passed on it held before (`Own.back`). In a memory-safe run no other
  step touches a word of such a cell (`Alone.untouched`), and the words of a hidden step lie in one (`hidden_own`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step takes no handle of `c` away, gives none of `c` on and does not end it. -/
def Keeps (c : Ctx) : Step → Prop
  | .alloc d .. | .allocFresh d .. | .free d .. | .quarantine d .. | .revoke d .. | .protect d .. | .grant d ..
    | .share d .. | .endCtx d .. | .switchDomain d .. => d ≠ c
  | .preempt d d' _ => d ≠ c ∧ d' ≠ c
  | .crash | .crashWarm | .restore _ | .resetDev _ => False
  | _ => True

/-- Context `c` holds the handle `cap` of the live cell `cell`, and nobody else holds a handle of it. -/
structure Alone (s : State) (c : Ctx) (cap : Cap) (cell : Cell) : Prop where
  held : cap ∈ s.held c
  at_ : s.cells cap.loc = some cell
  live : cell.state = .live
  gen : cap.gen = cell.gen
  only : ∀ d, d ≠ c → ∀ x ∈ s.held d, x.loc = cap.loc → x.gen ≠ cap.gen

/-- Context `c` holds the handle `cap` of the live cell `cell`, whose base was never passed on. -/
structure Own (s : State) (c : Ctx) (cap : Cap) (cell : Cell) : Prop where
  held : cap ∈ s.held c
  at_ : s.cells cap.loc = some cell
  live : cell.state = .live
  gen : cap.gen = cell.gen
  unshared : cap.loc ∉ s.sharedCells

theorem Own.alone {out : Ctx → Bool} {s : State} {c : Ctx} {cap : Cap} {cell : Cell} (h : Own s c cap cell)
    (hh : Holders out s) : Alone s c cap cell :=
  ⟨h.held, h.at_, h.live, h.gen, fun d hd x hx hl hg =>
    h.unshared (hh.shared c d cap h.held x hx cell (Ne.symm hd) hl h.at_ h.gen (hg.trans h.gen))⟩

/-- A cell usable by somebody else is another one. -/
theorem Alone.other {s : State} {c d : Ctx} {cap via : Cap} {cell : Cell} (h : Alone s c cap cell) (hd : d ≠ c)
    (hu : Usable s d via) : via.loc ≠ cap.loc := by
  intro hl
  obtain ⟨h1, x, h2, -, h3⟩ := hu
  rw [hl, h.at_] at h2
  cases h2
  exact h.only d hd via h1 hl (h3.trans h.gen.symm)

theorem Alone.reclaimed {s : State} {c : Ctx} {cap via : Cap} {cell : Cell} (h : Alone s c cap cell)
    (hu : Reclaims s via) : via.loc ≠ cap.loc := by
  intro hl
  obtain ⟨-, -, x, h2, h3, -⟩ := hu
  rw [hl, h.at_] at h2
  cases h2
  rw [h.live] at h3
  cases h3

theorem Alone.of {s t : State} {c : Ctx} {cap : Cap} {cell : Cell} (h : Alone s c cap cell)
    (h1 : t.cells cap.loc = s.cells cap.loc) (h2 : cap ∈ t.held c)
    (h3 : ∀ d, d ≠ c → ∀ x ∈ t.held d, x.loc ≠ cap.loc ∨ ∃ e, e ≠ c ∧ ∃ y ∈ s.held e, y.loc = x.loc ∧ y.gen = x.gen) :
    Alone t c cap cell :=
  ⟨h2, h1.trans h.at_, h.live, h.gen, fun d hd x hx hl hg => by
    rcases h3 d hd x hx with h4 | ⟨e, he, y, hy, h5, h6⟩
    · exact h4 hl
    · exact h.only e he y hy (h5.trans hl) (h6.trans hg)⟩

theorem upd_off {α : Type} (f : Nat → α) {a b : Nat} (v : α) (h : b ≠ a) : upd f a v b = f b := if_neg h
theorem upd_on {α : Type} (f : Nat → α) (a : Nat) (v : α) : upd f a v a = v := if_pos rfl

/-- A context that is alone with a cell stays so across every step that keeps its handles. -/
theorem Alone.next {s : State} {c : Ctx} {cap : Cap} {cell : Cell} (h : Alone s c cap cell) {r : Step}
    (hm : memorySafeAt s r) (hk : Keeps c r) : Alone (r.apply s) c cap cell := by
  -- somebody else gives handles up
  have less : ∀ {d : Ctx} {l : List Cap}, d ≠ c → (∀ x ∈ l, ∃ y ∈ s.held d, y.loc = x.loc ∧ y.gen = x.gen) →
      ∀ e, e ≠ c → ∀ x ∈ upd s.held d l e, x.loc ≠ cap.loc ∨ ∃ e, e ≠ c ∧ ∃ y ∈ s.held e, y.loc = x.loc ∧
        y.gen = x.gen := by
    intro d l hd hl e he x hx
    rcases mem_upd hx with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact Or.inr ⟨d, hd, hl x h1⟩
    · exact Or.inr ⟨e, he, x, h1, rfl, rfl⟩
  have fil : ∀ {d : Ctx} {p : Cap → Bool}, ∀ x ∈ (s.held d).filter p, ∃ y ∈ s.held d, y.loc = x.loc ∧ y.gen = x.gen :=
    fun x hx => ⟨x, (List.mem_filter.mp hx).1, rfl, rfl⟩
  have nil : ∀ {d : Ctx}, ∀ x ∈ ([] : List Cap), ∃ y ∈ s.held d, y.loc = x.loc ∧ y.gen = x.gen :=
    fun x hx => absurd hx List.not_mem_nil
  have mine : ∀ {d : Ctx} {l : List Cap}, d ≠ c → cap ∈ upd s.held d l c := fun hd => by
    rw [upd_off _ _ (Ne.symm hd)]; exact h.held
  -- somebody else creates a cell
  have new : ∀ {d : Ctx} {base : Loc} {x : Cell} {t : State}, d ≠ c → (∀ y, s.cells base = some y → y.state = .freed) →
      t.cells = upd s.cells base (some x) → (∃ g, t.held = upd s.held d (⟨base, g, true⟩ :: s.held d)) →
      Alone t c cap cell := by
    intro d base x t hd hb h1 ⟨g, h2⟩
    have hne : cap.loc ≠ base := fun h3 => by
      have h4 := hb cell (by rw [← h3]; exact h.at_)
      rw [h.live] at h4; cases h4
    refine h.of (by rw [h1]; exact upd_off _ _ hne) (by rw [h2]; exact mine hd) fun e he y hy => ?_
    rw [h2] at hy
    rcases mem_upd hy with ⟨-, h3⟩ | ⟨-, h3⟩
    · rcases List.mem_cons.mp h3 with rfl | h3
      · exact Or.inl (Ne.symm hne)
      · exact Or.inr ⟨d, hd, y, h3, rfl, rfl⟩
    · exact Or.inr ⟨e, he, y, h3, rfl, rfl⟩
  -- somebody passes a handle on
  have pass : ∀ {d d' : Ctx} {via : Cap} {f : Ctx → List Cap} {t : State}, d ≠ c → Usable s d via →
      (∀ e, ∀ x ∈ f e, x ∈ s.held e) → cap ∈ f c → t.cells = s.cells → t.held = upd f d' (s.given d d' via) →
      Alone t c cap cell := by
    intro d d' via f t hd hu hf hc h1 h2
    refine h.of (by rw [h1]) ?_ fun e he x hx => ?_
    · rw [h2]
      by_cases h3 : c = d'
      · rw [← h3, upd_on]
        unfold State.given
        split
        · exact List.mem_cons_of_mem _ h.held
        · exact List.mem_append_left _ h.held
      · rw [upd_off _ _ h3]; exact hc
    · rw [h2] at hx
      rcases mem_upd hx with ⟨rfl, h3⟩ | ⟨-, h3⟩
      · rcases mem_given.mp h3 with rfl | h3
        · exact Or.inl (h.other hd hu)
        · exact Or.inr ⟨_, he, x, h3, rfl, rfl⟩
      · exact Or.inr ⟨e, he, x, hf e x h3, rfl, rfl⟩
  have same : ∀ {t : State}, t.cells = s.cells → t.held = s.held → Alone t c cap cell := fun h1 h2 =>
    h.of (by rw [h1]) (by rw [h2]; exact h.held) fun e he x hx => Or.inr ⟨e, he, x, by rw [← h2]; exact hx, rfl, rfl⟩
  cases r with
  | alloc d base size label kind purpose dur layout exec shp => exact new hk hm.2.1 rfl ⟨_, rfl⟩
  | allocFresh d base size label kind purpose dur layout exec shp content => exact new hk hm.2.1 rfl ⟨_, rfl⟩
  | free d via dur shp =>
      have hne : via.loc ≠ cap.loc := hm.elim (fun h1 => h.other hk h1.1) h.reclaimed
      exact h.of (upd_off _ _ (Ne.symm hne)) (mine hk) (less hk fil)
  | quarantine d via shp => exact h.of (upd_off _ _ (Ne.symm (h.other hk hm))) (mine hk) (less hk fil)
  | revoke d via shp => exact h.of (upd_off _ _ (Ne.symm (h.other hk hm))) (mine hk) (less hk fil)
  | protect d via shp =>
      refine h.of rfl (mine hk) (less hk fun x hx => ?_)
      obtain ⟨y, hy, h1⟩ := List.mem_map.mp hx
      refine ⟨y, hy, ?_⟩
      subst h1
      split <;> exact ⟨rfl, rfl⟩
  | grant d d' via a shp =>
      refine pass hk hm (fun e x hx => ?_) (mine hk) rfl rfl
      rcases mem_upd hx with ⟨rfl, h1⟩ | ⟨-, h1⟩
      · exact (List.mem_filter.mp h1).1
      · exact h1
  | share d d' via shp => exact pass hk hm (fun _ _ h => h) h.held rfl rfl
  | endCtx d shp => exact h.of rfl (mine hk) (less hk nil)
  | switchDomain d dom shp => exact h.of rfl (mine hk) (less hk nil)
  | preempt d d' shp =>
      refine h.of rfl ?_ fun e he x hx => Or.inr ?_
      · change cap ∈ upd (upd s.held d _) d' [] c
        rw [upd_off _ _ (Ne.symm hk.2), upd_off _ _ (Ne.symm hk.1)]
        exact h.held
      · rcases mem_upd hx with ⟨-, h1⟩ | ⟨-, h1⟩
        · exact absurd h1 List.not_mem_nil
        · rcases mem_upd h1 with ⟨-, h1⟩ | ⟨-, h1⟩
          · rcases List.mem_append.mp h1 with h1 | h1
            · exact ⟨d', hk.2, x, h1, rfl, rfl⟩
            · exact ⟨d, hk.1, x, h1, rfl, rfl⟩
          · exact ⟨e, he, x, h1, rfl, rfl⟩
  | crash => exact hk.elim
  | crashWarm => exact hk.elim
  | restore snap => exact hk.elim
  | resetDev d => exact hk.elim
  | _ => exact same rfl rfl

/-- A cell a context holds and never passed on it held before every step that keeps its handles. -/
theorem Own.back {out : Ctx → Bool} {s : State} (hh : Holders out s) {c : Ctx} {cap : Cap} {cell : Cell} {r : Step}
    (hk : Keeps c r) (h : Own (r.apply s) c cap cell) : Own s c cap cell := by
  have mine : ∀ {d : Ctx} {l : List Cap}, d ≠ c → cap ∈ upd s.held d l c → cap ∈ s.held c := fun hd h1 => by
    rw [upd_off _ _ (Ne.symm hd)] at h1; exact h1
  -- the cell another context ends is not this one
  have ended : ∀ {b : Loc} {f : CellState}, f ≠ .live →
      upd s.cells b ((s.cells b).map fun x => { x with state := f }) cap.loc = some cell →
      s.cells cap.loc = some cell := by
    intro b f hf h1
    by_cases hb : cap.loc = b
    · rw [hb, upd_on] at h1
      obtain ⟨x, -, h2⟩ := Option.map_eq_some_iff.mp h1
      exact absurd (by rw [← h.live, ← h2]) hf
    · rw [upd_off _ _ hb] at h1; exact h1
  have new : ∀ {d : Ctx} {base : Loc} {x : Cell} {l : List Cap}, d ≠ c →
      x.gen = (s.cells base).elim 0 (fun y => y.gen + 1) → upd s.cells base (some x) cap.loc = some cell →
      cap ∈ upd s.held d l c → s.cells cap.loc = some cell := by
    intro d base x l hd hx h1 h2
    by_cases hb : cap.loc = base
    · rw [hb, upd_on] at h1
      cases h1
      obtain ⟨y, h3, h4⟩ := hh.known c cap (mine hd h2)
      rw [hb] at h3
      rw [h3] at hx
      have h5 : cap.gen = y.gen + 1 := h.gen.trans hx
      omega
    · rw [upd_off _ _ hb] at h1; exact h1
  cases r with
  | alloc d base size label kind purpose dur layout exec shp =>
      exact ⟨mine hk h.held, new hk rfl h.at_ h.held, h.live, h.gen, h.unshared⟩
  | allocFresh d base size label kind purpose dur layout exec shp content =>
      exact ⟨mine hk h.held, new hk rfl h.at_ h.held, h.live, h.gen, h.unshared⟩
  | free d via dur shp => exact ⟨mine hk h.held, ended (fun h => by cases h) h.at_, h.live, h.gen, h.unshared⟩
  | quarantine d via shp => exact ⟨mine hk h.held, ended (fun h => by cases h) h.at_, h.live, h.gen, h.unshared⟩
  | revoke d via shp => exact ⟨mine hk h.held, ended (fun h => by cases h) h.at_, h.live, h.gen, h.unshared⟩
  | protect d via shp => exact ⟨mine hk h.held, h.at_, h.live, h.gen, h.unshared⟩
  | grant d d' via a shp =>
      have hu : cap.loc ∉ via.loc :: s.sharedCells := h.unshared
      refine ⟨?_, h.at_, h.live, h.gen, fun h1 => hu (List.mem_cons_of_mem _ h1)⟩
      rcases mem_upd h.held with ⟨rfl, h1⟩ | ⟨-, h1⟩
      · rcases mem_given.mp h1 with rfl | h1
        · exact absurd List.mem_cons_self hu
        · exact h1
      · exact mine hk h1
  | share d d' via shp =>
      have hu : cap.loc ∉ via.loc :: s.sharedCells := h.unshared
      refine ⟨?_, h.at_, h.live, h.gen, fun h1 => hu (List.mem_cons_of_mem _ h1)⟩
      rcases mem_upd h.held with ⟨rfl, h1⟩ | ⟨-, h1⟩
      · rcases mem_given.mp h1 with rfl | h1
        · exact absurd List.mem_cons_self hu
        · exact h1
      · exact h1
  | endCtx d shp => exact ⟨mine hk h.held, h.at_, h.live, h.gen, h.unshared⟩
  | switchDomain d dom shp => exact ⟨mine hk h.held, h.at_, h.live, h.gen, h.unshared⟩
  | preempt d d' shp =>
      refine ⟨?_, h.at_, h.live, h.gen, fun h1 => h.unshared (List.mem_append_right _ h1)⟩
      have h1 : cap ∈ upd (upd s.held d _) d' [] c := h.held
      rw [upd_off _ _ (Ne.symm hk.2), upd_off _ _ (Ne.symm hk.1)] at h1
      exact h1
  | crash => exact hk.elim
  | crashWarm => exact hk.elim
  | restore snap => exact hk.elim
  | resetDev d => exact hk.elim
  | _ => exact ⟨h.held, h.at_, h.live, h.gen, h.unshared⟩

/-- Every cell has words, and cells not freed do not overlap. -/
def Spread (s : State) : Prop :=
  (∀ b cell, s.cells b = some cell → 0 < cell.size) ∧
  ∀ b b' cell cell', s.cells b = some cell → s.cells b' = some cell' → b ≠ b' → cell.state ≠ .freed →
    cell'.state ≠ .freed → b + cell.size ≤ b' ∨ b' + cell'.size ≤ b

/-- The word `a` lies in the cell of the handle. -/
def Word (cap : Cap) (cell : Cell) (a : Loc) : Prop := cap.loc ≤ a ∧ a < cap.loc + cell.size

/-- A step of somebody else than `c`: of another context, or a queued device write leaving its queue. -/
def Others (c : Ctx) : Step → Prop
  | .drainDev _ | .drainDevTo .. => True
  | .resetDev _ => False
  | r => r.ctx ≠ c

/-- No step of somebody else touches a cell a context is alone with. -/
theorem Alone.untouched {out : Ctx → Bool} {s : State} {c : Ctx} {cap : Cap} {cell : Cell} (h : Alone s c cap cell)
    (hh : Holders out s) (hs : Spread s) (hc : out c = false) {r : Step} (hm : memorySafeAt s r) (ho : Others c r)
    {a : Loc} (ha : Word cap cell a) : Goal.Step.touchesAt s r a = false := by
  -- a cell that is not freed and holds the word is this one
  have cov : ∀ {via : Cap}, via.loc ≠ cap.loc → (∀ x, s.cells via.loc = some x → x.state ≠ .freed) →
      (match s.cells via.loc with
        | some x => decide (via.loc ≤ a ∧ a < via.loc + x.size)
        | none => false) = false := by
    intro via hne hl
    cases hx : s.cells via.loc with
    | none => rfl
    | some x =>
        refine decide_eq_false fun h1 => ?_
        have h2 := hs.2 via.loc cap.loc x cell hx h.at_ hne (hl x hx) (by rw [h.live]; exact fun h => by cases h)
        rcases h2 with h2 | h2
        · exact Nat.not_lt_of_le ha.1 (Nat.lt_of_lt_of_le h1.2 h2)
        · exact Nat.not_lt_of_le h1.1 (Nat.lt_of_lt_of_le ha.2 h2)
  have use : ∀ {d : Ctx} {via : Cap}, d ≠ c → Usable s d via → via.loc ≠ cap.loc ∧
      ∀ x, s.cells via.loc = some x → x.state ≠ .freed := fun hd hu => ⟨h.other hd hu, fun x hx => by
    obtain ⟨-, y, h1, h2, -⟩ := hu
    rw [hx] at h1; cases h1
    rw [h2]; exact fun h => by cases h⟩
  have whole : ∀ {d : Ctx} {via : Cap}, d ≠ c → Usable s d via → (match s.cells via.loc with
      | some x => decide (via.loc ≤ a ∧ a < via.loc + x.size)
      | none => false) = false := fun hd hu => cov (use hd hu).1 (use hd hu).2
  have given : ∀ {via : Cap}, Reclaims s via → (match s.cells via.loc with
      | some x => decide (via.loc ≤ a ∧ a < via.loc + x.size)
      | none => false) = false := fun h1 => cov (h.reclaimed h1) fun x hx => by
    obtain ⟨-, -, y, h2, h3, -⟩ := h1
    rw [hx] at h2; cases h2
    rw [h3]; exact fun h => by cases h
  have word : ∀ {d : Ctx} {via : Cap} {x : Cell} {l : Loc}, d ≠ c → Usable s d via → s.cells via.loc = some x →
      via.loc ≤ l → l < via.loc + x.size → (l == a) = false := by
    intro d via x l hd hu hx h1 h2
    refine beq_eq_false_iff_ne.mpr fun h3 => ?_
    have h4 := whole hd hu
    rw [hx] at h4
    exact absurd ⟨h3 ▸ h1, h3 ▸ h2⟩ (of_decide_eq_false h4)
  have base : ∀ {d : Ctx} {via : Cap}, d ≠ c → Usable s d via → (via.loc == a) = false := by
    intro d via hd hu
    obtain ⟨x, hx, -⟩ := hu.2
    exact word hd hu hx (Nat.le_refl _) (Nat.lt_add_of_pos_right (hs.1 _ _ hx))
  have new : ∀ {b size : Nat}, (∀ b' x, s.cells b' = some x → x.state ≠ .freed → b' + x.size ≤ b ∨ b + size ≤ b') →
      decide (b ≤ a ∧ a < b + size) = false := by
    intro b size h1
    refine decide_eq_false fun h2 => ?_
    have h3 := h1 cap.loc cell h.at_ (by rw [h.live]; exact fun h => by cases h)
    rcases h3 with h3 | h3
    · exact Nat.not_lt_of_le h2.1 (Nat.lt_of_lt_of_le ha.2 h3)
    · exact Nat.not_lt_of_le ha.1 (Nat.lt_of_lt_of_le h2.2 h3)
  have post : ∀ {p}, p ∈ s.devPending → p.1 ≠ c := fun hp h1 => by
    have h2 := hh.posters _ hp
    rw [h1, hc] at h2; cases h2
  cases r with
  | alloc d base size label kind purpose dur layout exec shp => exact new hm.1
  | allocFresh d base size label kind purpose dur layout exec shp content => exact new hm.1
  | free d via dur shp =>
      rcases hm with h1 | h1
      · exact whole ho h1.1
      · exact given h1
  | erase d via =>
      rcases hm.1 with h1 | h1
      · exact whole ho h1
      · exact given h1
  | persist d via => exact whole ho hm
  | quarantine d via shp => exact whole ho hm
  | revoke d via shp => exact whole ho hm
  | protect d via shp => exact whole ho hm
  | grant d d' via x shp => exact whole ho hm
  | share d d' via shp => exact whole ho hm
  | access d via ev auth dur =>
      obtain ⟨h1, -, x, h2, h3, h4, -⟩ := hm
      exact word ho h1 h2 h3 h4
  | devWrite d via ev =>
      obtain ⟨-, h1, -, x, h2, h3, h4, -⟩ := hm
      exact word ho h1 h2 h3 h4
  | drainDevTo d via ev v =>
      obtain ⟨h0, -, h1, -, x, h2, h3, h4, -⟩ := hm
      exact word (post h0) h1 h2 h3 h4
  | drainDev l =>
      obtain ⟨d, via, ev, h0, h5, h1, -, x, h2, h3, h4, -⟩ := hm
      rw [← h5]
      exact word (post (List.mem_of_find?_eq_some h0)) h1 h2 h3 h4
  | crypto d key nonce purpose auth dur =>
      refine Bool.or_eq_false_iff.mpr ⟨whole ho hm.1, ?_⟩
      cases nonce with
      | none => rfl
      | some n =>
          obtain ⟨ncap, h1, h2⟩ := hm.2 n rfl
          rw [← h2]
          exact beq_eq_false_iff_ne.mpr fun h3 => beq_eq_false_iff_ne.mp (base ho h1) (Option.some.inj h3)
  | wrap d key dest =>
      obtain ⟨h1, x, h2, -, h3, -, dcap, h4, h5, -⟩ := hm
      refine Bool.or_eq_false_iff.mpr ⟨whole ho h1, ?_⟩
      rw [← h5]; exact base ho h4
  | ctEq d x y dur told => exact Bool.or_eq_false_iff.mpr ⟨base ho hm.1, base ho hm.2.1⟩
  | resetDev d => exact ho.elim
  | undRead l => exact hm.elim
  | undWrite l v => exact hm.elim
  | _ => rfl

/-- Every word a hidden step touches lies in a cell its context holds and never passed on. -/
theorem hidden_own {s : State} (hs : Spread s) {r : Option Step} (hh : Hides r) (hv : visibleTo s r = false)
    (hr : ∀ c via, r = some (.erase c via) → s.revoked.contains (via.loc, via.gen) = false)
    (hm : ∀ x, r = some x → memorySafeAt s x) {a : Loc} (ha : Goal.Step.touchesAt s (stepOf r) a = true) :
    ∃ cap cell, Own s (stepOf r).ctx cap cell ∧ Word cap cell a := by
  have own : ∀ {d : Ctx} {via : Cap}, Usable s d via → s.sharedCells.contains via.loc = false →
      ∃ x, Own s d via x := fun hu h1 => by
    obtain ⟨h2, x, h3, h4, h5⟩ := hu
    refine ⟨x, h2, h3, h4, h5, fun h6 => ?_⟩
    rw [List.contains_iff_mem.mpr h6] at h1; cases h1
  have cov : ∀ {d : Ctx} {via : Cap}, Usable s d via → s.sharedCells.contains via.loc = false →
      (match s.cells via.loc with
        | some x => decide (via.loc ≤ a ∧ a < via.loc + x.size)
        | none => false) = true → ∃ cap cell, Own s d cap cell ∧ Word cap cell a := fun hu h1 h2 => by
    obtain ⟨x, h3⟩ := own hu h1
    rw [h3.at_] at h2
    have h4 := decide_eq_true_iff.mp h2
    exact ⟨_, x, h3, h4⟩
  have base : ∀ {d : Ctx} {via : Cap}, Usable s d via → s.sharedCells.contains via.loc = false → via.loc = a →
      ∃ cap cell, Own s d cap cell ∧ Word cap cell a := fun hu h1 h2 => by
    obtain ⟨x, h3⟩ := own hu h1
    exact ⟨_, x, h3, Nat.le_of_eq h2, by rw [← h2]; exact Nat.lt_add_of_pos_right (hs.1 _ _ h3.at_)⟩
  cases r with
  | none => cases ha
  | some r =>
      have hm := hm r rfl
      cases r with
      | access d via ev auth dur =>
          obtain ⟨h1, -, x, h2, h3, h4, -⟩ := hm
          obtain ⟨y, h5⟩ := own h1 (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp hv).1).2
          have h6 : ev.loc = a := beq_iff_eq.mp ha
          have h7 := h5.at_
          rw [h2] at h7; cases h7
          exact ⟨via, x, h5, h6 ▸ h3, h6 ▸ h4⟩
      | erase d via =>
          refine cov (hm.1.resolve_right fun h3 => ?_) hv ha
          exact Bool.false_ne_true ((hr d via rfl).symm.trans (List.contains_iff_mem.mpr h3.2.1))
      | wrap d key dest =>
          obtain ⟨h1, x, h2, -, h3, -, dcap, h4, h5, -⟩ := hm
          obtain ⟨h6, h7⟩ := Bool.or_eq_false_iff.mp hv
          rcases Bool.or_eq_true_iff.mp ha with h8 | h8
          · exact cov h1 h6 h8
          · exact base h4 (by rw [h5]; exact h7) (h5.trans (beq_iff_eq.mp h8))
      | ctEq d x y dur told =>
          obtain ⟨h6, h7⟩ := Bool.or_eq_false_iff.mp hv
          rcases Bool.or_eq_true_iff.mp ha with h8 | h8
          · exact base hm.1 h6 (beq_iff_eq.mp h8)
          · exact base hm.2.1 h7 (beq_iff_eq.mp h8)
      | crypto d key nonce purpose auth dur =>
          obtain ⟨h6, h7⟩ := Bool.or_eq_false_iff.mp hv
          rcases Bool.or_eq_true_iff.mp ha with h8 | h8
          · exact cov hm.1 h6 h8
          · obtain ⟨n, h9, h10⟩ : ∃ n, nonce = some n ∧ n = a := ⟨a, beq_iff_eq.mp h8, rfl⟩
            subst h9
            obtain ⟨ncap, h1, h2⟩ := hm.2 n rfl
            exact base h1 (by rw [h2]; exact h7) (h2.trans h10)
      | clause d b => cases ha
      | _ => exact hh.elim

end Gabbro.Core.Ref
