module

public import Core.Lang.M0a.Proofs.A.Mild
public import Core.Trusted.Proofs.Ref.Given

/-
  The life of a cell in a run of the stage: it begins with an allocation, stays as it is, and ends with a free of the
  program or a crash; and an outside party holds a handle only of a cell whose allocation comes before its steps.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

section step

variable {outside : Ctx → Bool} {cs qs : List Nat} {s : State} {r : Step} {b : Loc} {x : Ref.Cell}

/-- A cell stays or gives way to one of a later generation, and who made a generation does not change. -/
theorem Mild.keeps (hm : Mild outside cs qs s r) (hx : s.cells b = some x) : ∃ y, (r.apply s).cells b = some y ∧
    x.gen ≤ y.gen ∧ ∀ g ≤ x.gen, (r.apply s).creator b g = s.creator b g := by
  cases r with
  | alloc c a n lb kd pu k ly ex sh =>
    by_cases hb : b = a
    · subst hb
      refine ⟨_, if_pos rfl, ?_, fun g hg => if_neg fun h => ?_⟩
      · show x.gen ≤ (s.cells b).elim 0 fun cell => cell.gen + 1
        rw [hx]
        exact Nat.le_succ _
      · rw [hx] at h
        exact absurd (Nat.lt_of_le_of_lt hg (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) h.2.symm)) (Nat.lt_irrefl _)
    · exact ⟨x, (if_neg hb).trans hx, Nat.le_refl _, fun g _ => if_neg fun h => hb h.1⟩
  | free c via k sh =>
    by_cases hb : b = via.loc
    · subst hb
      exact ⟨{ x with state := .freed }, (if_pos rfl).trans (by rw [hx]; rfl), Nat.le_refl _, fun _ _ => rfl⟩
    · exact ⟨x, (if_neg hb).trans hx, Nat.le_refl _, fun _ _ => rfl⟩
  | crash => exact ⟨{ x with state := .freed }, by show (s.cells b).map _ = _; rw [hx]; rfl, Nat.le_refl _,
      fun _ _ => rfl⟩
  | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch |
      flushDev | writeBack | spec | noise | clockJump |
  grant | share
    | access => exact ⟨x, hx, Nat.le_refl _, fun _ _ => rfl⟩
  | _ => exact hm.elim

/-- A live cell stays, or a crash or a free of the program ends it. -/
theorem Mild.next (hm : Mild outside cs qs s r) (hx : s.cells b = some x) (hl : x.state = .live) :
    (r.apply s).cells b = some x ∨ r = .crash ∨
      ∃ c via k sh, r = .free c via k sh ∧ via.loc = b ∧ s.creator b x.gen = c ∧ outside c = false := by
  cases r with
  | alloc c a n lb kd pu k ly ex sh =>
    by_cases hb : b = a
    · have := hm.2.1 x (hb ▸ hx)
      rw [hl] at this
      cases this
    · exact .inl ((if_neg hb).trans hx)
  | free c via k sh =>
    by_cases hb : b = via.loc
    · subst hb
      obtain ⟨h4, ⟨_, y, h1, _, h2⟩, _, h3, _⟩ := hm
      rw [hx] at h1
      cases h1
      exact .inr (.inr ⟨c, via, k, sh, rfl, rfl, h2 ▸ h3, h4⟩)
    · exact .inl ((if_neg hb).trans hx)
  | crash => exact .inr (.inl rfl)
  | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch |
      flushDev | writeBack | spec | noise | clockJump |
  grant | share
    | access => exact .inl hx
  | _ => exact hm.elim

/-- A live cell was there, or the step allocates it. -/
theorem Mild.born (hm : Mild outside cs qs s r) (hx : (r.apply s).cells b = some x) (hl : x.state = .live) :
    s.cells b = some x ∨
      r.allocExtent = some (b, x.size) ∧ x.gen = (s.cells b).elim 0 (fun cell => cell.gen + 1) := by
  cases r with
  | alloc c a n lb kd pu k ly ex sh =>
    by_cases hb : b = a
    · subst hb
      cases (if_pos rfl).symm.trans hx
      exact .inr ⟨rfl, rfl⟩
    · exact .inl ((if_neg hb).symm.trans hx)
  | free c via k sh =>
    by_cases hb : b = via.loc
    · subst hb
      obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp ((if_pos rfl).symm.trans hx)
      cases hl
    · exact .inl ((if_neg hb).symm.trans hx)
  | crash =>
    obtain ⟨y, _, rfl⟩ := Option.map_eq_some_iff.mp hx
    cases hl
  | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch |
      flushDev | writeBack | spec | noise | clockJump |
  grant | share
    | access => exact .inl hx
  | _ => exact hm.elim

/-- An allocation meets no word of a live cell. -/
theorem Mild.clash (hm : Mild outside cs qs s r) (hx : s.cells b = some x) (hl : x.state = .live) {a n l : Nat}
    (hr : r.allocExtent = some (a, n)) (h1 : b ≤ l ∧ l < b + x.size) (h2 : a ≤ l ∧ l < a + n) : False := by
  cases r with
  | alloc =>
    cases hr
    rcases hm.1 b x hx (by rw [hl]; exact nofun) with h | h
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1.2 (Nat.le_trans h h2.1))
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h2.2 (Nat.le_trans h h1.1))
  | allocFresh => exact hm.elim
  | _ => cases hr

/-- A handle a context holds after a step it held before, or it allocated the cell, or an outside party passed it on. -/
theorem Mild.held (hm : Mild outside cs qs s r) {d : Ctx} {cap : Cap} (h : cap ∈ (r.apply s).held d) :
    cap ∈ s.held d ∨
      (r.ctx = d ∧ r.ofHw = false ∧ ∃ n, r.allocExtent = some (cap.loc, n) ∧
        ∃ x, (r.apply s).cells cap.loc = some x ∧ x.size = n ∧ x.gen = cap.gen) ∨
      (cap ∈ s.held r.ctx ∧ outside r.ctx = true ∧ (r.apply s).cells = s.cells ∧ r.ofHw = false ∧
        ((∃ a sh, r = .grant r.ctx d cap a sh) ∨ ∃ sh, r = .share r.ctx d cap sh)) := by
  have passed : ∀ {c d' e : Ctx} {cap' : Cap}, cap ∈ upd s.held d' (s.given c d' cap') e → cap ∈ s.held e ∨
    (e = d' ∧ cap = cap') := by
    intro c d' e cap' h
    rw [upd] at h
    split at h
    · rename_i he
      rw [State.given] at h
      split at h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr ⟨he, h⟩
        · exact .inl (he ▸ h)
      · rcases List.mem_append.mp h with h | h
        · exact .inl (he ▸ h)
        · exact .inr ⟨he, List.mem_singleton.mp h⟩
    · exact .inl h
  cases r with
  | alloc c a n lb kd pu k ly ex sh =>
    replace h : cap ∈ upd s.held c _ d := h
    rw [upd] at h
    split at h
    · rename_i hd
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.inl ⟨hd.symm, rfl, n, rfl, _, if_pos rfl, rfl, rfl⟩)
      · exact .inl (hd ▸ h)
    · exact .inl h
  | free c via k sh =>
    replace h : cap ∈ upd s.held c _ d := h
    rw [upd] at h
    split at h
    · rename_i hd
      exact .inl (hd ▸ (List.mem_filter.mp h).1)
    · exact .inl h
  | endCtx c sh =>
    replace h : cap ∈ upd s.held c [] d := h
    rw [upd] at h
    split at h
    · cases h
    · exact .inl h
  | crash => cases h
  | grant c d' cap' a sh =>
    replace h : cap ∈ upd (upd s.held c ((s.held c).filter fun x => decide (x ≠ cap'))) d' (s.given c d' cap') d := h
    have h' : cap ∈ upd s.held d' (s.given c d' cap') d := by
      rw [upd] at h ⊢
      split
      · rename_i hd
        rw [if_pos hd] at h
        exact h
      · rename_i hd
        rw [if_neg hd, upd] at h
        split at h
        · rename_i hd'
          exact hd' ▸ (List.mem_filter.mp h).1
        · exact h
    rcases passed h' with h | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inr (.inr ⟨hm.2.1.1, hm.1, rfl, rfl, .inl ⟨a, sh, rfl⟩⟩)
  | share c d' cap' sh =>
    rcases passed h with h | ⟨rfl, rfl⟩
    · exact .inl h
    · exact .inr (.inr ⟨hm.2.1.1, hm.1, rfl, rfl, .inr ⟨sh, rfl⟩⟩)
  | spawn | spawnFail | join | mark | require | send | ask | clause | recv | allocFail | tick | touch | flushDev |
      writeBack | spec | noise | clockJump
    | access => exact .inl h
  | _ => exact hm.elim

end step

section run

variable {outside : Ctx → Bool} {cs qs : List Nat} {init : State} {run : Run} {b : Loc} {x : Ref.Cell} {i n : Nat}

theorem after_stay (h : run[n]? = none) : init.after (run.take (n + 1)) = init.after (run.take n) := by
  rw [List.take_succ, h]
  exact congrArg _ (List.append_nil _)

theorem Mildly.lasts (h : Mildly outside cs qs init run) (hx : (init.after (run.take i)).cells b = some x)
    (hin : i ≤ n) :
    ∃ y, (init.after (run.take n)).cells b = some y ∧ x.gen ≤ y.gen ∧
      ∀ g ≤ x.gen, (init.after (run.take n)).creator b g = (init.after (run.take i)).creator b g := by
  induction hin with
  | refl => exact ⟨x, hx, Nat.le_refl _, fun _ _ => rfl⟩
  | @step n _ ih =>
    obtain ⟨y, h1, h2, h3⟩ := ih
    cases hr : run[n]? with
    | none => rw [Nat.succ_eq_add_one, after_stay hr]; exact ⟨y, h1, h2, h3⟩
    | some r =>
      rw [Nat.succ_eq_add_one, ← after_take_succ hr]
      obtain ⟨z, h4, h5, h6⟩ := (h.steps n r hr).keeps h1
      exact ⟨z, h4, Nat.le_trans h2 h5, fun g hg => (h6 g (Nat.le_trans hg h2)).trans (h3 g hg)⟩

theorem Mildly.until (h : Mildly outside cs qs init run) (hx : (init.after (run.take i)).cells b = some x)
    (hl : x.state = .live) (hin : i ≤ n) : (∀ m, i ≤ m → m ≤ n → (init.after (run.take m)).cells b = some x) ∨
      ∃ f, i ≤ f ∧ f < n ∧ (∀ m, i ≤ m → m ≤ f → (init.after (run.take m)).cells b = some x) ∧
        (run[f]? = some .crash ∨ ∃ c via k sh, run[f]? = some (.free c via k sh) ∧ via.loc = b ∧
          (init.after (run.take i)).creator b x.gen = c ∧ outside c = false) := by
  induction hin with
  | refl => exact .inl fun m h1 h2 => by rw [Nat.le_antisymm h2 h1]; exact hx
  | @step n hn ih =>
    rcases ih with ih | ⟨f, h1, h2, h3⟩
    · have hn' := ih n hn (Nat.le_refl n)
      have more : (init.after (run.take (n + 1))).cells b = some x →
          ∀ m, i ≤ m → m ≤ n + 1 → (init.after (run.take m)).cells b = some x := fun he m h1 h2 => by
        rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
        · exact ih m h1 (Nat.le_of_lt_succ h2)
        · exact he
      cases hr : run[n]? with
      | none => exact .inl (more (by rw [after_stay hr]; exact hn'))
      | some r =>
        rcases (h.steps n r hr).next hn' hl with h1 | rfl | ⟨c, via, k, sh, rfl, h1, h2, h4⟩
        · exact .inl (more (by rw [← after_take_succ hr]; exact h1))
        · exact .inr ⟨n, hn, Nat.lt_succ_self n, ih, .inl hr⟩
        · obtain ⟨_, _, _, h3⟩ := h.lasts hx hn
          exact .inr ⟨n, hn, Nat.lt_succ_self n, ih,
            .inr ⟨c, via, k, sh, hr, h1, (h3 _ (Nat.le_refl _)).symm.trans h2, h4⟩⟩
    · exact .inr ⟨f, h1, Nat.lt_succ_of_lt h2, h3⟩

theorem Mildly.birth (h : Mildly outside cs qs init run) (h0 : ∀ b, init.cells b = none) : ∀ {n b x},
    (init.after (run.take n)).cells b = some x → x.state = .live → ∃ g r, g < n ∧ run[g]? = some r ∧
      r.allocExtent = some (b, x.size) ∧ ∀ m, g < m → m ≤ n → (init.after (run.take m)).cells b = some x := by
  intro n
  induction n with
  | zero =>
    intro b x hx _
    replace hx : init.cells b = some x := hx
    rw [h0] at hx
    cases hx
  | succ n ih =>
    intro b x hx hl
    have old : (init.after (run.take n)).cells b = some x → ∃ g r, g < n + 1 ∧ run[g]? = some r ∧
        r.allocExtent = some (b, x.size) ∧ ∀ m, g < m → m ≤ n + 1 → (init.after (run.take m)).cells b = some x :=
          fun h1 => by
      obtain ⟨g, r, h2, h3, h4, h5⟩ := ih h1 hl
      refine ⟨g, r, Nat.lt_succ_of_lt h2, h3, h4, fun m h6 h7 => ?_⟩
      rcases Nat.lt_or_eq_of_le h7 with h7 | rfl
      · exact h5 m h6 (Nat.le_of_lt_succ h7)
      · exact hx
    cases hr : run[n]? with
    | none => exact old (by rw [← after_stay hr]; exact hx)
    | some r =>
      have hx' := hx
      rw [← after_take_succ hr] at hx
      rcases (h.steps n r hr).born hx hl with h1 | ⟨h1, _⟩
      · exact old h1
      · exact ⟨n, r, Nat.lt_succ_self n, hr, h1, fun m h2 h3 => by rw [Nat.le_antisymm h3 h2]; exact hx'⟩

/-- The allocation of a live cell a context holds a handle of happens before everything the context does from there. -/
theorem Mildly.known (h : Mildly outside cs qs init run) (h0 : ∀ c, init.held c = []) :
    ∀ n d cap, cap ∈ (init.after (run.take n)).held d →
      ∃ y, (init.after (run.take n)).cells cap.loc = some y ∧ cap.gen ≤ y.gen ∧ (cap.gen = y.gen → y.state = .live →
        ∃ g r, g < n ∧ run[g]? = some r ∧ r.allocExtent = some (cap.loc, y.size) ∧
          (∀ m, g < m → m ≤ n → (init.after (run.take m)).cells cap.loc = some y) ∧
            ∀ j s, n ≤ j → run[j]? = some s → s.ctx = d → s.ofHw = false → StepHb run g j) := by
  intro n
  induction n with
  | zero =>
    intro d cap hc
    replace hc : cap ∈ init.held d := hc
    rw [h0] at hc
    cases hc
  | succ n ih =>
    intro d cap hc
    cases hr : run[n]? with
    | none =>
      rw [after_stay hr] at hc ⊢
      obtain ⟨y, h1, h2, h3⟩ := ih d cap hc
      refine ⟨y, h1, h2, fun h4 h5 => ?_⟩
      obtain ⟨g, r, h6, h7, h8, h9, h10⟩ := h3 h4 h5
      refine ⟨g, r, Nat.lt_succ_of_lt h6, h7, h8, fun m h11 h12 => ?_, fun j s h11 => h10 j s (Nat.le_of_succ_le h11)⟩
      rcases Nat.lt_or_eq_of_le h12 with h12 | rfl
      · exact h9 m h11 (Nat.le_of_lt_succ h12)
      · rw [after_stay hr]
        exact h1
    | some r =>
      have hm := h.steps n r hr
      have hs := after_take_succ (init := init) hr
      rw [← hs] at hc
      rcases hm.held hc with hc | ⟨h1, h2, k, h3, x, h4, h5, h6⟩ | ⟨hc, _, hcells, hw, hg⟩
      · obtain ⟨y, h1, h2, h3⟩ := ih d cap hc
        obtain ⟨z, h4, h5, _⟩ := hm.keeps h1
        rw [hs] at h4
        refine ⟨z, h4, Nat.le_trans h2 h5, fun h6 h7 => ?_⟩
        have h8 : y = z := by
          rw [← hs] at h4
          rcases hm.born h4 h7 with h8 | ⟨_, h8⟩
          · rw [h1] at h8
            exact Option.some.inj h8
          · rw [h1] at h8
            exact absurd (Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le h2) (h8.symm.trans h6.symm)) (Nat.lt_irrefl _)
        subst h8
        obtain ⟨g, r', h9, h10, h11, h12, h13⟩ := h3 h6 h7
        refine ⟨g, r', Nat.lt_succ_of_lt h9, h10, h11, fun m h14 h15 => ?_,
          fun j s h14 => h13 j s (Nat.le_of_succ_le h14)⟩
        rcases Nat.lt_or_eq_of_le h15 with h15 | rfl
        · exact h12 m h14 (Nat.le_of_lt_succ h15)
        · exact h4
      · rw [hs] at h4
        refine ⟨x, h4, Nat.le_of_eq h6.symm, fun _ _ => ⟨n, r, Nat.lt_succ_self n, hr, h5 ▸ h3, fun m h7 h8 => ?_,
          fun j s h7 h8 h9 h10 => .po h7 hr h8 (h1.trans h9.symm) h2 h10⟩⟩
        rw [Nat.le_antisymm h8 h7]
        exact h4
      · obtain ⟨y, h1, h2, h3⟩ := ih r.ctx cap hc
        have h4 : (init.after (run.take (n + 1))).cells cap.loc = some y := by rw [← hs, hcells]; exact h1
        refine ⟨y, h4, h2, fun h5 h6 => ?_⟩
        obtain ⟨g, r', h9, h10, h11, h12, h13⟩ := h3 h5 h6
        refine ⟨g, r', Nat.lt_succ_of_lt h9, h10, h11, fun m h14 h15 => ?_, fun j s h14 h15 h16 h17 =>
          (h13 n r (Nat.le_refl n) hr rfl hw).trans ?_⟩
        · rcases Nat.lt_or_eq_of_le h15 with h15 | rfl
          · exact h12 m h14 (Nat.le_of_lt_succ h15)
          · exact h4
        · rcases hg with ⟨a, sh, hg⟩ | ⟨sh, hg⟩
          · exact stepHb_of_grant (hr.trans (congrArg some hg)) h15 h16 h17 h14
          · exact stepHb_of_share (hr.trans (congrArg some hg)) h15 h16 h17 h14

/-- What a context of the program owes is a cell it made itself. -/
theorem Mildly.owed (h : Mildly outside cs qs init run) (h0 : ∀ c, init.held c = []) {n : Nat} {c : Ctx} {cap : Cap}
    (ho : Owes init run n c cap) : ∃ x, (init.after (run.take n)).cells cap.loc = some x ∧ cap.gen ≤ x.gen ∧
      (outside c = false → (init.after (run.take n)).creator cap.loc cap.gen = c) := by
  have on : ∀ {c : Ctx} {cap : Cap} {n x r}, run[n]? = some r → (init.after (run.take n)).cells cap.loc = some x →
      cap.gen ≤ x.gen →
      ((init.after (run.take n)).creator cap.loc cap.gen = c ∨ outside c = true) →
      ∃ x, (init.after (run.take (n + 1))).cells cap.loc = some x ∧ cap.gen ≤ x.gen ∧
        (outside c = false → (init.after (run.take (n + 1))).creator cap.loc cap.gen = c) :=
    fun hr h1 h2 h3 => by
      rw [← after_take_succ hr]
      obtain ⟨y, h4, h5, h6⟩ := (h.steps _ _ hr).keeps h1
      refine ⟨y, h4, Nat.le_trans h2 h5, fun hc => (h6 _ h2).trans (h3.resolve_right fun h => ?_)⟩
      rw [hc] at h
      cases h
  induction ho with
  | start h1 => rw [h0] at h1; cases h1
  | @keep n c _ _ _ ih =>
    obtain ⟨x, h2, h3, h4⟩ := ih
    cases hr : run[n]? with
    | none => rw [after_stay hr]; exact ⟨x, h2, h3, h4⟩
    | some r =>
      refine on hr h2 h3 ?_
      cases hc : outside c with
      | true => exact .inr rfl
      | false => exact .inl (h4 hc)
  | @made n r _ size h1 h2 _ h3 =>
    have hm := h.steps n r h1
    rw [← after_take_succ h1]
    cases r with
    | alloc a b =>
      cases h2
      exact ⟨_, if_pos rfl, Nat.le_of_eq h3, fun _ => if_pos ⟨rfl, h3⟩⟩
    | allocFresh => exact hm.elim
    | _ => cases h2
  | @give n _ d _ h1 h2 =>
    have h3 := (h.at_ n).hired d h2
    rcases h1 with ⟨a, sh, h1⟩ | ⟨sh, h1⟩ <;>
    · have h4 := (h.steps n _ h1).1
      rw [h3] at h4
      cases h4
  | protect h1 _ _ _ _ => exact (h.steps _ _ h1).elim
  | force h1 _ _ _ => exact (h.steps _ _ h1).elim
  | @used n r cap x h1 h2 h3 h4 =>
    have hm := h.steps n r h1
    refine on h1 h3 (Nat.le_of_eq h4) ?_
    have use : ∀ {c via}, Usable (init.after (run.take n)) c via → via.loc = cap.loc → via.gen = cap.gen :=
      fun ⟨_, y, h5, _, h6⟩ h7 => by
        rw [h7, h3] at h5
        cases h5
        exact h6.trans h4.symm
    cases r with
    | access c via ev a d =>
      obtain ⟨via', h5, h6⟩ := h2.resolve_right fun h => h.elim id id
      cases h5
      rcases hm.2.2.2.2.2.2.2.2.2 with h7 | h7
      · exact .inl (h6 ▸ use hm.1 h6 ▸ h7.2)
      · exact .inr h7.1
    | free c via k sh =>
      obtain ⟨via', h5, h6⟩ := h2.resolve_right fun h => h.elim id id
      cases h5
      exact .inl (h6 ▸ use hm.2.1 h6 ▸ hm.2.2.2.1)
    | grant | share => exact .inr hm.1
    | alloc | spawn | spawnFail | join | mark | require | send | ask | endCtx | clause | recv | allocFail | tick | touch
      | flushDev | writeBack | spec | noise | clockJump | crash =>
      obtain ⟨_, h5, _⟩ := h2.resolve_right fun h => h.elim id id
      cases h5
    | _ => exact hm.elim

end run

end Gabbro.Core.Lang.M0a
