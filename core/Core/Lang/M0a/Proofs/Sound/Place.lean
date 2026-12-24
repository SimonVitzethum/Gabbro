module

public import Core.Lang.M0a.Proofs.Decls.Pages
public import Core.Lang.M0a.CheckBody
public import Core.Lang.M0a.Proofs.Flow.Body
public import Core.Lang.M0a.Proofs.Sound.Num

/-
  A place of the checker describes the values of a run there; and so do the places the checker makes of it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The place describes the values `s`, with the marks standing for `ms`, and its arrays fit into `M` words. -/
structure Place.At (M : Nat) (num : Numbers) (p : Place) (s : Vals) (ms : List Int) (σ : Nat → Int) : Prop where
  sat : p.facts.Sat σ
  base : 0 < p.facts.tab.size
  vars : Vars num p.facts σ p.vars s
  names : (p.vars.map Slot.name).Nodup
  marksIn : ∀ m ∈ p.marks, m.v < p.facts.tab.size ∧ 0 ≤ m.den σ ∧ m.den σ ≤ maxWord
  marks : p.marks.map (Term.den σ) = ms
  room : held p.vars ≤ M

/-- The place describes the values for some values of its facts. -/
def Place.Of (M : Nat) (num : Numbers) (p : Place) (s : Vals) (ms : List Int) : Prop := ∃ σ, p.At M num s ms σ

variable {M : Nat} {num : Numbers} {f g : Facts} {σ τ : Nat → Int} {vars : List Slot} {s : Vals} {ms : List Int} {p q :
    Place}

theorem Vars.sameSize (h : Vars num f σ vars s) (hg : g.tab.size = f.tab.size) : Vars num g σ vars s := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.name, by rw [hg]; exact h.known, h.word, h.fits⟩ ih

theorem start_of : Place.start.Of M num [] [] :=
  ⟨_, sat_start, by rw [Place.start, Facts.start, size_table]; exact Nat.one_pos, .nil, .nil, fun _ h => (by cases h),
    rfl,
    Nat.zero_le _⟩

/-- More facts about more values. -/
theorem Place.At.grows (h : p.At M num s ms σ) (hg : Grows p.facts σ g τ) :
    ({ p with facts := g } : Place).At M num s ms τ where
  sat := hg.sat
  base := Nat.lt_of_lt_of_le h.base hg.size
  vars := h.vars.grows hg
  names := h.names
  marksIn m hm := by
    obtain ⟨h1, h2⟩ := h.marksIn m hm
    rw [hg.agree.den h1]
    exact ⟨Nat.lt_of_lt_of_le h1 hg.size, h2⟩
  marks := by
    rw [← h.marks]
    exact List.map_congr_left fun m hm => hg.agree.den (h.marksIn m hm).1
  room := h.room

/-- A copy of a term. -/
theorem copy_sound {t : Term} {w : Nat} (h : f.Sat σ) (h0 : 0 < f.tab.size) (ht : t.den σ = w) (hv : t.v < f.tab.size)
    (hw : w < wordBound) : ∃ τ, Grows f σ (f.copy t).2 τ ∧ (f.copy t).1.den τ = w ∧
      (f.copy t).1.v < (f.copy t).2.tab.size := by
  obtain ⟨τ, h1, h2, h3⟩ := sat_fresh h h0 (word_le hw)
  have h4 : t.den τ = w := (h1.agree.den hv).trans ht
  have h5 := sat_add (s := f.fresh.1) (t := t) (k := 0) h1.sat (by rw [h2, h4, Int.add_zero])
  have h6 := sat_add (s := t) (t := f.fresh.1) (k := 0) h5.sat (by rw [h2, h4, Int.add_zero])
  exact ⟨τ, (h1.trans h5).trans h6, h2, Nat.lt_of_lt_of_le h3 (Nat.le_trans h5.size h6.size)⟩

theorem findSlot_none {vars : List Slot} {x : Name} (h : (findSlot vars x).isSome = false) :
    x ∉ vars.map Slot.name := by
  intro hx
  obtain ⟨l, hl, hn⟩ := List.mem_map.mp hx
  cases hf : findSlot vars x with
  | some => rw [hf] at h; cases h
  | none => exact List.find?_eq_none.mp hf l hl (beq_iff_eq.mpr hn)

theorem newName_ok {d : Decls} {x : Name} {u : Unit} (h : newName d vars x = .ok u) : x ∉ vars.map Slot.name := by
  obtain ⟨_, _, h⟩ := bind_ok h
  have h := need_ok h
  rw [Bool.not_eq_true', Bool.or_eq_false_iff] at h
  exact findSlot_none h.2

/-- A new variable. -/
theorem Place.At.cons {l : Slot} {v : Val} (h : p.At M num s ms σ) (hl : l.Is num p.facts σ (l.name, v))
    (hn : l.name ∉ p.vars.map Slot.name) (hr : held (l :: p.vars) ≤ M) :
      ({ p with vars := l :: p.vars } : Place).At M num ((l.name, v) :: s) ms σ :=
  ⟨h.sat, h.base, .cons hl h.vars, List.nodup_cons.mpr ⟨hn, h.names⟩, h.marksIn, h.marks, hr⟩

theorem updateSlot_other {x : Name} {u : Slot → Slot} : ∀ {vars : List Slot}, x ∉ vars.map Slot.name →
    updateSlot vars x u = vars
  | [], _ => rfl
  | l :: vars, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    have := updateSlot_other (u := u) h.2
    rw [updateSlot] at this
    rw [updateSlot, List.map_cons, this, if_neg fun he => h.1 (beq_iff_eq.mp he).symm]

theorem updateSlot_names {x : Name} {u : Slot → Slot} (hu : ∀ l, (u l).name = l.name) : ∀ {vars : List Slot},
    (updateSlot vars x u).map Slot.name = vars.map Slot.name
  | [] => rfl
  | l :: vars => by
    have := updateSlot_names (x := x) hu (vars := vars)
    rw [updateSlot] at this
    rw [updateSlot, List.map_cons, List.map_cons, List.map_cons, this]
    split
    · rw [hu]
    · rfl

theorem Vars.update {x : Name} {u : Slot → Slot} {v : Val} (h : Vars num f σ vars s) : (vars.map Slot.name).Nodup →
    (∀ l, findSlot vars x = some l → (u l).Is num f σ (x, v)) → Vars num f σ (updateSlot vars x u) (s.put x v) := by
  induction h with
  | nil => exact fun _ _ => .nil
  | @cons a b vars s hab hr ih =>
    intro hn hu
    rw [List.map_cons, List.nodup_cons] at hn
    rw [findSlot, List.find?_cons] at hu
    rw [updateSlot, List.map_cons, Vals.put]
    cases hb : a.name == x with
    | true =>
      have hx := beq_iff_eq.mp hb
      rw [hb] at hu
      have h1 := updateSlot_other (u := u) (hx ▸ hn.1)
      rw [updateSlot] at h1
      have hb' : (b.1 == x) = true := hab.name ▸ hb
      rw [if_pos rfl, if_pos hb', h1, beq_iff_eq.mp hb']
      exact .cons (hu a rfl) hr
    | false =>
      rw [hb] at hu
      have hb' : (b.1 == x) = false := hab.name ▸ hb
      rw [if_neg Bool.false_ne_true, if_neg (by rw [hb']; exact Bool.false_ne_true)]
      exact .cons hab (ih hn.2 hu)

theorem held_cons (l : Slot) (vars : List Slot) : held (l :: vars) = held [l] + held vars := by
  rw [held, held, held, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
  rfl

theorem held_update {x : Name} {u : Slot → Slot} (hu : ∀ l, held [u l] ≤ held [l]) : ∀ vars : List Slot,
    held (updateSlot vars x u) ≤ held vars
  | [] => Nat.le_refl _
  | l :: vars => by
    have h := held_update (x := x) hu vars
    rw [updateSlot] at h
    rw [updateSlot, List.map_cons, held_cons, held_cons l]
    refine Nat.add_le_add ?_ h
    split
    · exact hu l
    · exact Nat.le_refl _

/-- A variable gets another value. -/
theorem Place.At.update {x : Name} {u : Slot → Slot} {v : Val} (h : p.At M num s ms σ) (hu : ∀ l, (u l).name = l.name)
    (hx : ∀ l, findSlot p.vars x = some l → (u l).Is num p.facts σ (x, v)) (hr : ∀ l, held [u l] ≤ held [l]) :
    ({ p with vars := updateSlot p.vars x u } : Place).At M num (s.put x v) ms σ :=
  ⟨h.sat, h.base, h.vars.update h.names hx, by rw [updateSlot_names hu]; exact h.names, h.marksIn, h.marks,
    Nat.le_trans (held_update hr _) h.room⟩

theorem zero_word (h : f.Sat σ) : (Term.const 0).den σ = 0 ∧ 0 ≤ (Term.const 0).den σ ∧
    (Term.const 0).den σ ≤ maxWord := by
  have h1 : (Term.const 0).den σ = 0 := by
    rw [Term.den, Term.const, h.zero]
    rfl
  rw [h1]
  exact ⟨rfl, Int.le_refl 0, maxWord_nonneg⟩

theorem findSlot_name {x : Name} {l : Slot} (h : findSlot vars x = some l) : l.name = x :=
  beq_iff_eq.mp (List.find?_some (p := fun s : Slot => s.name == x) h)

/-- A variable is used up. -/
theorem Place.At.gone {x : Name} (h : p.At M num s ms σ) :
    ({ p with vars := goneSlot p.vars x } : Place).At M num (s.put x .gone) ms σ :=
  h.update (fun _ => rfl) (fun l hl =>
    ⟨(findSlot_name (vars := p.vars) (l := l) hl : l.name = x), h.base, (zero_word h.sat).2, trivial⟩)
    fun _ => Nat.zero_le _

theorem held_drop : ∀ (n : Nat) (vars : List Slot), held (vars.drop n) ≤ held vars
  | 0, _ => Nat.le_refl _
  | _ + 1, [] => Nat.le_refl _
  | n + 1, l :: vars => by
    rw [held_cons, List.drop_succ_cons]
    exact Nat.le_trans (held_drop n vars) (Nat.le_add_left _ _)

theorem held_skeleton : ∀ {vars vars' : List Slot}, skeleton vars = skeleton vars' → held vars = held vars'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | l :: vars, l' :: vars', h => by
    rw [skeleton, skeleton, List.map_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have h1 : held [l] = held [l'] := by rw [held, held, List.map_singleton, List.map_singleton, h.1.2]
    rw [held_cons, held_cons l', h1, held_skeleton h.2]

/-- The last variables are left. -/
theorem drop_sound (h : p.Of M num s ms) (k : Nat) :
    ({ p with vars := p.vars.drop k } : Place).Of M num (s.drop k) ms := by
  obtain ⟨σ, h⟩ := h
  have hdrop : ∀ {vars : List Slot} {s : Vals}, Vars num p.facts σ vars s → ∀ k,
      Vars num p.facts σ (vars.drop k) (s.drop k) := fun h => by
    induction h with
    | nil => intro k; rw [List.drop_nil, List.drop_nil]; exact .nil
    | cons h1 h2 ih =>
      intro k
      cases k with
      | zero => exact .cons h1 h2
      | succ k => exact ih k
  refine ⟨σ, h.sat, h.base, hdrop h.vars k, ?_, h.marksIn, h.marks, Nat.le_trans (held_drop _ _) h.room⟩
  rw [List.map_drop]
  exact h.names.sublist (List.drop_sublist _ _)

/-- A block is left. -/
theorem leave_sound {n : Nat} (h : p.Of M num s ms) (hl : p.leave n = .ok q) : q.Of M num (s.leave n) ms := by
  obtain ⟨_, _, hl⟩ := bind_ok hl
  cases hl
  have hlen : ∀ {σ} {vars : List Slot} {s : Vals}, Vars num p.facts σ vars s → vars.length = s.length := fun h => by
    induction h with
    | nil => rfl
    | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]
  have h1 := drop_sound h (p.vars.length - n)
  obtain ⟨σ, h⟩ := h
  rwa [hlen h.vars] at h1 ⊢

/-- The places held are those the checker sees. -/
theorem Vars.cells (h : Vars num f σ vars s) : s.cells = cellsOf vars := by
  induction h with
  | nil => rfl
  | @cons l v vars s hl _ ih =>
    have hf := hl.fits
    rw [Vals.cells, cellsOf] at ih
    rw [Vals.cells, cellsOf, List.filterMap_cons, List.filterMap_cons, ih]
    revert hf
    cases l.shape <;> cases v.2 <;> intro hf <;> first
      | exact hf.elim
      | rfl
      | exact hf ▸ rfl

/-- Where no variable lives no lock is held. -/
theorem Vars.unheld (h : Vars num f σ vars s) (hl : (vars.all fun x => !x.living) = true) : s.cells = [] := by
  rw [h.cells]
  refine List.eq_nil_iff_forall_not_mem.mpr fun l hm => ?_
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hm
  have h1 := List.all_eq_true.mp hl x hx
  rw [Slot.living] at h1
  revert h1 he
  cases x.shape <;> intro h1 he <;> first | (cases h1; done) | (cases he; done)

theorem renumber_vars {ts : List Term} (hτ : ∀ i t, ts[i]? = some t → τ (i + 1) = t.den σ)
    (hg : g.tab.size = ts.length + 1) :
    ∀ {vars : List Slot} {s : Vals} {n : Nat}, Vars num f σ vars s →
      (∀ i l, vars[i]? = some l → ts[n + i]? = some l.term) →
      Vars num g τ (renumber (n + 1) vars) s := by
  intro vars s n h
  induction h generalizing n with
  | nil => exact fun _ => .nil
  | @cons l v vars s hl _ ih =>
    intro ht
    have h1 := ht 0 l rfl
    rw [Nat.add_zero] at h1
    have h2 : (⟨n + 1, 0⟩ : Term).den τ = l.term.den σ := by
      rw [Term.den, hτ n _ h1, Int.add_zero]
    refine .cons ⟨hl.name, ?_, by rw [h2]; exact hl.word, by rw [h2]; exact hl.fits⟩ (ih fun i m hm => ?_)
    · rw [hg]
      exact Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp h1).1
    · rw [Nat.add_assoc, Nat.add_comm 1]
      exact ht (i + 1) m hm

theorem renumber_names : ∀ (n : Nat) (vars : List Slot), (renumber n vars).map Slot.name = vars.map Slot.name
  | _, [] => rfl
  | n, l :: vars => by rw [renumber, List.map_cons, List.map_cons, renumber_names]

theorem renumber_skeleton : ∀ {n : Nat} {vars vars' : List Slot}, skeleton vars = skeleton vars' →
    renumber n vars = renumber n vars'
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | n, l :: vars, l' :: vars', h => by
    rw [skeleton, skeleton, List.map_cons, List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    rw [renumber, renumber, h.1.1, h.1.2, renumber_skeleton h.2]

theorem held_renumber : ∀ (n : Nat) (vars : List Slot), held (renumber n vars) = held vars
  | _, [] => rfl
  | n, l :: vars => by
    rw [renumber, held_cons, held_cons l, held_renumber]
    rfl

theorem tidy_sound (h : p.Of M num s ms) : p.tidy.Of M num s ms := by
  obtain ⟨σ, h⟩ := h
  have hw : ∀ t ∈ p.terms, 0 ≤ t.den σ ∧ t.den σ ≤ maxWord := fun t ht => by
    rcases List.mem_append.mp ht with ht | ht
    · exact (h.marksIn t ht).2
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ht
      have : ∀ {vars : List Slot} {s : Vals}, Vars num p.facts σ vars s → ∀ l ∈ vars, 0 ≤ l.term.den σ ∧
          l.term.den σ ≤ maxWord := fun h => by
        induction h with
        | nil => exact fun _ h => by cases h
        | cons h1 _ ih =>
          intro l hl
          rcases List.mem_cons.mp hl with rfl | hl
          · exact h1.word
          · exact ih l hl
      exact this h.vars l hl
  have hs := sat_view h.sat hw
  have hτ : ∀ i t, p.terms[i]? = some t →
      ((Term.const 0 :: p.terms).toArray.getD (i + 1) (.const 0)).den σ = t.den σ := fun i t ht => by
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_cons_succ, ht, Option.getD_some]
  have hsize := size_view (f := p.facts) p.terms
  have hlen : p.marks.length ≤ p.terms.length := by
    rw [Place.terms, List.length_append]
    exact Nat.le_add_right _ _
  have hm : ∀ i m, p.marks[i]? = some m → p.terms[i]? = some m := fun i m hm => by
    rw [Place.terms, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hm).1]
    exact hm
  refine ⟨_, hs, ?_, ?_, ?_, fun m hm' => ?_, ?_, Nat.le_trans (Nat.le_of_eq (held_renumber _ _)) h.room⟩
  · rw [show p.tidy.facts = p.facts.view p.terms from rfl, hsize]
    exact Nat.succ_pos _
  · refine renumber_vars hτ hsize h.vars fun i l hl => ?_
    rw [Place.terms, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map, hl]
    rfl
  · rw [Place.tidy, renumber_names]
    exact h.names
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm'
    have hi := List.mem_range.mp hi
    have h1 := hm i _ (List.getElem?_eq_getElem hi)
    refine ⟨?_, ?_⟩
    · rw [show p.tidy.facts = p.facts.view p.terms from rfl, hsize]
      exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le hi hlen)
    · rw [Term.den, hτ i _ h1, Int.add_zero]
      exact (h.marksIn _ (List.getElem_mem hi)).2
  · rw [← h.marks]
    refine List.ext_getElem? fun i => ?_
    rw [Place.tidy, List.getElem?_map, List.getElem?_map, List.getElem?_map]
    by_cases hi : i < p.marks.length
    · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
      refine congrArg some ?_
      show Term.den _ ⟨i + 1, 0⟩ = _
      rw [Term.den, hτ i _ (hm i _ (List.getElem?_eq_getElem hi)), Int.add_zero]
    · rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt hi),
        List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl

theorem size_tidy (p : Place) : p.tidy.facts.tab.size = p.marks.length + p.vars.length + 1 := by
  rw [show p.tidy.facts = p.facts.view p.terms from rfl, size_view, Place.terms, List.length_append, List.length_map]

theorem sat_joins {n : Nat} : ∀ {ws : List Place} {f : Facts}, (f.Sat σ ∨ ∃ q ∈ ws, q.tidy.facts.Sat σ) →
    f.tab.size = n → (∀ q ∈ ws, q.tidy.facts.tab.size = n) →
    (ws.foldl (fun f q => f.join q.tidy.facts) f).Sat σ ∧ (ws.foldl (fun f q => f.join q.tidy.facts) f).tab.size = n
  | [], f, h, hf, _ => ⟨h.elim id fun ⟨_, h, _⟩ => (by cases h), hf⟩
  | w :: ws, f, h, hf, hs => by
    have h1 := hs w List.mem_cons_self
    rw [List.foldl_cons]
    refine sat_joins (ws := ws) (f := f.join w.tidy.facts) ?_ ((size_join (hf.trans h1.symm)).trans hf)
      fun q hq => hs q (List.mem_cons_of_mem _ hq)
    rcases h with h | ⟨q, hq, h⟩
    · exact .inl (sat_join (.inl h))
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl (sat_join (.inr h))
      · exact .inr ⟨q, hq, h⟩

/-- What the ways to a place have in common holds after each of them. -/
theorem merge_sound {m : Place} {ws : List Place} (hm : merge p ws = .ok m) (hq : q = p ∨ q ∈ ws)
    (h : q.Of M num s ms) : m.Of M num s ms := by
  obtain ⟨_, h1, hm⟩ := bind_ok hm
  cases hm
  have hall : ∀ w ∈ ws, skeleton w.vars = skeleton p.vars ∧ w.marks.length = p.marks.length := fun w hw => by
    have := List.all_eq_true.mp (need_ok h1) w hw
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at this
    exact this
  have hsize : ∀ w ∈ ws, w.tidy.facts.tab.size = p.tidy.facts.tab.size := fun w hw => by
    obtain ⟨h2, h3⟩ := hall w hw
    have h4 := congrArg List.length h2
    rw [skeleton, skeleton, List.length_map, List.length_map] at h4
    rw [size_tidy, size_tidy, h3, h4]
  have hsame : q.tidy.vars = p.tidy.vars ∧ q.tidy.marks = p.tidy.marks := by
    rcases hq with rfl | hq
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := hall q hq
      rw [Place.tidy, Place.tidy, h3]
      exact ⟨renumber_skeleton h2, rfl⟩
  have hqs : q.tidy.facts.tab.size = p.tidy.facts.tab.size := by
    rcases hq with rfl | hq
    · rfl
    · exact hsize q hq
  obtain ⟨σ, h⟩ := tidy_sound h
  have hs := sat_joins (σ := σ) (f := p.tidy.facts) (ws := ws) (by
    rcases hq with rfl | hq
    · exact .inl h.sat
    · exact .inr ⟨q, hq, h.sat⟩) rfl hsize
  have hv := h.vars
  have hn := h.names
  have hi := h.marksIn
  have hm := h.marks
  have hr := h.room
  rw [hsame.1] at hv hn hr
  rw [hsame.2] at hi hm
  refine ⟨σ, hs.1, ?_, ?_, hn, fun m hm => ?_, hm, hr⟩
  · rw [hs.2, ← hqs]
    exact h.base
  · refine hv.sameSize ?_
    rw [hs.2, hqs]
  · rw [hs.2, ← hqs]
    exact hi m hm

/-- The words the living arrays take in whole pages, an empty one a word too. -/
def Vals.held (s : Vals) : Nat :=
  (s.map fun v => match v.2 with | .arr ws => wholePages (max 1 ws.length) | _ => 0).sum

theorem Vars.held (h : Vars num f σ vars s) : s.held ≤ M0a.held vars := by
  induction h with
  | nil => exact Nat.le_refl _
  | @cons l v vars s hl _ ih =>
    rw [held_cons, Vals.held, List.map_cons, List.sum_cons]
    refine Nat.add_le_add ?_ ih
    have hf := hl.fits
    rw [M0a.held, List.map_singleton, List.sum_singleton]
    revert hf
    cases l.shape <;> cases v.2 <;> intro hf <;> first
      | exact hf.elim
      | exact wholePages_mono hf.2.1
      | exact Nat.le_refl _

/-- The run is not wrong, and where it is only watched up to here the living arrays take at most `M` words, in
    whole pages. -/
def Outcome.Fine (M : Nat) : Outcome → Prop
  | .wrong => False
  | .cut s => s.held ≤ M
  | _ => True

theorem Place.At.fine (h : p.At M num s ms σ) : (Outcome.cut s).Fine M := Nat.le_trans h.vars.held h.room

end Gabbro.Core.Lang.M0a
