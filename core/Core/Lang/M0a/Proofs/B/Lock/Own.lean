module

public import Core.Lang.M0a.Proofs.B.Spot
public import Core.Lang.M0a.Proofs.Keep.Loop
public import Core.Lang.M0a.Proofs.Sound.Loop
public import Core.Lang.M0a.Proofs.Decls.Pages
public import Mathlib.Data.List.Perm.Subperm

/-
  Who owns the arrays behind the handle registers: every array in a register belongs to a living variable, or is the
  place of a lock that is held, so that none is left behind.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The variable `v` has the array `ws` behind the handle register `a`: it is its array, an empty one of one word, or
    the lock whose place this is. -/
def OwnedBy (a : Nat) (ws : List Nat) (v : (Name × Home) × (Name × Val)) : Prop :=
  (∃ n l, v.1.2 = .arr a n ∧ v.2.2 = .arr l ∧ ws.length = max 1 l.length) ∨
    v.1.2 = .cell a ∧ v.2.2 = .cell a ∧ ws.length = 1

/-- Every array behind a handle register is that of a living variable. -/
def Own (vs : Homes) (s : Vals) (R : Regs) : Prop := ∀ a ws, R.arr a = some ws → ∃ v ∈ vs.zip s, OwnedBy a ws v

variable {vs us : Homes} {s t : Vals} {R S T : Regs} {n m : Nat} {M : Nat} {num : Numbers} {p q : Place}
  {ms : List Int}

theorem Own.same (h : Own vs s R) (he : S.arr = R.arr) : Own vs s S := fun a ws ha => h a ws (by rw [← he]; exact ha)

theorem Own.cons (h : Own vs s R) (v : Name × Home) (x : Name × Val) : Own (v :: vs) (x :: s) R := fun a ws ha =>
  let ⟨u, hu, h⟩ := h a ws ha
  ⟨u, by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hu, h⟩

/-- A new array. -/
theorem Own.new (h : Own vs s R) (x : Name) {a n : Nat} {ws l : List Nat} (hl : ws.length = max 1 l.length)
    (hs : S.arr = upd R.arr a (some ws)) : Own ((x, .arr a n) :: vs) ((x, .arr l) :: s) S := by
  intro b us hb
  rw [hs] at hb
  by_cases he : b = a
  · subst he
    rw [upd, if_pos rfl] at hb
    cases hb
    exact ⟨((x, .arr b n), (x, .arr l)), by rw [List.zip_cons_cons]; exact List.mem_cons_self,
      .inl ⟨n, l, rfl, rfl, hl⟩⟩
  · rw [upd, if_neg he] at hb
    exact h.cons _ _ b us hb

theorem put_there {x : Name} {o : Home} (v : Val) (h : vs.Hold s R) (hx : vs.find x = some o) :
    (∃ u ∈ vs.zip (s.put x v), u.1.2 = o ∧ u.2.2 = v) ∧
      ∀ e ∈ vs.zip s, e.1.2 = o ∨ e ∈ vs.zip (s.put x v) := by
  induction h with
  | nil => cases hx
  | @cons y w ys ws hy _ ih =>
    rw [Homes.find, List.find?_cons, ← hy.1] at hx
    rw [Vals.put]
    by_cases hn : (y.1 == x) = true
    · rw [hn] at hx
      cases hx
      rw [if_pos hn, List.zip_cons_cons, List.zip_cons_cons]
      exact ⟨⟨_, List.mem_cons_self, rfl, rfl⟩, fun e he => (List.mem_cons.mp he).imp (fun h => by rw [h])
        (List.mem_cons_of_mem _)⟩
    · rw [if_neg hn, List.zip_cons_cons, List.zip_cons_cons]
      rw [Bool.not_eq_true] at hn
      rw [hn] at hx
      obtain ⟨⟨u, hu, h1⟩, h2⟩ := ih hx
      refine ⟨⟨u, List.mem_cons_of_mem _ hu, h1⟩, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact .inr List.mem_cons_self
      · exact (h2 e he).imp id (List.mem_cons_of_mem _)

/-- A new value of a variable, and with it the array behind its handle. -/
theorem Own.put (h : Own vs s R) {x : Name} {o : Home} {v : Val} (hh : vs.Hold s R) (hx : vs.find x = some o)
    (hs : ∀ a, (∀ n, o ≠ .arr a n) → S.arr a = R.arr a)
    (hv : ∀ a n ws, o = .arr a n → S.arr a = some ws → ∃ l, v = .arr l ∧ ws.length = max 1 l.length)
    (hc : ∀ l, o ≠ .cell l := by exact nofun) : Own vs (s.put x v) S := by
  intro a ws ha
  obtain ⟨⟨u, hu, h1, h2⟩, h3⟩ := put_there v hh hx
  by_cases he : ∃ n, o = .arr a n
  · obtain ⟨n, he⟩ := he
    obtain ⟨l, h4, h5⟩ := hv a n ws he ha
    exact ⟨u, hu, .inl ⟨n, l, h1.trans he, h2.trans h4, h5⟩⟩
  · obtain ⟨e, h4, h5⟩ := h a ws (by rw [← hs a fun n hn => he ⟨n, hn⟩]; exact ha)
    refine ⟨e, (h3 e h4).resolve_left fun h7 => ?_, h5⟩
    rcases h5 with ⟨n, _, h5, _⟩ | ⟨h5, _⟩
    · exact he ⟨n, h7.symm.trans h5⟩
    · exact hc a (h7.symm.trans h5)

/-- The variable a name finds, with its home and its value. -/
theorem find_there {x : Name} {o : Home} {v : Val} (h : vs.Hold s R) (hx : vs.find x = some o) (hv : s.find x = some
    v) :
    ∃ u ∈ vs.zip s, u.1.2 = o ∧ u.2.2 = v := by
  induction h with
  | nil => cases hx
  | @cons y w ys ws hy _ ih =>
    rw [Homes.find, List.find?_cons, ← hy.1] at hx
    rw [Vals.find, List.find?_cons] at hv
    rw [List.zip_cons_cons]
    by_cases hn : (y.1 == x) = true
    · rw [hn] at hx hv
      cases hx
      cases hv
      exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    · rw [Bool.not_eq_true] at hn
      rw [hn] at hx hv
      obtain ⟨u, hu, h⟩ := ih hx hv
      exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

/-- A register belongs to one variable only. -/
theorem apart_zip {u v : (Name × Home) × (Name × Val)} {c : Cell} : ∀ {vs : Homes} {s : Vals}, vs.Apart →
    u ∈ vs.zip s → v ∈ vs.zip s → c ∈ u.1.2.cells → c ∈ v.1.2.cells → u = v
  | [], _, _, hu, _, _, _ => by cases hu
  | _ :: _, [], _, hu, _, _, _ => by cases hu
  | y :: vs, x :: s, h, hu, hv, h1, h2 => by
    obtain ⟨h3, h4⟩ := List.pairwise_cons.mp h
    rw [List.zip_cons_cons] at hu hv
    rcases List.mem_cons.mp hu with rfl | hu <;> rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · exact absurd h2 (h3 _ (List.of_mem_zip (a := v.1) (b := v.2) hv).1 c h1)
    · exact absurd h1 (h3 _ (List.of_mem_zip (a := u.1) (b := u.2) hu).1 c h2)
    · exact apart_zip h4 hu hv h1 h2

theorem array_find {x : Name} {l : List Nat} (h : s.array x = some l) : s.find x = some (.arr l) := by
  rw [Vals.array] at h
  split at h
  · rename_i he
    cases h
    exact he
  · cases h

theorem Homes.mem_cells {v : Name × Home} {l : Nat} (hv : v ∈ vs) (hl : v.2 = .cell l) : l ∈ vs.cells :=
  List.mem_filterMap.mpr ⟨v, hv, by rw [hl]⟩

/-- The array behind the handle of a variable has the length of its value. -/
theorem Own.size (h : Own vs s R) (hf : Fit num vs n s R) {x : Name} {a m : Nat} {ws l : List Nat}
    (hx : vs.find x = some (.arr a m)) (hl : s.array x = some l) (hw : R.arr a = some ws) :
    ws.length = max 1 l.length := by
  obtain ⟨u, hu, h1, h2⟩ := find_there hf.hold hx (array_find hl)
  obtain ⟨v, hv, ⟨m, l', h3, h4, h5⟩ | ⟨h3, _⟩⟩ := h a ws hw
  · obtain rfl := apart_zip (c := (true, a)) hf.apart hu hv (by rw [h1]; exact List.mem_cons_self)
      (by rw [h3]; exact List.mem_cons_self)
    cases h2.symm.trans h4
    exact h5
  · exact absurd (hf.keys.own _ (Homes.mem_cells (List.of_mem_zip (a := v.1) (b := v.2) hv).1 h3)) (hf.array hx)

/-- A slot of a living array, or of a lock that is held, is alive. -/
theorem living_of {f : Facts} {σ : Nat → Int} {vars : List Slot} (h : Vars num f σ vars s) {y : Name × Val}
    (hy : y ∈ s) (hl : (∃ l, y.2 = .arr l) ∨ ∃ l, y.2 = .cell l) : ∃ x ∈ vars, x.living = true := by
  induction h with
  | nil => cases hy
  | @cons x v _ _ hx _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨x, List.mem_cons_self, ?_⟩
      have hf := hx.fits
      rw [Slot.living]
      rcases hl with ⟨l, hl⟩ | ⟨l, hl⟩ <;> rw [hl] at hf <;> revert hf <;> cases x.shape <;> intro hf <;>
        first | exact hf.elim | rfl
    · obtain ⟨z, hz, h⟩ := ih hy
      exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

theorem OwnedBy.living {a : Nat} {ws : List Nat} {v : (Name × Home) × (Name × Val)} (h : OwnedBy a ws v) :
    (∃ l, v.2.2 = .arr l) ∨ ∃ l, v.2.2 = .cell l :=
  h.imp (fun ⟨_, l, _, h, _⟩ => ⟨l, h⟩) fun h => ⟨a, h.2.1⟩

/-- Where no variable lives there is no array. -/
theorem Own.bare (h : Own vs s R) (hp : p.Of M num s ms) (hl : (p.vars.all fun x => !x.living) = true) (a : Nat) :
    R.arr a = none := by
  cases ha : R.arr a with
  | none => rfl
  | some ws =>
    obtain ⟨v, hv, h1⟩ := h a ws ha
    obtain ⟨_, hp⟩ := hp
    obtain ⟨x, hx, h2⟩ := living_of hp.vars (List.of_mem_zip (a := v.1) (b := v.2) hv).2 h1.living
    have := List.all_eq_true.mp hl x hx
    rw [h2] at this
    cases this

theorem Vars.take {f : Facts} {σ : Nat → Int} {vars : List Slot} (h : Vars num f σ vars s) :
    ∀ k, Vars num f σ (vars.take k) (s.take k) := by
  induction h with
  | nil => intro k; rw [List.take_nil, List.take_nil]; exact .nil
  | cons h1 _ ih =>
    intro k
    cases k with
    | zero => exact .nil
    | succ k => exact .cons h1 (ih k)

/-- The arrays after a block that is left are those of the variables from before it. -/
theorem Own.leave (h : Own (us ++ vs) s R) (hl : s.length = us.length + vs.length) (hp : p.Of M num s ms)
    (hq : p.leave vs.length = .ok q) : Own vs (s.leave vs.length) R := by
  obtain ⟨σ, hp⟩ := hp
  obtain ⟨_, h1, _⟩ := bind_ok hq
  have h1 := need_ok h1
  have hn : s.length - vs.length = us.length := by omega
  rw [hp.vars.length, hn] at h1
  intro a ws ha
  obtain ⟨v, hv, h2⟩ := h a ws ha
  rw [← List.take_append_drop us.length s, List.zip_append (by rw [List.length_take]; omega)] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨x, hx, h5⟩ := living_of (hp.vars.take us.length) (List.of_mem_zip (a := v.1) (b := v.2) hv).2 h2.living
    have := List.all_eq_true.mp h1 x hx
    rw [h5] at this
    cases this
  · refine ⟨v, ?_, h2⟩
    rw [Vals.leave, hn]
    exact hv

/-- The words of the arrays of variables, in whole pages, are those the values count. -/
theorem own_pages : ∀ {vs : Homes} {s : Vals} {m : Nat → Option (List Nat)},
    (∀ k ws, m k = some ws → ∃ v ∈ vs.zip s, ∃ a n l, v.1.2 = .arr a n ∧ a = k ∧ v.2.2 = .arr l ∧
      ws.length = max 1 l.length) → ∀ l : List Nat, l.Nodup →
    (l.map fun k => wholePages (((m k).map List.length).getD 0)).sum ≤ s.held := by
  have bare : ∀ {m : Nat → Option (List Nat)}, (∀ k, m k = none) → ∀ l : List Nat,
      (l.map fun k => wholePages (((m k).map List.length).getD 0)).sum = 0 := by
    intro m h l
    induction l with
    | nil => rfl
    | cons k l ih => rw [List.map_cons, List.sum_cons, ih, h k]; exact wholePages_zero
  intro vs
  induction vs with
  | nil =>
    intro s m h l _
    rw [bare (fun k => ?_) l]
    · exact Nat.zero_le _
    · cases hk : m k with
      | none => rfl
      | some ws => obtain ⟨_, hv, _⟩ := h k ws hk; cases hv
  | cons v vs ih =>
    intro s
    cases s with
    | nil =>
      intro m h l _
      rw [bare (fun k => ?_) l]
      · exact Nat.zero_le _
      · cases hk : m k with
        | none => rfl
        | some ws => obtain ⟨_, hv, _⟩ := h k ws hk; cases hv
    | cons x s =>
      intro m h l hl
      by_cases hx : ∃ a n us, v.2 = .arr a n ∧ x.2 = .arr us
      · obtain ⟨a, n, us, h1, h2⟩ := hx
        -- the array of the first variable apart from the others
        have hc : Vals.held (x :: s) = wholePages (max 1 us.length) + Vals.held s := by
          rw [Vals.held, List.map_cons, List.sum_cons, h2]
          rfl
        have ha : ((m a).map List.length).getD 0 ≤ max 1 us.length ∨ ∃ e ∈ vs.zip s, ∃ b n l, e.1.2 = .arr b n ∧
            b = a ∧ e.2.2 = .arr l ∧ ((m a).map List.length).getD 0 = max 1 l.length := by
          cases hk : m a with
          | none => exact .inl (Nat.zero_le _)
          | some ws =>
            obtain ⟨e, he, b, n', l', h3, h4, h5, h6⟩ := h _ ws hk
            rw [List.zip_cons_cons] at he
            rcases List.mem_cons.mp he with rfl | he
            · cases h2.symm.trans h5
              exact .inl (Nat.le_of_eq h6)
            · exact .inr ⟨e, he, b, n', l', h3, h4, h5, h6⟩
        rcases ha with ha | ha
        · have h' := ih (s := s) (m := fun k => if k = a then none else m k) (fun k ws hk => by
            split at hk
            · cases hk
            · rename_i hka
              obtain ⟨e, he, b, n', l', h3, h4, h5⟩ := h k ws hk
              rw [List.zip_cons_cons] at he
              rcases List.mem_cons.mp he with rfl | he
              · cases h1.symm.trans h3
                exact absurd h4.symm hka
              · exact ⟨e, he, b, n', l', h3, h4, h5⟩) (l.erase a) (hl.erase _)
          have he : ((l.erase a).map fun k => wholePages (((if k = a then none else m k).map List.length).getD
              0)) =
              (l.erase a).map fun k => wholePages (((m k).map List.length).getD 0) := List.map_congr_left fun k hk
                  => by
            rw [if_neg (List.Nodup.mem_erase_iff hl |>.mp hk).1]
          rw [he] at h'
          rw [hc]
          by_cases hm : a ∈ l
          · rw [((List.perm_cons_erase hm).map _).sum_nat, List.map_cons, List.sum_cons]
            exact Nat.add_le_add (wholePages_mono ha) h'
          · rw [List.erase_of_not_mem hm] at h'
            exact Nat.le_trans h' (Nat.le_add_left _ _)
        · rw [hc]
          refine Nat.le_trans (ih (fun k ws hk => ?_) l hl) (Nat.le_add_left _ _)
          obtain ⟨e, he, b, n', l', h3, h4, h5, h6⟩ := h k ws hk
          rw [List.zip_cons_cons] at he
          rcases List.mem_cons.mp he with rfl | he
          · cases h1.symm.trans h3
            subst h4
            rw [hk] at ha
            obtain ⟨e, he, b, n', l'', h3, h4, h5, h7⟩ := ha
            exact ⟨e, he, b, n', l'', h3, h4, h5, h7⟩
          · exact ⟨e, he, b, n', l', h3, h4, h5, h6⟩
      · refine Nat.le_trans (ih (s := s) (m := m) (fun k ws hk => ?_) l hl) ?_
        · obtain ⟨e, he, b, n', l', h3, h4, h5, h6⟩ := h k ws hk
          rw [List.zip_cons_cons] at he
          rcases List.mem_cons.mp he with rfl | he
          · exact absurd ⟨b, n', l', h3, h5⟩ hx
          · exact ⟨e, he, b, n', l', h3, h4, h5, h6⟩
        · rw [Vals.held, Vals.held, List.map_cons, List.sum_cons]
          exact Nat.le_add_left _ _

/-- The words behind the handle registers `l`, each array in whole pages. -/
def Regs.pages (S : Regs) (l : List Nat) : Nat := (l.map fun k => wholePages (((S.arr k).map List.length).getD 0)).sum

/-- Next to the arrays behind the handle registers there is room for `n` words, each in whole pages. -/
def RoomFor (M : Nat) (S : Regs) (n : Nat) : Prop := ∀ l : List Nat, l.Nodup → S.pages l + wholePages n ≤ M

/-- The words behind the handle registers are those of the living arrays, and one for each lock that is held. -/
theorem Own.pages (h : Own vs s R) (hk : Keys num vs R) {C l : List Nat} (hC : ∀ a ∈ vs.cells, a ∈ C) (hl : l.Nodup) :
    R.pages l ≤ s.held + wholePages 1 * C.length := by
  let q : Nat → Bool := fun a => vs.cells.contains a
  have hp := ((List.filter_append_perm q l).map fun k => wholePages (((R.arr k).map List.length).getD 0)).sum_nat
  rw [Regs.pages, ← hp, List.map_append, List.sum_append, Nat.add_comm]
  refine Nat.add_le_add ?_ ?_
  · have h1 := own_pages (vs := vs) (s := s) (m := fun k => if k ∈ vs.cells then none else R.arr k) (fun k ws hk' => by
      split at hk'
      · cases hk'
      · rename_i hc
        obtain ⟨v, hv, ⟨n, l, h1, h2, h3⟩ | ⟨h1, _⟩⟩ := h k ws hk'
        · exact ⟨v, hv, k, n, l, h1, rfl, h2, h3⟩
        · exact absurd (Homes.mem_cells (List.of_mem_zip (a := v.1) (b := v.2) hv).1 h1) hc) (l.filter fun x => !q x)
      (hl.filter _)
    refine Nat.le_trans (Nat.le_of_eq (congrArg List.sum (List.map_congr_left fun k hk => ?_))) h1
    have hc : k ∉ vs.cells := fun hc => by
      have := (List.mem_filter.mp hk).2
      rw [show q k = true from List.contains_iff_mem.mpr hc] at this
      cases this
    rw [if_neg hc]
  · have hin : ∀ a ∈ l.filter q, a ∈ vs.cells := fun a ha => List.contains_iff_mem.mp (List.mem_filter.mp ha).2
    have hle := (List.subperm_of_subset (hl.filter q) fun a ha => hC a (hin a ha)).length_le
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left _ hle)
    revert hin
    generalize l.filter q = l'
    intro hin
    induction l' with
    | nil => exact Nat.zero_le _
    | cons a l' ih =>
      have h1 := ih fun b hb => hin b (List.mem_cons_of_mem _ hb)
      have ha := hin a List.mem_cons_self
      have h2 := hk.here a (hk.own a ha)
      rw [if_pos ha] at h2
      obtain ⟨w, h2⟩ := h2
      rw [List.map_cons, List.sum_cons, h2, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add_right h1 _

/-- The memory of a context: that of its arrays, and a page for each lock. -/
def roomWith (M : Nat) (num : Numbers) : Nat := M + wholePages 1 * num.locks.length

theorem Own.room (h : Own vs s R) (hk : Keys num vs R) (hs : s.held + wholePages n ≤ M) :
    RoomFor (roomWith M num) R n := fun l hl => by
  have := h.pages hk (C := num.locks) hk.own hl
  rw [roomWith]
  omega

/-- There is room for the place of a lock that is not held. -/
theorem Own.roomLock (h : Own vs s R) (hk : Keys num vs R) (hs : s.held ≤ M) {l : Nat} (hl : l ∈ num.locks)
    (hn : l ∉ vs.cells) : RoomFor (roomWith M num) R 1 := fun as ha => by
  have := h.pages hk (C := num.locks.erase l) (fun a hm =>
    (List.mem_erase_of_ne fun e => hn (by rw [← e]; exact hm)).mpr (hk.own a hm)) ha
  have hp := List.length_pos_of_mem hl
  rw [List.length_erase_of_mem hl] at this
  obtain ⟨k, hk'⟩ : ∃ k, num.locks.length = k + 1 := ⟨num.locks.length - 1, by omega⟩
  rw [roomWith, hk', Nat.mul_succ]
  rw [hk', Nat.add_sub_cancel] at this
  omega

/-- The words behind other names of the same registers. -/
theorem RoomFor.through (h : RoomFor M S n) {m : Nat → Option (List Nat)} {f : Nat → Nat}
    (hm : ∀ k ws, m k = some ws → ∃ a, f a = k ∧ S.arr a = some ws) {l : List Nat} (hl : l.Nodup) :
    (l.map fun k => ((m k).map List.length).getD 0).sum + n ≤ M := by
  obtain ⟨as, h1, _, h3⟩ : ∃ as : List Nat, as.Nodup ∧ (∀ a ∈ as, f a ∈ l) ∧
      (l.map fun k => ((m k).map List.length).getD 0).sum ≤ S.pages as := by
    induction l with
    | nil => exact ⟨[], .nil, nofun, Nat.zero_le _⟩
    | cons k l ih =>
      obtain ⟨h4, h5⟩ := List.nodup_cons.mp hl
      obtain ⟨as, h1, h2, h3⟩ := ih h5
      cases hk : m k with
      | none =>
        refine ⟨as, h1, fun a ha => List.mem_cons_of_mem _ (h2 a ha), ?_⟩
        rw [List.map_cons, List.sum_cons, hk]
        exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) h3
      | some ws =>
        obtain ⟨a, rfl, ha⟩ := hm k ws hk
        refine ⟨a :: as, List.nodup_cons.mpr ⟨fun h => h4 (h2 a h), h1⟩, fun b hb => ?_, ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (h2 b hb)
        · rw [Regs.pages, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hk, ha]
          exact Nat.add_le_add (le_wholePages _) h3
  exact Nat.le_trans (Nat.add_le_add h3 (le_wholePages _)) (h as h1)

/-- The instruction line of a thin form starts contexts in the only domain, and there is room for the place of a lock
    where it is made and where it is taken. Context `0` makes the places, and hands them only to others, who give them
    back to it. Who waits for the end of a context holds no lock. -/
def Extra.InHand (M : Nat) (me : Ctx) (S : Regs) : Extra → Prop
  | .spawn _ _ d => d = 0
  | .lock l _ => (S.key l = true → RoomFor M S 1) ∧ (S.key l = true ∨ me = 0 ∨ l = 0)
  | .unlock l => S.key l = true ∨ me = 0 ∨ l = 0
  | .allocL a _ w _ _ _ => (S.arr a = none ∧ RoomFor M S (S.num w)) ∧ me = 0
  | .share _ c => S.num c ≠ me
  | .grant _ c => S.num c = 0 ∧ me ≠ 0
  | .join _ => ∀ l, S.mine l = none
  | .mark _ | .require _ | .pick .. => True
  | _ => False

/-- What holds at the lines a run of an accepted text comes to, beyond that none breaks a guarantee: an array is put
    only into an empty handle register, it fits into the memory next to those that are there, each in whole pages, and
    none is left at a `stop`, nor a lock held, nor by context `0` a place. -/
def InHand (M : Nat) (me : Ctx) : Atom → Regs → Prop
  | .allocS a _ w, S => (S.arr a = none ∧ RoomFor M S (S.num w)) ∧ S.key a = false
  | .free a, S => S.key a = true → me = 0 ∧ S.mine a ≠ none
  | .stop, S => (∀ a, S.arr a = none) ∧ (∀ l, S.mine l = none) ∧ (me = 0 → ∀ l, S.key l = false)
  | .more x _, S => x.InHand M me S
  | _, _ => True

/-- What context `me` does with the places of locks: context `0` makes them and gives them up, the others give them back
    to it, and nobody hands one to itself. -/
structure Numbers.At (num : Numbers) (me : Ctx) : Prop where
  drops : num.drops ≠ [] → me = 0
  backs : num.backs ≠ [] → me ≠ 0
  gifts : ∀ c, num.gifts c ≠ [] → c ≠ me
  all : me = 0 → num.locks ⊆ num.drops

theorem Numbers.Bare.at (h : num.Bare) (c : Ctx) : num.At c :=
  ⟨fun h1 => absurd h.drops h1, fun h1 => absurd h.backs h1, fun a h1 => absurd (h.gifts a) h1,
    fun _ => by rw [h.locks]; exact List.nil_subset _⟩

/-- How a block that began with `s` and `R` ends: its arrays have their owners, some of them variables of the block. -/
def Ending (num : Numbers) (b : Body) (vs : Homes) (n : Nat) (R : Regs) (s : Vals) (T : Regs) : Prop :=
  ∃ tr us s', Run num s b tr (.fin s') ∧ After num vs n R s' T ∧ Own (us ++ vs) s' T ∧ s'.length = us.length + vs.length

/-- What the checker promises of the arrays in the lines of a block. -/
def Owned (d : Decls) (num : Numbers) (me : Ctx) (b : Body) : Prop :=
  ∀ {p ps s ms vs n R}, b.check d p = .ok ps → p.Of d.memory num s ms → Fit num vs n s R → Own vs s R →
    Fine (InHand (roomWith d.memory num) me) (Ending num b vs n R s) R (b.low num vs n).1

variable {b k : Body}

/-- The end of what follows a new variable. -/
theorem Ending.tail {v : Name × Home} (h : Ending num k (v :: vs) m S t T)
    (hr : ∀ tr s', Run num t k tr (.fin s') → ∃ tr, Run num s b tr (.fin s')) (hn : n ≤ m)
    (hv : ∀ c ∈ v.2.cells, n ≤ c.2) (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r)
    (hc : ∀ k, v.2 ≠ .cell k := by exact nofun) : Ending num b vs n R s T := by
  obtain ⟨tr, us, s', h1, h2, h3, h4⟩ := h
  obtain ⟨tr, h1⟩ := hr _ _ h1
  refine ⟨tr, us ++ [v], s', h1, h2.tail hn hv hs hc, ?_, ?_⟩
  · rw [List.append_assoc]
    exact h3
  · rw [h4, List.length_append, List.length_cons, List.length_singleton]
    omega

theorem Ending.weaken (h : Ending num k vs m S t T)
    (hr : ∀ tr s', Run num t k tr (.fin s') → ∃ tr, Run num s b tr (.fin s')) (hn : n ≤ m)
    (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r) : Ending num b vs n R s T := by
  obtain ⟨tr, us, s', h1, h2, h3, h4⟩ := h
  obtain ⟨tr, h1⟩ := hr _ _ h1
  exact ⟨tr, us, s', h1, h2.weaken hn hs, h3, h4⟩

end Gabbro.Core.Lang.M0a
