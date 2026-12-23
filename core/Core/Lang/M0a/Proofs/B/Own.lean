module

public import Core.Lang.M0a.Proofs.B.Spot
public import Core.Lang.M0a.Proofs.Keep.Loop
public import Core.Lang.M0a.Proofs.Sound.Loop

/-
  Who owns the arrays behind the handle registers: every array in a register belongs to a living variable, so that none
  is left behind.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Every array behind a handle register is that of a living variable with this handle, of its length, an empty one of
    one word. -/
def Own (vs : Homes) (s : Vals) (R : Regs) : Prop :=
  ∀ a ws, R.arr a = some ws → ∃ v ∈ vs.zip s, ∃ n l, v.1.2 = .arr a n ∧ v.2.2 = .arr l ∧ ws.length = max 1 l.length

variable {vs us : Homes} {s t : Vals} {R S T : Regs} {n m : Nat} {M : Nat} {num : Name → Nat} {p q : Place}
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
    exact ⟨((x, .arr b n), (x, .arr l)), by rw [List.zip_cons_cons]; exact List.mem_cons_self, n, l, rfl, rfl, hl⟩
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
    (hv : ∀ a n ws, o = .arr a n → S.arr a = some ws → ∃ l, v = .arr l ∧ ws.length = max 1 l.length) :
    Own vs (s.put x v) S := by
  intro a ws ha
  obtain ⟨⟨u, hu, h1, h2⟩, h3⟩ := put_there v hh hx
  by_cases he : ∃ n, o = .arr a n
  · obtain ⟨n, he⟩ := he
    obtain ⟨l, h4, h5⟩ := hv a n ws he ha
    exact ⟨u, hu, n, l, h1.trans he, h2.trans h4, h5⟩
  · obtain ⟨e, h4, n, l, h5, h6⟩ := h a ws (by rw [← hs a fun n hn => he ⟨n, hn⟩]; exact ha)
    rcases h3 e h4 with h7 | h7
    · exact absurd ⟨n, h7.symm.trans h5⟩ he
    · exact ⟨e, h7, n, l, h5, h6⟩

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

/-- The array behind the handle of a variable has the length of its value. -/
theorem Own.size (h : Own vs s R) (hh : vs.Hold s R) (ha : vs.Apart) {x : Name} {a n : Nat} {ws l : List Nat}
    (hx : vs.find x = some (.arr a n)) (hl : s.array x = some l) (hw : R.arr a = some ws) :
    ws.length = max 1 l.length := by
  obtain ⟨u, hu, h1, h2⟩ := find_there hh hx (array_find hl)
  obtain ⟨v, hv, m, l', h3, h4, h5⟩ := h a ws hw
  obtain rfl := apart_zip (c := (true, a)) ha hu hv (by rw [h1]; exact List.mem_cons_self)
    (by rw [h3]; exact List.mem_cons_self)
  cases h2.symm.trans h4
  exact h5

/-- A slot of a living array is alive. -/
theorem living_arr {f : Facts} {σ : Nat → Int} {vars : List Slot} (h : Vars num f σ vars s) {y : Name × Val}
    (hy : y ∈ s) {l : List Nat} (hl : y.2 = .arr l) : ∃ x ∈ vars, x.living = true := by
  induction h with
  | nil => cases hy
  | @cons x v _ _ hx _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨x, List.mem_cons_self, ?_⟩
      have hf := hx.fits
      rw [hl] at hf
      rw [Slot.living]
      revert hf
      cases x.shape <;> intro hf <;> first | exact hf.elim | rfl
    · obtain ⟨z, hz, h⟩ := ih hy
      exact ⟨z, List.mem_cons_of_mem _ hz, h⟩

/-- Where no variable lives there is no array. -/
theorem Own.bare (h : Own vs s R) (hp : p.Of M num s ms) (hl : (p.vars.all fun x => !x.living) = true) (a : Nat) :
    R.arr a = none := by
  cases ha : R.arr a with
  | none => rfl
  | some ws =>
    obtain ⟨v, hv, _, l, _, h1, _⟩ := h a ws ha
    obtain ⟨_, hp⟩ := hp
    obtain ⟨x, hx, h2⟩ := living_arr hp.vars (List.of_mem_zip (a := v.1) (b := v.2) hv).2 h1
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
  obtain ⟨v, hv, n, l, h2, h3, h4⟩ := h a ws ha
  rw [← List.take_append_drop us.length s, List.zip_append (by rw [List.length_take]; omega)] at hv
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨x, hx, h5⟩ := living_arr (hp.vars.take us.length) (List.of_mem_zip (a := v.1) (b := v.2) hv).2 h3
    have := List.all_eq_true.mp h1 x hx
    rw [h5] at this
    cases this
  · refine ⟨v, ?_, n, l, h2, h3, h4⟩
    rw [Vals.leave, hn]
    exact hv

/-- The instruction line of a thin form touches no array, and starts contexts in the only domain. -/
def Extra.Bare : Extra → Prop
  | .spawn _ _ d => d = 0
  | .join _ | .mark _ | .require _ => True
  | _ => False

/-- What holds at the lines a run of an accepted text comes to, beyond that none breaks a guarantee: an array is put
    only into an empty handle register, it fits into the memory next to those that are there, each in whole pages,
        and none is left at a
    `stop`. -/
def InHand (M : Nat) : Atom → Regs → Prop
  | .allocS a _ w, S => S.arr a = none ∧
      ∃ (vs : Homes) (s : Vals), Own vs s S ∧ vs.Apart ∧ s.length = vs.length ∧ s.held + wholePages (S.num w) ≤ M
  | .stop, S => ∀ a, S.arr a = none
  | .more x _, _ => x.Bare
  | _, _ => True

/-- How a block that began with `s` and `R` ends: its arrays have their owners, some of them variables of the block. -/
def Ending (num : Name → Nat) (b : Body) (vs : Homes) (n : Nat) (R : Regs) (s : Vals) (T : Regs) : Prop :=
  ∃ tr us s', Run num s b tr (.fin s') ∧ After vs n R s' T ∧ Own (us ++ vs) s' T ∧ s'.length = us.length + vs.length

/-- What the checker promises of the arrays in the lines of a block. -/
def Owned (d : Decls) (num : Name → Nat) (b : Body) : Prop :=
  ∀ {p ps s ms vs n R}, b.check d p = .ok ps → p.Of d.memory num s ms → Fit vs n s R → Own vs s R →
    Fine (InHand d.memory) (Ending num b vs n R s) R (b.low num vs n).1

variable {b k : Body}

/-- The end of what follows a new variable. -/
theorem Ending.tail {v : Name × Home} (h : Ending num k (v :: vs) m S t T)
    (hr : ∀ tr s', Run num t k tr (.fin s') → ∃ tr, Run num s b tr (.fin s')) (hn : n ≤ m)
    (hv : ∀ c ∈ v.2.cells, n ≤ c.2) (hs : ∀ r, r < n → vs.Free r → S.num r = R.num r) : Ending num b vs n R s T := by
  obtain ⟨tr, us, s', h1, h2, h3, h4⟩ := h
  obtain ⟨tr, h1⟩ := hr _ _ h1
  refine ⟨tr, us ++ [v], s', h1, h2.tail hn hv hs, ?_, ?_⟩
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
