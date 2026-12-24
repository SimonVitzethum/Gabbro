module

public import Core.Lang.M0a.Exchanges

/-
  Who may use a cell of the program: the context that created it; or, if it is the place of a lock, who holds the lock,
  and nobody while the lock is free. A context gets the place with the lock and gives it back with the unlock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- Who may use a cell: a context, or nobody before lock `l` is taken. -/
inductive Owner where
  | ctx (c : Ctx)
  | lock (l : Lock)
  deriving DecidableEq

instance : Coe Ctx Owner := ⟨.ctx⟩

/-- Who may use the cell `x` at `b` now. -/
def owner (s : State) (b : Loc) (x : Ref.Cell) : Owner :=
  match lockOf s b x with
  | none => .ctx (s.creator b x.gen)
  | some l => match s.locks l with
    | none => .lock l
    | some h => .ctx h.1

/-- The cell at `b` is a live one that is `me`'s to use. -/
def Mine (s : State) (b : Loc) (x : Ref.Cell) (me : Owner := .ctx 0) : Prop :=
  s.cells b = some x ∧ x.state = .live ∧ owner s b x = me

variable {s t : State} {b d : Loc} {x y : Ref.Cell} {l : Lock} {me me' : Owner} {c : Ctx}

theorem lockOf_eq (h : t.creator b x.gen = s.creator b x.gen) : lockOf t b x = lockOf s b x := by
  rw [lockOf, lockOf, h]

theorem owner_eq (h : t.creator b x.gen = s.creator b x.gen) (h' : t.locks = s.locks) :
    owner t b x = owner s b x := by
  rw [owner, owner, lockOf_eq h, h, h']

theorem mine_same (h1 : t.cells = s.cells) (h2 : t.creator = s.creator) (h3 : t.locks = s.locks := by rfl) :
    Mine t b x me ↔ Mine s b x me := by
  rw [Mine, Mine, h1, owner_eq (congrFun (congrFun h2 b) x.gen) h3]

/-- A cell without a purpose is its creator's. -/
theorem owner_plain (h : x.purpose = 0) : owner s b x = .ctx (s.creator b x.gen) := by
  rw [owner, lockOf, if_neg fun h' => h'.1 h]

/-- A cell context 0 did not create is its creator's. -/
theorem owner_made (h : s.creator b x.gen ≠ 0) : owner s b x = .ctx (s.creator b x.gen) := by
  rw [owner, lockOf, if_neg fun h' => h h'.2]

theorem lockOf_some (h : lockOf s b x = some l) : x.purpose = l ∧ l ≠ 0 ∧ s.creator b x.gen = 0 := by
  rw [lockOf] at h
  split at h
  · rename_i h'
    cases h
    exact ⟨rfl, h'⟩
  · cases h

theorem lockOf_place (h : x.purpose = l) (hl : l ≠ 0) (h' : s.creator b x.gen = 0) : lockOf s b x = some l := by
  rw [lockOf, if_pos ⟨by rw [h]; exact hl, h'⟩, h]

/-- The place of a free lock is nobody's. -/
theorem owner_free (h : lockOf s b x = some l) (h' : s.locks l = none) : owner s b x = .lock l := by
  rw [owner, h]
  dsimp only
  rw [h']

/-- The place of a lock is its holder's. -/
theorem owner_held {r : Nat} (h : lockOf s b x = some l) (h' : s.locks l = some (c, r)) : owner s b x = .ctx c := by
  rw [owner, h]
  dsimp only
  rw [h']

/-- What a context may use it created, or it is the place of a lock it holds. -/
theorem owner_ctx (h : owner s b x = .ctx c) : (lockOf s b x = none ∧ s.creator b x.gen = c) ∨
    ∃ l r, lockOf s b x = some l ∧ s.locks l = some (c, r) := by
  rw [owner] at h
  split at h
  · exact .inl ⟨‹_›, Owner.ctx.inj h⟩
  · rename_i l hl
    split at h
    · cases h
    · rename_i p hp
      cases h
      exact .inr ⟨l, p.2, hl, hp⟩

theorem owner_lock (h : owner s b x = .lock l) : lockOf s b x = some l ∧ s.locks l = none := by
  rw [owner] at h
  split at h
  · cases h
  · rename_i hl
    split at h
    · cases h
      exact ⟨hl, ‹_›⟩
    · cases h

/-- The cell is one of context 0 or of the context that uses it. -/
theorem Mine.made (h : Mine s b x me) : s.creator b x.gen = 0 ∨ me = .ctx (s.creator b x.gen) := by
  rcases hl : lockOf s b x with _ | l
  · right
    rw [← h.2.2, owner, hl]
  · exact .inl (lockOf_some hl).2.2

/-- The cell at `b` is the place of lock `l`. -/
def LockPlace (s : State) (l : Lock) (b : Loc) (x : Ref.Cell) : Prop :=
  s.cells b = some x ∧ x.state = .live ∧ lockOf s b x = some l

/-- The place of a free lock is nobody's, and only that. -/
theorem place_free (h : s.locks l = none) : LockPlace s l b x ↔ Mine s b x (.lock l) :=
  ⟨fun h' => ⟨h'.1, h'.2.1, owner_free h'.2.2 h⟩, fun h' => ⟨h'.1, h'.2.1, (owner_lock h'.2.2).1⟩⟩

theorem LockPlace.owned (h : LockPlace s l b x) : Mine s b x (owner s b x) := ⟨h.1, h.2.1, rfl⟩

theorem LockPlace.held {r : Nat} (h : LockPlace s l b x) (h' : s.locks l = some (c, r)) : Mine s b x c :=
  ⟨h.1, h.2.1, owner_held h.2.2 h'⟩

theorem place_same (h1 : t.cells = s.cells) (h2 : t.creator = s.creator) : LockPlace t l b x ↔ LockPlace s l b x := by
  rw [LockPlace, LockPlace, h1, lockOf_eq (congrFun (congrFun h2 b) x.gen)]

/-- Two owners have no cell in common. -/
theorem Mine.ne (h : Mine s b x me) (h' : Mine s d y me') (hn : me ≠ me') : b ≠ d := by
  rintro rfl
  have hx := h.1.symm.trans h'.1
  cases hx
  exact hn (h.2.2.symm.trans h'.2.2)

/-- A new cell changes no other one. -/
theorem owner_new {n lb pu e : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label} (h : d ≠ b) :
    owner (Step.apply s (.alloc c b n lb kd pu e ly ex sh)) d x = owner s d x :=
  owner_eq (s := s) (t := Step.apply s (.alloc c b n lb kd pu e ly ex sh)) (if_neg fun he => h he.1) rfl

/-- Context `c` may use a cell it creates with the purpose `pu`: it is for no lock, or for one that context 0 holds. -/
def Grants (s : State) (c : Ctx) (pu : Nat) : Prop := pu = 0 ∨ c = 0 ∧ ∃ r, s.locks pu = some (0, r)

theorem owner_got {n lb pu e : Nat} {kd : Kind} {ly : Nat → Option (Nat × Nat)} {ex : Bool} {sh : Label}
    (h : Grants s c pu) (hx : (Step.apply s (.alloc c b n lb kd pu e ly ex sh)).cells b = some x) :
    owner (Step.apply s (.alloc c b n lb kd pu e ly ex sh)) b x = .ctx c := by
  have hx := (if_pos rfl).symm.trans hx
  cases hx
  have hc : (Step.apply s (.alloc c b n lb kd pu e ly ex sh)).creator b ((s.cells b).elim 0 fun cell =>
    cell.gen + 1) = c :=
    if_pos ⟨rfl, rfl⟩
  by_cases hp : pu = 0
  · rw [owner_plain hp]
    exact congrArg _ hc
  · obtain ⟨rfl, r, hr⟩ := h.resolve_left hp
    exact owner_held (l := pu) (r := r) (lockOf_place rfl hp hc) hr

theorem ctx_ne {c d : Ctx} (h : c ≠ d) : Owner.ctx c ≠ .ctx d := fun he => h (Owner.ctx.inj he)

end Gabbro.Core.Lang.M0a
