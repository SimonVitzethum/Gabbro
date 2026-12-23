module

public import Core.Trusted.Proofs.Solo.Change
public import Core.Trusted.Proofs.Solo.Tally

/-
  A state of A that has followed the first events of a solo execution of B (`Meet`): the same cells, the words of the
  cells of the program context, its answers, and nothing above level zero. One lemma per event that changes any of it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {n : Nat} {s s' : State}

/-- The newest answer to question `q` that reached context 0 before event `n`, with no crash since. -/
def Execution.Told (x : Execution) (n q : Nat) (m : Message) : Prop :=
  m.qid = q ∧ ∃ j, j < n ∧ x.event j = some (.recv 0 m) ∧ (∀ k, j < k → k < n → ¬ x.Down k) ∧
    ∀ j' m', j < j' → j' < n → x.event j' = some (.recv 0 m') → m'.qid ≠ q

/-- The state `s` of A stands where `x` stands before event `n`. -/
structure Meet (x : Execution) (n : Nat) (s : State) : Prop where
  started : s.started 0 = true
  dur : s.durRegion = none
  dom : ∀ c, s.dom c = x.domain0 c
  startDom : ∀ c, s.startDom c = x.domain0 c
  shape : s.shapeLab = 0
  fresh : s.freshFree = []
  label : ∀ b c, s.cells b = some c → c.label = 0
  cells : ∀ b, (s.cells b).map (fun c => (c.size, c.gen, c.state)) = x.cellsAt n b
  live : ∀ b c, s.cells b = some c → c.state ≠ .freed → ∃ a o l k pu, a < n ∧ x.Created a b c.size c.gen o l k pu ∧
    (∀ k, a < k → k < n → ¬ x.Down k) ∧ ∀ f, f < n → ¬ x.Frees f b c.gen
  word : ∀ a b m g, x.Mine a b m g → x.Alive a b g n → ∀ l, b ≤ l → l < b + m → ∀ w v, x.Newest a l n w v →
    s.word l = v
  told : ∀ q m, newestReceived s 0 q = some m → x.Told n q (toMessage m)
  silent : ∀ q, newestReceived s 0 q = none → ∀ j m, j < n → x.event j = some (.recv 0 m) → m.qid = q →
    ∃ k, j < k ∧ k < n ∧ x.Down k
  tallied : Tallied x n s

/-- Only what `Meet` reads matters. -/
theorem Meet.congr (M : Meet x n s) (h1 : s'.started 0 = s.started 0) (h2 : s'.durRegion = s.durRegion)
    (h3 : s'.dom = s.dom) (h4 : s'.startDom = s.startDom) (h5 : s'.shapeLab = s.shapeLab)
    (h6 : s'.freshFree = s.freshFree) (h7 : s'.cells = s.cells) (h8 : s'.word = s.word)
    (h9 : s'.received = s.received) (h10 : s'.askedBy = s.askedBy) : Meet x n s' where
  started := h1.trans M.started
  dur := h2.trans M.dur
  dom := by rw [h3]; exact M.dom
  startDom := by rw [h4]; exact M.startDom
  shape := h5.trans M.shape
  fresh := h6.trans M.fresh
  label := by rw [h7]; exact M.label
  cells := by rw [h7]; exact M.cells
  live := by rw [h7]; exact M.live
  word := by rw [h8]; exact M.word
  told q m := by unfold newestReceived; rw [h9]; exact M.told q m
  silent q := by unfold newestReceived; rw [h9]; exact M.silent q
  tallied := M.tallied.congr h9 h10

/-- What event `n` is not, for the parts of `Meet` it keeps. -/
theorem Execution.Alive.back {a b g : Nat} (h : x.Alive a b g (n + 1)) (ha : a ≠ n) : x.Alive a b g n where
  lt := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h.lt) ha
  up k h1 h2 := h.up k h1 (Nat.lt_succ_of_lt h2)
  kept f h1 := h.kept f (Nat.lt_succ_of_lt h1)

theorem Execution.Newest.back {a l w v : Nat} (h : x.Newest a l (n + 1) w v) (ha : a < n)
    (hp : ∀ v', ¬ x.Puts n l v') : x.Newest a l n w v where
  is := h.is.imp (fun ⟨h1, h2, _⟩ => ⟨h1, h2, ha⟩) fun ⟨h1, h2, h3⟩ => ⟨h1, by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h4 | rfl
    · exact h4
    · exact absurd h3 (hp _), h3⟩
  last u v' h1 h2 := h.last u v' h1 (Nat.lt_succ_of_lt h2)

theorem Execution.Told.next {q : Nat} {m : Message} (h : x.Told n q m) (hd : ¬ x.Down n)
    (hr : ∀ m', x.event n = some (.recv 0 m') → m'.qid ≠ q) : x.Told (n + 1) q m := by
  obtain ⟨h1, j, h2, h3, h4, h5⟩ := h
  refine ⟨h1, j, Nat.lt_succ_of_lt h2, h3, fun k h6 h7 => ?_, fun j' m' h6 h7 h8 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
    · exact h4 k h6 h9
    · exact hd
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
    · exact h5 j' m' h6 h9 h8
    · exact hr m' h8

/-- An event no part of `Meet` depends on. -/
structure Execution.Idle (x : Execution) (n : Nat) : Prop where
  up : ¬ x.Down n
  mine : ∀ b m g, ¬ x.Mine n b m g
  puts : ∀ l v, ¬ x.Puts n l v
  frees : ∀ b g, ¬ x.Frees n b g
  told : ∀ m, x.event n ≠ some (.recv 0 m)
  asks : ∀ q, x.event n ≠ some (.ask 0 q)
  cells : ∀ cs b, Execution.cellsStep (x.event n) cs b = cs b

theorem Meet.idle (M : Meet x n s) (h : x.Idle n) : Meet x (n + 1) s where
  started := M.started
  dur := M.dur
  dom := M.dom
  startDom := M.startDom
  shape := M.shape
  fresh := M.fresh
  label := M.label
  cells b := (M.cells b).trans (h.cells _ b).symm
  live b c h1 h2 := by
    obtain ⟨a, o, l, k, pu, h3, h4, h5, h6⟩ := M.live b c h1 h2
    refine ⟨a, o, l, k, pu, Nat.lt_succ_of_lt h3, h4, fun k h7 h8 => ?_, fun f h7 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h8 with h9 | rfl
      · exact h5 k h7 h9
      · exact h.up
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
      · exact h6 f h9
      · exact h.frees _ _
  word a b m g h1 h2 l h3 h4 w v h5 := by
    have ha : a ≠ n := by rintro rfl; exact h.mine _ _ _ h1
    have h2 := h2.back ha
    exact M.word a b m g h1 h2 l h3 h4 w v (h5.back h2.lt (h.puts l))
  told q m h1 := (M.told q m h1).next h.up fun m' h2 => absurd h2 (h.told m')
  silent q h1 j m h2 h3 h4 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h5 | rfl
    · obtain ⟨k, h6, h7, h8⟩ := M.silent q h1 j m h5 h3 h4
      exact ⟨k, h6, Nat.lt_succ_of_lt h7, h8⟩
    · exact absurd h3 (h.told m)
  tallied := M.tallied.next h.up h.told h.asks rfl rfl

/-- A new cell overlaps no cell in use. -/
theorem Meet.vacant (S : Solo x hw) (ht : ∀ n, x.Tidy n) (M : Meet x n s) {b m g o l pu : Nat} {k : CellKind}
    (hc : x.Created n b m g o l k pu) {b' : Nat} {c : Cell} (h1 : s.cells b' = some c) (h2 : c.state ≠ .freed) :
    b' + c.size ≤ b ∨ b + m ≤ b' := by
  obtain ⟨a, o', l', k', pu', h3, h4, h5, h6⟩ := M.live b' c h1 h2
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨-, -, h⟩ := S.rt.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h4 hc (Nat.ne_of_lt h3) (by omega) (by omega)
  have ord := S.wf.hbForward
  rcases h with ⟨f, hf, h⟩ | ⟨f, hf, h⟩ | ⟨k, hk, h7, h8⟩ | ⟨k, hk, h7, h8⟩
  · exact h6 f (ord _ _ h) hf
  · obtain ⟨h', d, sh, he, rfl, rfl⟩ := S.frees hf
    obtain ⟨a', m', h9, h10, -⟩ := ht _ f (Nat.lt_succ_self f) _ _ _ he
    obtain ⟨_, h10⟩ := h10.created S
    cases S.same h10 hc
    exact absurd (Nat.lt_trans h9 (ord _ _ h)) (Nat.not_lt.mpr (Nat.le_of_lt h3))
  · exact h5 k (ord _ _ h7) (ord _ _ h8) hk
  · exact absurd (Nat.lt_trans (ord _ _ h7) (ord _ _ h8)) (Nat.not_lt.mpr (Nat.le_of_lt h3))

/-- A new cell of the program context or of an outside party. -/
theorem Meet.alloc (S : Solo x hw) (ht : ∀ n, x.Tidy n) (M : Meet x n s) {c b m g o pu d sh : Nat} {k : CellKind}
    {ly : Nat → Option (Nat × Nat)} (he : x.event n = some (.alloc c b m g o 0 k pu d ly sh)) {cell : Cell}
    (h1 : cell.size = m) (h2 : cell.gen = g) (h3 : cell.state = .live) (h4 : cell.label = 0)
    (e1 : s'.started 0 = s.started 0) (e2 : s'.durRegion = s.durRegion) (e3 : s'.dom = s.dom)
    (e4 : s'.startDom = s.startDom) (e5 : s'.shapeLab = 0) (e6 : s'.freshFree = [])
    (e7 : s'.cells = upd s.cells b (some cell)) (e8 : s'.word = fun l => if b ≤ l ∧ l < b + m then 0 else s.word l)
    (e9 : s'.received = s.received) (e10 : s'.askedBy = s.askedBy) : Meet x (n + 1) s' := by
  have hc : x.Created n b m g o 0 k pu := .inl ⟨_, _, _, _, he⟩
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  have hf : ∀ b g, ¬ x.Frees n b g := by rintro b g ⟨_, _, _, _, h, _⟩; cases he.symm.trans h
  have hp : ∀ l v, ¬ x.Puts n l v := by rintro l v ⟨_, _, _, h⟩; cases he.symm.trans h
  have hr : ∀ m, x.event n ≠ some (.recv 0 m) := fun m h => by cases he.symm.trans h
  refine ⟨e1.trans M.started, e2.trans M.dur, by rw [e3]; exact M.dom, by rw [e4]; exact M.startDom, e5, e6,
    fun b' c' h => ?_, fun b' => ?_, fun b' c' h h' => ?_, fun a b' m' g' h5 h6 l h7 h8 w v h9 => ?_, fun q m' h => ?_,
    fun q h j m' h5 h6 h7 => ?_, M.tallied.next hd hr (fun q h => by cases he.symm.trans h) e9 e10⟩
  · rw [e7] at h
    change (if b' = b then some cell else s.cells b') = some c' at h
    split at h
    · cases h; exact h4
    · exact M.label b' c' h
  · rw [e7, Execution.cellsAt, he]
    show (if b' = b then some cell else s.cells b').map _ = if b' = b then some (m, g,
    CellState.live) else x.cellsAt n b'
    split
    · rw [Option.map_some, h1, h2, h3]
    · exact M.cells b'
  · rw [e7] at h
    change (if b' = b then some cell else s.cells b') = some c' at h
    split at h
    · rename_i hb
      cases h
      subst hb
      rw [h1, h2]
      refine ⟨n, o, 0, k, pu, Nat.lt_succ_self n, hc, fun k h5 h6 => absurd h6 (Nat.not_lt.mpr h5), fun f h5 h6 => ?_⟩
      obtain ⟨h', d', sh', he', rfl, rfl⟩ := S.frees h6
      obtain ⟨a', m', h9, h10, -⟩ := ht _ f (Nat.lt_succ_self f) _ _ _ he'
      obtain ⟨_, h10⟩ := h10.created S
      cases S.same h10 hc
      exact absurd h5 (Nat.not_lt.mpr h9)
    · obtain ⟨a, o', l, k', pu', h5, h6, h7, h8⟩ := M.live b' c' h h'
      refine ⟨a, o', l, k', pu', Nat.lt_succ_of_lt h5, h6, fun k h9 h10 => ?_, fun f h9 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h10 with h11 | rfl
        · exact h7 k h9 h11
        · exact hd
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h9 with h11 | rfl
        · exact h8 f h11
        · exact hf _ _
  · rw [e8]
    show (if b ≤ l ∧ l < b + m then 0 else s.word l) = v
    by_cases ha : a = n
    · subst ha
      have hv : v = 0 := by
        rcases h9.is with ⟨-, h, -⟩ | ⟨h, h', -⟩
        · exact h
        · exact absurd h' (Nat.not_lt.mpr h)
      obtain ⟨o', h5⟩ := h5.created S
      rcases h5 with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases he.symm.trans h
      rw [if_pos ⟨h7, h8⟩, hv]
    · have h6' := h6.back ha
      rw [if_neg, M.word a b' m' g' h5 h6' l h7 h8 w v (h9.back h6'.lt (hp l))]
      rintro ⟨h10, h11⟩
      rcases S.apart (ht _) h5 h6 (Nat.lt_succ_self n) hc (Ne.symm ha) (by omega) (by omega) with
        ⟨f, h12, -, h13, -⟩ | ⟨k, h12, h13, -⟩
      · exact absurd (Nat.lt_trans h13 h12) (Nat.not_lt.mpr (Nat.le_of_lt h6'.lt))
      · exact absurd (Nat.lt_trans h12 h13) (Nat.not_lt.mpr (Nat.le_of_lt h6'.lt))
  · unfold newestReceived at h
    rw [e9] at h
    exact (M.told q m' h).next hd fun m' h2 => absurd h2 (hr m')
  · unfold newestReceived at h
    rw [e9] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h5 with h8 | rfl
    · obtain ⟨k, h9, h10, h11⟩ := M.silent q h j m' h8 h6 h7
      exact ⟨k, h9, Nat.lt_succ_of_lt h10, h11⟩
    · exact absurd h6 (hr m')

/-- A free by the program context. -/
theorem Meet.free (M : Meet x n s) {h : Handle} {d sh : Nat} (he : x.event n = some (.free 0 h d sh))
    (e1 : s'.started 0 = s.started 0) (e2 : s'.durRegion = s.durRegion) (e3 : s'.dom = s.dom)
    (e4 : s'.startDom = s.startDom) (e5 : s'.shapeLab = 0) (e6 : s'.freshFree = s.freshFree)
    (e7 : s'.cells = upd s.cells h.base ((s.cells h.base).map fun c => { c with state := .freed }))
    (e8 : s'.word = s.word) (e9 : s'.received = s.received) (e10 : s'.askedBy = s.askedBy) : Meet x (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  have hp : ∀ l v, ¬ x.Puts n l v := by rintro l v ⟨_, _, _, h⟩; cases he.symm.trans h
  have hr : ∀ m, x.event n ≠ some (.recv 0 m) := fun m h => by cases he.symm.trans h
  refine ⟨e1.trans M.started, e2.trans M.dur, by rw [e3]; exact M.dom, by rw [e4]; exact M.startDom, e5,
    e6.trans M.fresh, fun b' c' h1 => ?_, fun b' => ?_, fun b' c' h1 h' => ?_,
    fun a b' m' g' h5 h6 l h7 h8 w v h9 => ?_, fun q m' h1 => ?_, fun q h1 j m' h5 h6 h7 => ?_,
    M.tallied.next hd hr (fun q h => by cases he.symm.trans h) e9 e10⟩
  · rw [e7] at h1
    change (if b' = h.base then _ else s.cells b') = some c' at h1
    split at h1
    · cases hb : s.cells h.base with
      | none => rw [hb] at h1; cases h1
      | some c => rw [hb] at h1; cases h1; exact M.label _ c hb
    · exact M.label b' c' h1
  · rw [e7, Execution.cellsAt, he]
    show (if b' = h.base then _ else s.cells b').map _ = if b' = h.base then _ else x.cellsAt n b'
    split
    · rename_i hb
      subst hb
      rw [← M.cells]
      cases s.cells h.base <;> rfl
    · exact M.cells b'
  · rw [e7] at h1
    change (if b' = h.base then _ else s.cells b') = some c' at h1
    split at h1
    · cases hb : s.cells h.base with
      | none => rw [hb] at h1; cases h1
      | some c => rw [hb] at h1; cases h1; exact absurd rfl h'
    · rename_i hne
      obtain ⟨a, o', l, k', pu', h5, h6, h7, h8⟩ := M.live b' c' h1 h'
      refine ⟨a, o', l, k', pu', Nat.lt_succ_of_lt h5, h6, fun k h9 h10 => ?_, fun f h9 => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h10 with h11 | rfl
        · exact h7 k h9 h11
        · exact hd
      · rcases Nat.lt_succ_iff_lt_or_eq.mp h9 with h11 | rfl
        · exact h8 f h11
        · rintro ⟨_, h2, _, _, h3, h4, -⟩
          cases he.symm.trans h3
          exact hne h4.symm
  · have ha : a ≠ n := by
      rintro rfl
      obtain ⟨_, _, _, h5⟩ := h5
      cases he.symm.trans h5
    have h6' := h6.back ha
    rw [e8]
    exact M.word a b' m' g' h5 h6' l h7 h8 w v (h9.back h6'.lt (hp l))
  · unfold newestReceived at h1
    rw [e9] at h1
    exact (M.told q m' h1).next hd fun m' h2 => absurd h2 (hr m')
  · unfold newestReceived at h1
    rw [e9] at h1
    rcases Nat.lt_succ_iff_lt_or_eq.mp h5 with h8 | rfl
    · obtain ⟨k, h9, h10, h11⟩ := M.silent q h1 j m' h8 h6 h7
      exact ⟨k, h9, Nat.lt_succ_of_lt h10, h11⟩
    · exact absurd h6 (hr m')

end Gabbro.Core.Axiomatic
