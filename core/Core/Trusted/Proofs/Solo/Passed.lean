module

public import Core.Trusted.Proofs.Solo.Meet
public import Core.Trusted.Proofs.Solo.Heap

/-
  A state of A follows a store, an answer, a crash and the events of the outside of a solo execution of B, and what the
  program context reads there is the word of A.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {x : Execution} {hw : Hw} {n : Nat} {s s' : State}

/-- An event that creates and frees no cell. -/
theorem Meet.pass (M : Meet x n s) (hd : ¬ x.Down n) (hf : ∀ b g, ¬ x.Frees n b g)
    (hc : ∀ cs b, Execution.cellsStep (x.event n) cs b = cs b) (e1 : s'.started 0 = s.started 0)
    (e2 : s'.durRegion = s.durRegion) (e3 : s'.dom = s.dom) (e4 : s'.startDom = s.startDom)
    (e5 : s'.shapeLab = s.shapeLab) (e6 : s'.freshFree = []) (e7 : s'.cells = s.cells)
    (W : ∀ a b m g, x.Mine a b m g → x.Alive a b g (n + 1) → ∀ l, b ≤ l → l < b + m → ∀ w v,
      x.Newest a l (n + 1) w v → s'.word l = v)
    (T : ∀ q m, newestReceived s' 0 q = some m → x.Told (n + 1) q (toMessage m))
    (L : ∀ q, newestReceived s' 0 q = none → ∀ j m, j < n + 1 → x.event j = some (.recv 0 m) → m.qid = q →
      ∃ k, j < k ∧ k < n + 1 ∧ x.Down k) (C : Tallied x (n + 1) s') : Meet x (n + 1) s' where
  started := e1.trans M.started
  dur := e2.trans M.dur
  dom := by rw [e3]; exact M.dom
  startDom := by rw [e4]; exact M.startDom
  shape := e5.trans M.shape
  fresh := e6
  label := by rw [e7]; exact M.label
  cells b := by rw [e7]; exact (M.cells b).trans (hc _ b).symm
  live b c h1 h2 := by
    rw [e7] at h1
    obtain ⟨a, o, l, k, pu, h3, h4, h5, h6⟩ := M.live b c h1 h2
    refine ⟨a, o, l, k, pu, Nat.lt_succ_of_lt h3, h4, fun k h7 h8 => ?_, fun f h7 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h8 with h9 | rfl
      · exact h5 k h7 h9
      · exact hd
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
      · exact h6 f h9
      · exact hf _ _
  word := W
  told := T
  silent := L
  tallied := C

theorem Meet.told_next (M : Meet x n s) (hd : ¬ x.Down n) (hr : ∀ m, x.event n ≠ some (.recv 0 m))
    (e : s'.received = s.received) : (∀ q m, newestReceived s' 0 q = some m → x.Told (n + 1) q (toMessage m)) ∧
    ∀ q, newestReceived s' 0 q = none → ∀ j m, j < n + 1 → x.event j = some (.recv 0 m) → m.qid = q →
      ∃ k, j < k ∧ k < n + 1 ∧ x.Down k := by
  refine ⟨fun q m h => ?_, fun q h j m h2 h3 h4 => ?_⟩
  · unfold newestReceived at h
    rw [e] at h
    exact (M.told q m h).next hd fun m' h2 => absurd h2 (hr m')
  · unfold newestReceived at h
    rw [e] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h5 | rfl
    · obtain ⟨k, h6, h7, h8⟩ := M.silent q h j m h5 h3 h4
      exact ⟨k, h6, Nat.lt_succ_of_lt h7, h8⟩
    · exact absurd h3 (hr m)

/-- A store of the program context. -/
theorem Meet.store (M : Meet x n s) {h : Handle} {l v lb d : Nat}
    (he : x.event n = some (.access h ⟨0, .write, l, .na, v, none, 1, 0, lb, {}, none, none⟩ none d))
    (e1 : s'.started 0 = s.started 0) (e2 : s'.durRegion = s.durRegion) (e3 : s'.dom = s.dom)
    (e4 : s'.startDom = s.startDom) (e5 : s'.shapeLab = s.shapeLab) (e6 : s'.freshFree = []) (e7 : s'.cells = s.cells)
    (e8 : s'.word = upd s.word l v) (e9 : s'.received = s.received) (e10 : s'.askedBy = s.askedBy) :
    Meet x (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  have ht := M.told_next hd (fun m h => by cases he.symm.trans h) e9
  refine M.pass hd (fun b g ⟨_, _, _, _, h, _⟩ => by cases he.symm.trans h) (fun cs b => by rw [he]; rfl) e1 e2 e3 e4 e5
    e6 e7 (fun a b m g h1 h2 l' h3 h4 w v' h5 => ?_) ht.1 ht.2
    (M.tallied.next hd (fun m h => by cases he.symm.trans h) (fun q h => by cases he.symm.trans h) e9 e10)
  have ha : a ≠ n := by
    rintro rfl
    obtain ⟨_, _, _, h1⟩ := h1
    cases he.symm.trans h1
  have h2 := h2.back ha
  rw [e8]
  show (if l' = l then v else s.word l') = v'
  split
  · rename_i hl
    subst hl
    have hp : x.Puts n l' v := ⟨_, _, _, he⟩
    rcases h5.is with ⟨rfl, -, -⟩ | ⟨h6, h7, h8⟩
    · exact absurd hp (h5.last n v h2.lt (Nat.lt_succ_self n))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | rfl
      · exact absurd hp (h5.last n v h9 (Nat.lt_succ_self n))
      · obtain ⟨_, _, _, h8⟩ := h8
        cases he.symm.trans h8
        rfl
  · rename_i hl
    refine M.word a b m g h1 h2 l' h3 h4 w v' (h5.back h2.lt fun v'' => ?_)
    rintro ⟨_, _, _, h6⟩
    cases he.symm.trans h6
    exact hl rfl

/-- The program context asks. -/
theorem Meet.ask (S : Solo x hw) (M : Meet x n s) {q : Nat} (he : x.event n = some (.ask 0 q))
    (e1 : s'.started 0 = s.started 0) (e2 : s'.durRegion = s.durRegion) (e3 : s'.dom = s.dom)
    (e4 : s'.startDom = s.startDom) (e5 : s'.shapeLab = s.shapeLab) (e6 : s'.freshFree = []) (e7 : s'.cells = s.cells)
    (e8 : s'.word = s.word) (e9 : s'.received = s.received) (e10 : s'.askedBy = s.askedBy ++ [(0, q)]) :
    Meet x (n + 1) s' := by
  have hd : ¬ x.Down n := S.not_down he rfl
  have ht := M.told_next hd (fun m h => by cases he.symm.trans h) e9
  refine M.pass hd (fun b g ⟨_, _, _, _, h, _⟩ => by cases he.symm.trans h) (fun cs b => by rw [he]; rfl) e1 e2 e3 e4 e5
    e6 e7 (fun a b m g h1 h2 l' h3 h4 w v' h5 => ?_) ht.1 ht.2 (M.tallied.ask he e9 e10)
  have ha : a ≠ n := by
    rintro rfl
    obtain ⟨_, _, _, h1⟩ := h1
    cases he.symm.trans h1
  have h2 := h2.back ha
  rw [e8]
  refine M.word a b m g h1 h2 l' h3 h4 w v' (h5.back h2.lt fun v'' => ?_)
  rintro ⟨_, _, _, h6⟩
  cases he.symm.trans h6

/-- An answer reaches the program context. -/
theorem Meet.recv (M : Meet x n s) {m : Msg} (he : x.event n = some (.recv 0 (toMessage m)))
    (e1 : s'.started 0 = s.started 0) (e2 : s'.durRegion = s.durRegion) (e3 : s'.dom = s.dom)
    (e4 : s'.startDom = s.startDom) (e5 : s'.shapeLab = s.shapeLab) (e6 : s'.freshFree = []) (e7 : s'.cells = s.cells)
    (e8 : s'.word = s.word) (e9 : s'.received = s.received ++ [(0, m)])
    (e10 : s'.askedBy = s.askedBy) : Meet x (n + 1) s' := by
  have hd : ¬ x.Down n := by rintro (h | h) <;> cases he.symm.trans h
  have hN : ∀ q, newestReceived s' 0 q = if m.qid = q then some m else newestReceived s 0 q := fun q => by
    unfold newestReceived
    rw [e9, List.filter_append]
    by_cases hq : m.qid = q
    · subst hq
      rw [if_pos rfl, List.filter_cons_of_pos (by exact decide_eq_true ⟨rfl, rfl⟩), List.getLast?_append]
      rfl
    · have h' : ¬ decide ((0, m).1 = 0 ∧ (0, m).2.qid = q) = true := by
        rw [decide_eq_true_eq]
        exact fun h => hq h.2
      rw [if_neg hq, List.filter_cons_of_neg (p := fun p : Ctx × Msg => decide (p.1 = 0 ∧ p.2.qid = q)) h',
        List.filter_nil, List.append_nil]
  refine M.pass hd (fun b g ⟨_, _, _, _, h, _⟩ => by cases he.symm.trans h) (fun cs b => by rw [he]; rfl) e1 e2 e3 e4 e5
    e6 e7 (fun a b m' g h1 h2 l' h3 h4 w v' h5 => ?_) (fun q m' h => ?_) (fun q h j m' h2 h3 h4 => ?_)
    (M.tallied.recv he rfl e9 e10)
  · have ha : a ≠ n := by
      rintro rfl
      obtain ⟨_, _, _, h1⟩ := h1
      cases he.symm.trans h1
    have h2 := h2.back ha
    rw [e8]
    refine M.word a b m' g h1 h2 l' h3 h4 w v' (h5.back h2.lt fun v'' => ?_)
    rintro ⟨_, _, _, h6⟩
    cases he.symm.trans h6
  · rw [hN] at h
    split at h
    · rename_i hq
      cases h
      exact ⟨hq, n, Nat.lt_succ_self n, he, fun k h5 h6 => absurd h6 (Nat.not_lt.mpr h5),
        fun j' m' h5 h6 => absurd h6 (Nat.not_lt.mpr h5)⟩
    · rename_i hq
      refine (M.told q m' h).next hd fun m'' h2 => ?_
      cases he.symm.trans h2
      exact hq
  · rw [hN] at h
    split at h
    · cases h
    · rename_i hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h5 | rfl
      · obtain ⟨k, h6, h7, h8⟩ := M.silent q h j m' h5 h3 h4
        exact ⟨k, h6, Nat.lt_succ_of_lt h7, h8⟩
      · cases he.symm.trans h3
        exact absurd h4 hq

/-- A crash. -/
theorem Meet.crash (M : Meet x n s) (he : x.event n = some .crash) : Meet x (n + 1) (Step.crash.apply s) where
  started := rfl
  dur := M.dur
  dom := M.startDom
  startDom := M.startDom
  shape := M.shape
  fresh := rfl
  label b c h := by
    change (s.cells b).map _ = some c at h
    cases hb : s.cells b with
    | none => rw [hb] at h; cases h
    | some c' => rw [hb] at h; cases h; exact M.label b c' hb
  cells b := by
    rw [Execution.cellsAt, he]
    show ((s.cells b).map _).map _ = (x.cellsAt n b).map _
    rw [← M.cells]
    cases s.cells b <;> rfl
  live b c h h' := by
    change (s.cells b).map _ = some c at h
    cases hb : s.cells b with
    | none => rw [hb] at h; cases h
    | some c' => rw [hb] at h; cases h; exact absurd rfl h'
  word a b m g h1 h2 := by
    refine absurd (.inl he) (h2.up n (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h2.lt) ?_) (Nat.lt_succ_self n))
    rintro rfl
    obtain ⟨_, _, _, h1⟩ := h1
    cases he.symm.trans h1
  told q m h := by cases h
  silent q h j m h1 h2 h3 := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h4 | rfl
    · exact ⟨n, h4, Nat.lt_succ_self n, .inl he⟩
    · cases he.symm.trans h2
  tallied := .crash (.inl he) rfl rfl

/-- Every word of a cell has a last value. -/
theorem Execution.Newest.exists (x : Execution) {a l : Nat} : ∀ {N : Nat}, a < N → ∃ w v, x.Newest a l N w v := by
  intro N
  induction N with
  | zero => exact fun h => absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro h
    by_cases hp : ∃ v, x.Puts N l v ∧ a < N
    · obtain ⟨v, hp, ha⟩ := hp
      exact ⟨N, v, .inr ⟨ha, Nat.lt_succ_self N, hp⟩, fun u v' h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp h with ha | rfl
      · obtain ⟨w, v, hn⟩ := ih ha
        refine ⟨w, v, hn.mono (Nat.le_succ N) fun k h1 h2 v' h3 => ?_⟩
        cases Nat.le_antisymm h1 (Nat.le_of_lt_succ h2)
        exact hp ⟨v', h3, ha⟩
      · exact ⟨a, 0, .inl ⟨rfl, rfl, Nat.lt_succ_self a⟩, fun u v' h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

/-- What a load of the program context returns is the word of A. -/
theorem Meet.reads (S : Solo x hw) (ht : x.Tidy n) (M : Meet x n s) {a b m g : Nat} {h : Handle} {e : Event} {d : Nat}
    (hm : x.Mine a b m g) (ha : x.Alive a b g n) (h1 : b ≤ e.loc) (h2 : e.loc < b + m)
    (hj : x.event n = some (.access h e none d)) (hk : e.kind = .read) (hp : e.part = {}) (hc : e.ctx = 0)
    (hv : ReadValue x e.loc e.rf e.value) (hr : ∀ i, e.rf = some i → i < n) : e.value = s.word e.loc := by
  obtain ⟨w, v, hn⟩ := Execution.Newest.exists x (l := e.loc) ha.lt
  rw [(S.reads ht hm ha h1 h2 hn hj hk hp hc rfl hv hr).1, M.word a b m g hm ha _ h1 h2 w v hn]

/-- The start. -/
theorem Meet.empty (x : Execution) : Meet x 0 (State.empty x.domain0 none) where
  started := rfl
  dur := rfl
  dom _ := rfl
  startDom _ := rfl
  shape := rfl
  fresh := rfl
  label _ _ h := by cases h
  cells _ := rfl
  live _ _ h := by cases h
  word _ _ _ _ _ h := absurd h.lt (Nat.not_lt_zero _)
  told _ _ h := by cases h
  silent _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  tallied := .empty rfl rfl

/-- An event of the outside that is no allocation and no crash changes nothing `Meet` says. -/
theorem Meet.beside (S : Solo x hw) (M : Meet x n s) {e : Ev} (he : x.event n = some e) (ho : ¬ e.Of 0)
    (ha : ∀ c b m g o l k pu d ly sh, e ≠ .alloc c b m g o l k pu d ly sh) : Meet x (n + 1) s := by
  have K := Execution.Still.of_other he ho
  refine M.idle ⟨K.up, K.mine, K.puts, fun b g h => ?_, fun m h => ?_, fun q h => ?_, fun cs b => ?_⟩
  · obtain ⟨_, _, _, h, -⟩ := S.frees h
    exact K.free _ _ _ h
  · cases he.symm.trans h
    exact ho (.inl ⟨rfl, rfl⟩)
  · cases he.symm.trans h
    exact ho (.inl ⟨rfl, rfl⟩)
  · rw [he]
    rcases S.ev _ _ he with h | h | h
    · exact (ho (.inl (by cases h <;> exact ⟨rfl, rfl⟩))).elim
    · cases h <;> first | rfl | exact (ha _ _ _ _ _ _ _ _ _ _ _ rfl).elim
    · cases h <;> first | rfl | exact (ho (.inr (.inl rfl))).elim

/-- The program context stays in the domain it starts in. -/
theorem Solo.domain (S : Solo x hw) {i d : Nat} (h : x.DomainAt 0 i d) : d = x.domain0 0 := by
  have none_ : ∀ {j e}, x.event j = some e → (∀ c d sh, e ≠ .switchDomain c d sh) ∧ ∀ c c' d, e ≠ .spawn c c' d :=
    fun he => by
      rcases S.ev _ _ he with h | h | h <;> cases h <;>
        exact ⟨fun _ _ _ h => (by cases h), fun _ _ _ h => (by cases h)⟩
  rcases h with ⟨s, shp, -, h, -⟩ | ⟨-, ⟨s, c, h, -⟩ | ⟨-, h⟩⟩
  · exact ((none_ h).1 _ _ _ rfl).elim
  · exact ((none_ h).2 _ _ _ rfl).elim
  · exact h.symm

end Gabbro.Core.Axiomatic
