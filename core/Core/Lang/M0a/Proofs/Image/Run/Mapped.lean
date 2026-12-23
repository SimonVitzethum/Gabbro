module

public import Core.Lang.M0a.Proofs.Image.Run.Story

/-
  A machine on its way through the lines: one thread, whose memory is mapped, and which never touches any other.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {T : Mid → Due → Pt → Prop} {o u v : Mid} {d : Due} {t t' : S.Thread} {s s' : S.SState}
  {img : S.SImage} {os : S.Os} {hw : S.SHw} {mp : List (Nat × Nat)}

/-- The memory of the program is mapped: its rooms, and its private memory. -/
structure Mapped (I : Img) (u : Mid) (d : Due) (mp : List (Nat × Nat)) : Prop where
  rooms : ∀ c ∈ u.rooms, 0 < c.2 ∧ c.1 + c.2 ≤ mapWords ∧ (8 * c.1, 8 * c.2) ∈ mp ∧ (I.own ≠ 0 → c.1 ≠ ownWord)
  own : I.own ≠ 0 → ∃ n, 8 * I.own ≤ n ∧ (8 * ownWord, n) ∈ mp
  gone : ∀ b n, d = .gone b n → (I.own ≠ 0 → b ≠ ownWord) ∧ ∀ c ∈ u.rooms, c ≠ (b, n)

/-- What the lines do to the rooms. -/
theorem Mid.Step.rooms_eq {e : Option Deed} (h : u.Step e v) :
    v.rooms = match e with
      | some (.room b n) => (b, n) :: u.rooms
      | some (.drop b n) => u.rooms.erase (b, n)
      | _ => u.rooms := by
  cases h <;> rfl

theorem Mid.Step.source {e : Option Deed} (h : u.Step e v) : u.over = false := by
  cases h <;> rfl

theorem Quiet.rooms {e : Option Deed} (h : u.Step e v) (he : Quiet e) : v.rooms = u.rooms := by
  have h := h.rooms_eq
  cases e with
  | none => exact h
  | some e =>
    cases e with
    | ask | noRoom => exact h
    | _ => exact absurd he id

theorem quiets_rooms (h : Quiets u v) : v.rooms = u.rooms := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact (Quiet.rooms h.choose_spec.1 h.choose_spec.2).trans ih

theorem Mapped.same (h : Mapped I u d mp) (hr : v.rooms = u.rooms) : Mapped I v d mp :=
  ⟨hr ▸ h.rooms, h.own, fun b n hd => hr ▸ h.gone b n hd⟩

theorem Mapped.due (h : Mapped I u d mp) {d' : Due} (hd : ∀ b n, d' ≠ .gone b n) : Mapped I u d' mp :=
  ⟨h.rooms, h.own, fun b n h => absurd h (hd b n)⟩

theorem mapWords_bytes : 8 * mapWords = 2 ^ 47 := rfl

/-- What the program reaches is there. -/
theorem Mapped.reaches (h : Mapped I u d s.mapped) (hf : I.own ≤ 2 ^ 28) {a : Nat} (ha : Reaches I u d a) :
    ¬ S.badAddr s a := by
  obtain ⟨_, l, rfl, c, hc, h1, h2⟩ := ha
  have key : ∀ b n : Nat, (8 * b, n) ∈ s.mapped → b ≤ l → 8 * l + 8 ≤ 8 * b + n → l < mapWords →
      ¬ S.badAddr s (8 * l) := by
    intro b n hm hb hn hl hbad
    rcases hbad with hbad | hbad
    · refine hbad (.inl ?_)
      rw [← mapWords_bytes]
      exact (Nat.mul_lt_mul_left (Nat.succ_pos 7)).mpr hl
    · exact hbad ⟨_, _, hm, Nat.mul_le_mul_left 8 hb, hn⟩
  have up : ∀ {b n : Nat}, l < b + n → 8 * l + 8 ≤ 8 * b + 8 * n := fun {b n} h => by
    rw [← Nat.mul_add, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left 8 h
  rcases List.mem_cons.mp hc with rfl | hc
  · have h0 : I.own ≠ 0 := fun h0 => by
      have h2 : l < ownWord + I.own := h2
      rw [h0] at h2
      exact absurd h1 (Nat.not_le_of_lt h2)
    obtain ⟨n, h3, h4⟩ := h.own h0
    have h2 : l < ownWord + I.own := h2
    refine key ownWord n h4 h1 (Nat.le_trans (up h2) (Nat.add_le_add_left h3 _))
      (Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.add_le_add_left hf ownWord)
      (Nat.le_of_ble_eq_true rfl)))
  · obtain ⟨_, h3, h4, _⟩ := h.rooms c hc
    exact key c.1 _ h4 h1 (up h2) (Nat.lt_of_lt_of_le h2 h3)

/-- A machine whose thread is at `u`, or on its way there. -/
structure Alive (I : Img) (T : Mid → Due → Pt → Prop) (u : Mid) (d : Due) (t : S.Thread) (s : S.SState) : Prop where
  only : s.threads = fun j => if j = 0 then some t else none
  entry : t.entry = 0
  awake : t.blocked = true → I.waits
  still : s.stopping = []
  small : ∀ g, t.reg g < 2 ^ 64
  kept : Mapped I u d s.mapped
  on : t.done = false → Leads I T u d (ptOf t s)
  over : t.done = true → u.over = true
  last : t.done = true → ∀ b n, d ≠ .room b n

theorem Alive.zero (h : Alive I T u d t s) : s.threads 0 = some t := by rw [h.only]; rfl

theorem Alive.unique (h : Alive I T u d t s) {k : Nat} {t₁ : S.Thread} (hk : s.threads k = some t₁) :
    k = 0 ∧ t₁ = t := by
  rw [h.only] at hk
  replace hk : (if k = 0 then some t else none) = some t₁ := hk
  by_cases h0 : k = 0
  · subst h0
    exact ⟨rfl, (Option.some.inj hk).symm⟩
  · rw [if_neg h0] at hk
    cases hk

/-- A step that leaves the thread, its memory and what is mapped alone. -/
theorem Alive.idle (h : Alive I T u d t s) (h1 : s'.threads = s.threads) (h2 : s'.mem = s.mem)
    (h3 : s'.mapped = s.mapped) (h4 : s'.stopping = s.stopping) : Alive I T u d t s' :=
  ⟨h1.trans h.only, h.entry, h.awake, h4.trans h.still, h.small, by rw [h3]; exact h.kept,
    fun hd => by rw [ptOf, h2, h3]; exact h.on hd, h.over, h.last⟩

/-- An instruction. -/
theorem Alive.exec (h : Alive I T u d t s) (hf : hw.freeTold = fun _ _ => false) (hd : t.done = false) {n : Nat}
    {i : S.SInstr} {m' : S.Bytes} (he : S.Exec hw n s.mem t i t' m') (hi : simple i = true)
    (h1 : s'.threads = fun j => if j = 0 then some t' else s.threads j) (h2 : s'.mem = m') (h3 : s'.mapped = s.mapped)
    (h4 : s'.stopping = s.stopping) {v : Mid} {d' : Due} (hk : Mapped I v d' s.mapped)
    (hl : ∀ fr, Leads I T v d' ((ptOf t s).after fr i)) : Alive I T v d' t' s' := by
  obtain ⟨e1, e2, e3, e4, fr, e5⟩ := exec_pt (mp := s.mapped) hf he hi
  have hp : ptOf t' s' = (ptOf t s).after fr i := by rw [ptOf, h2, h3, e1]; exact e5
  refine ⟨h1.trans (funext fun j => ?_), e4.trans h.entry, fun hb => h.awake (e3 ▸ hb), h4.trans h.still, ?_,
    by rw [h3]; exact hk, fun _ => by rw [hp]; exact hl fr, fun h => ?_, fun h => ?_⟩
  · rw [h.only]
    show (if j = 0 then some t' else if j = 0 then some t else none) = if j = 0 then some t' else none
    by_cases h0 : j = 0
    · rw [if_pos h0, if_pos h0]
    · rw [if_neg h0, if_neg h0, if_neg h0]
  · have : t'.reg = ((ptOf t s).after fr i).reg := congrArg Pt.reg hp
    rw [this]
    exact after_small h.small fr i
  all_goals
    rw [e2, hd] at h
    cases h

/-- The memory that a start of the machine finds. -/
theorem fresh_start {n : Nat} {r : S.GReg → Nat} {f : S.Flags} (hm : ∀ x, s.mem x = 0)
    (ho : n ≠ 0 → ∃ m, 8 * n ≤ m ∧ (8 * ownWord, m) ∈ s.mapped) : Fresh n (ptOf (S.Thread.start r f) s) := by
  refine ⟨rfl, fun l _ => ?_, ho⟩
  have h : s.mem = S.zeroed s.mem (8 * l) (8 * 1) := funext fun x => by
    rw [S.zeroed]
    split
    · exact hm x
    · rfl
  show S.wordOf s.mem l = 0
  rw [h]
  exact S.wordOf_zeroed ⟨Nat.le_refl l, Nat.lt_succ_self l⟩

/-- What is known of the lines: how they begin, and that they go on. -/
structure Runs (I : Img) (T : Mid → Due → Pt → Prop) (o : Mid) (d₀ : Due) : Prop where
  first : ∀ p, Fresh I.own p → Leads I T o d₀ p
  on : ∀ u d p, Leads I T u d p → Moving I T u d p
  over : ∀ u d p, T u d p → u.over = false
  empty : o.rooms = []
  plain : ∀ b n, d₀ ≠ .room b n ∧ d₀ ≠ .gone b n

theorem Alive.first {d₀ : Due} (R : Runs I T o d₀) (H : Host I img os hw) {r : S.GReg → Nat} {f : S.Flags}
    (h1 : s.threads = fun j => if j = 0 then some (S.Thread.start r f) else none) (hm : ∀ x, s.mem x = 0)
    (h2 : s.mapped = os.loaded) (h3 : s.stopping = []) : Alive I T o d₀ (S.Thread.start r f) s := by
  refine ⟨h1, rfl, nofun, h3, fun g => word_lt _, ⟨?_, by rw [h2]; exact H.own, fun b n h => absurd h (R.plain b n).2⟩,
    fun _ => R.first _ (fresh_start hm (by rw [h2]; exact H.own)), nofun, nofun⟩
  rw [R.empty]
  exact nofun

end Gabbro.Core.Lang.M0a.OnS
