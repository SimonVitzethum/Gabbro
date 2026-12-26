module

public import Core.Lang.M0a.Proofs.Image.Cast.Back.Turn
public import Core.Lang.M0a.Proofs.Image.Cast.OnA.Since

/-
  The rooms the threads of a program still have from the host (`Housed`): each is mapped, and any two lie apart, those
  of one thread and those of different ones, because the host maps nothing where something is mapped.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Kin Few howOf norm)

/-- The rooms the thread that told `g` still has from the host. -/
def Tale.rooms (g : Tale) : List (Nat × Nat) := g.due.rooms g.line.rooms

/-- The rooms of the running threads are mapped, and lie apart. -/
structure Housed (γ : Nat → Tale) (s : S.SState) : Prop where
  room : ∀ {k t}, s.threads k = some t → t.done = false → ∀ r ∈ (γ k).rooms, 0 < r.2 ∧ (8 * r.1, 8 * r.2) ∈ s.mapped ∧
    r.1 + r.2 ≤ mapWords
  off : ∀ {k t}, s.threads k = some t → t.done = false → (γ k).rooms.Pairwise Off
  across : ∀ {j k t u}, s.threads j = some u → u.done = false → s.threads k = some t → t.done = false → j ≠ k →
    ∀ r ∈ (γ j).rooms, ∀ q ∈ (γ k).rooms, Off r q

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {k n a : Nat} {o : How} {μ ν : Sight} {t t' : S.Thread} {g g' : Tale}

/-- What an instruction does to the rooms of its thread. -/
theorem Cast.Acts.rooms (ha : Z.Acts img Q μ ν o g g') :
    ((∀ r ∈ g'.rooms, r ∈ g.rooms) ∧ (g.rooms.Pairwise Off → g'.rooms.Pairwise Off) ∧
      (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall)) ∨
    (∃ b n, g'.rooms = (b, n) :: g.rooms ∧ Asks img μ none 2 (8 * n) ∧ ν.t.reg .rax = 8 * b ∧ 0 < n ∧ Maps b n ∧ o =
        .on ∧
      ∀ c ∈ g.rooms, Off (b, n) c) ∨
    ∃ b n, g.rooms = (b, n) :: g'.rooms ∧ Asks img μ none 10 (8 * b) ∧ μ.t.reg .rsi = 8 * n ∧ o = .on := by
  have less : g'.rooms = g.rooms → (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) →
      (∀ r ∈ g'.rooms, r ∈ g.rooms) ∧ (g.rooms.Pairwise Off → g'.rooms.Pairwise Off) ∧
        (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) := fun h h' => ⟨fun r => by rw [h]; exact id,
    fun h1 => by rw [h]; exact h1, h'⟩
  have num : ∀ {m n a}, Asks img μ m n a → n ≠ 10 → μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall :=
    fun h h' => .inl (h.num ▸ h')
  cases ha with
  | held h1 _ hu => exact .inl (less hu.rooms_eq (.inr h1.code))
  | @drop c J u v r b s h1 _ h2 hu =>
    have hp : ((b, s) :: v.rooms).Perm u.rooms := by
      rw [show v.rooms = u.rooms.erase (b, s) from hu.rooms_eq]
      exact (List.perm_cons_erase h2).symm
    exact .inl ⟨fun r hr => hp.subset hr, fun h => (hp.pairwise_iff Off.symm).mpr h, .inr h1.code⟩
  | given h1 | enter h1 | leave h1 | lent h1 => exact .inl (less rfl (.inr h1.code))
  | noted h1 _ hu hd => exact .inl (less (hu.keeps.2.2.trans (hd ▸ dueAt_rooms _ _).symm) (.inr h1.code))
  | @map c J u v b n h1 h2 hu h3 =>
    refine .inr (.inl ⟨b, n, hu.rooms_eq, h1, h3, h2, ?_, rfl, ?_⟩) <;> cases hu <;> assumption
  | noRoom h1 _ hu => exact .inl (less hu.rooms_eq (num h1 (by decide)))
  | @unmap c J u b n h1 h2 => exact .inr (.inr ⟨b, n, rfl, h1, h2, rfl⟩)
  | asked h1 => exact .inl (less rfl (num h1 (by decide)))
  | denied h1 _ hu => exact .inl (less hu.keeps.2.2.2 (num h1 (by decide)))
  | send h1 _ _ _ _ hu => exact .inl (less hu.rooms_eq (num h1 (by decide)))
  | look h1 _ hu | miss h1 _ hu => exact .inl (less hu.rooms_eq (num h1 (by decide)))
  | wait h1 hu | intr h1 hu => exact .inl (less hu.rooms_eq (num h1 (by decide)))
  | lock _ h1 | unlock _ h1 => exact .inl (less rfl (.inr h1.code))
  | started _ _ _ h1 | refused _ _ _ h1 | joined _ _ _ h1 => exact .inl (less rfl (num h1 (by decide)))
  | @exit c J u v d h1 _ _ _ hu =>
    exact .inl (less (congrArg d.rooms hu.rooms_eq) (num h1 (by decide)))

/-- What is mapped stays so but for a call that gives memory back. -/
theorem Stepped.keeps (H : Hosted img os hw) (h : Stepped img os hw s e s' k o t t')
    (h1 : t.reg .rax ≠ 10 ∨ img.code t.rip ≠ some .syscall) {x : Nat × Nat} (hx : x ∈ s.mapped) : x ∈ s'.mapped := by
  obtain ⟨h2, h3, h4, h5, _⟩ := h
  cases e with
  | call j nn args r ps =>
    cases (show ps = [] from h3)
    cases (congrArg Prod.fst (Option.some.inj h2) : j = k)
    obtain ⟨u, a1, a2, _⟩ := S.Ledger.step_code h4
    cases h5.symm.trans a1
    obtain ⟨u, a1, _, _, _, rfl, _⟩ := S.Ledger.step_call h4
    cases h5.symm.trans a1
    cases h6 : os.maps (t.reg .rax) t.args r with
    | some q =>
      rw [S.Ledger.call_added h6]
      exact .tail _ hx
    | none =>
      rw [S.Ledger.call_mapped h6 (.inl (H.unmaps_other (h1.resolve_right fun h => h a2) _))]
      exact hx
  | exec => cases h4; exact hx
  | miss => cases h4; exact hx
  | intr => cases h4; exact hx
  | _ => cases h2

theorem off_eight {b n : Nat} {q : Nat × Nat} (h : 8 * b + 8 * n ≤ 8 * q.1 ∨ 8 * q.1 + 8 * q.2 ≤ 8 * b) : Off (b, n) q
    := by
  rw [← Nat.mul_add, ← Nat.mul_add] at h
  exact h.imp (Nat.le_of_mul_le_mul_left · (Nat.succ_pos 7)) (Nat.le_of_mul_le_mul_left · (Nat.succ_pos 7))

theorem off_range_ne {b n : Nat} {q : Nat × Nat} (h : Off (b, n) q) (h0 : 0 < n) (h1 : 0 < q.2) :
    ((8 * q.1, 8 * q.2) : Nat × Nat) ≠ (8 * b, 8 * n) := fun he => by
  obtain ⟨c, m⟩ := q
  cases Nat.eq_of_mul_eq_mul_left (Nat.succ_pos 7) (congrArg Prod.fst he : 8 * c = 8 * b)
  exact h.elim (fun h => Nat.not_lt_of_le h (Nat.lt_add_of_pos_right h0))
    fun h => Nat.not_lt_of_le h (Nat.lt_add_of_pos_right h1)

theorem Tale.rooms_on {v : Mid} (h : Relation.ReflTransGen Hush g.line v) : Tale.rooms { g with line := v } = g.rooms :=
  congrArg g.due.rooms (hushes_rooms h)

theorem Cast.start_rooms (Z : Cast) (c : Nat) : (Z.start c).rooms = [] := by
  unfold Cast.start Tale.rooms Due.first
  split <;> rfl

/-- Thread `k` steps in the way `o`: its rooms are those it had or new ones, and the other running threads keep
    theirs. -/
structure Rehoused (γ γ' : Nat → Tale) (s s' : S.SState) (k : Nat) (o : How) : Prop where
  off : o ≠ .gone → (γ' k).rooms.Pairwise Off
  own : o ≠ .gone → ∀ r ∈ (γ' k).rooms, 0 < r.2 ∧ (8 * r.1, 8 * r.2) ∈ s'.mapped ∧ r.1 + r.2 ≤ mapWords ∧
    (r ∈ (γ k).rooms ∨ ∀ q : Nat × Nat, (8 * q.1, 8 * q.2) ∈ s.mapped → Off r q)
  stay : ∀ j u, j ≠ k → s.threads j = some u → u.done = false → ∀ r ∈ (γ j).rooms, (8 * r.1, 8 * r.2) ∈ s'.mapped

/-- **The rooms stay so where a thread steps.** -/
theorem Housed.turn (O : Z.Ok img os hw Q) (hf : Few s) (hap : S.Ledger.Apart os) (h : Housed γ s)
    (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') : Housed γ' s' := by
  have H := O.host
  have hreg : μ.t.reg = t.reg := by rw [T.sees]; rfl
  have hrip : μ.t.rip = t.rip := by rw [T.sees]; rfl
  have old := T.stepped.before
  -- the rooms of the thread that steps, and that those of the others stay
  have own : Rehoused γ γ' s s' k o := by
    have less : (∀ r ∈ (γ' k).rooms, r ∈ (γ k).rooms) → ((γ k).rooms.Pairwise Off → (γ' k).rooms.Pairwise Off) →
        (μ.t.reg .rax ≠ 10 ∨ img.code μ.t.rip ≠ some .syscall) → Rehoused γ γ' s s' k o := fun h1 h2 h3 => by
      rw [hreg, hrip] at h3
      refine ⟨fun _ => h2 (h.off old T.runs), fun _ r hr => ?_, fun j u hj hu hd r hr =>
        T.stepped.keeps H h3 (h.room hu hd r hr).2.1⟩
      obtain ⟨a1, a2, a3⟩ := h.room old T.runs r (h1 r hr)
      exact ⟨a1, T.stepped.keeps H h3 a2, a3, .inl (h1 r hr)⟩
    rcases T.tale with ⟨v, hv, ha⟩ | ⟨h1, _, h2⟩
    · rcases ha.rooms with ⟨h1, h2, h3⟩ | ⟨b, n, h1, h2, h3, h4, h5, rfl, h6⟩ | ⟨b, n, h1, h2, h3, rfl⟩
      · rw [Tale.rooms_on hv] at h1 h2
        exact less h1 h2 h3
      · rw [Tale.rooms_on hv] at h1 h6
        obtain ⟨r, rfl, b1, b2, b3, b4, b5, b6⟩ := h2.answer T.stepped T.sees (T.saw nofun)
        have hr : r = 8 * b := b1.symm.trans h3
        have hm : os.maps (t.reg .rax) t.args r = some (8 * b, 8 * n) := by
          rw [b3, ← hr]
          have h7 : t.args.getD 0 0 = 8 * n := b4
          rw [← h7]
          exact (H.maps_two t.args r).1 (by rw [h7, hr]; exact fits_maps.mpr h5)
        have h8 : s'.mapped = (8 * b, 8 * n) :: s.mapped := by rw [b5]; exact S.Ledger.call_added hm
        have h9 : ∀ q : Nat × Nat, (8 * q.1, 8 * q.2) ∈ s.mapped → Off (b, n) q := fun q hq => by
          rcases hap _ _ _ _ _ _ _ _ _ _ _ b6 (b3 ▸ hm) hq with h | h
          · cases (H.not_fixed (n := 2) (by decide)).symm.trans h
          · exact off_eight h
        refine ⟨fun _ => by rw [h1]; exact List.pairwise_cons.mpr ⟨h6, h.off old T.runs⟩, fun _ r hr => ?_,
          fun j u hj hu hd r hr => by rw [h8]; exact .tail _ (h.room hu hd r hr).2.1⟩
        rw [h1] at hr
        rw [h8]
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨h4, .head _, h5.2.2, .inr h9⟩
        · obtain ⟨a1, a2, a3⟩ := h.room old T.runs r hr
          exact ⟨a1, .tail _ a2, a3, .inl hr⟩
      · rw [Tale.rooms_on hv] at h1
        obtain ⟨r, rfl, _, _, b3, b4, b5, _⟩ := h2.answer T.stepped T.sees (T.saw nofun)
        have h0 := h.off old T.runs
        rw [h1] at h0
        obtain ⟨h5, h6⟩ := List.pairwise_cons.mp h0
        have h7 := (h.room old T.runs (b, n) (by rw [h1]; exact .head _)).1
        have hu : os.unmaps (t.reg .rax) t.args = some (8 * b, 8 * n) := by
          rw [b3, H.unmaps_ten]
          show some (t.reg .rdi, t.reg .rsi) = _
          rw [b4, ← hreg, h3]
        have keep : ∀ q : Nat × Nat, 0 < q.2 → Off (b, n) q → (8 * q.1, 8 * q.2) ∈ s.mapped → (8 * q.1, 8 * q.2) ∈
            s'.mapped :=
          fun q h8 h9 h10 => by
            rw [b5]
            exact S.Ledger.call_erased (H.maps_other (by rw [b3]; decide) (by rw [b3]; decide) _ _)
                hu h10 (off_range_ne h9
                h7 h8)
        refine ⟨fun _ => h6, fun _ r hr => ?_, fun j u hj hu hd r hr => ?_⟩
        · obtain ⟨a1, a2, a3⟩ := h.room old T.runs r (by rw [h1]; exact .tail _ hr)
          exact ⟨a1, keep r a1 (h5 r hr) a2, a3, .inl (by rw [h1]; exact .tail _ hr)⟩
        · obtain ⟨a1, a2, _⟩ := h.room hu hd r hr
          exact keep r a1 (h.across old T.runs hu hd (Ne.symm hj) (b, n) (by rw [h1]; exact .head _) r hr) a2
    · rw [h2] at less
      exact less (fun _ => id) id (.inr h1.1.2)
  obtain ⟨off, own, stay⟩ := own
  -- a new thread has no room
  have which : ∀ {j u}, s'.threads j = some u → u.done = false →
      (j = k ∧ o ≠ .gone) ∨ (j ≠ k ∧ s.threads j = some u ∧ γ' j = γ j) ∨ (γ' j).rooms = [] := fun {j u} h1 h2 => by
    by_cases hj : j = k
    · subst hj
      cases h1.symm.trans T.stepped.behind
      exact .inl ⟨rfl, fun ho => by cases h2.symm.trans (T.done.mpr ho)⟩
    · cases h3 : s.threads j with
      | some u' =>
        obtain ⟨h4, h5⟩ := T.others j hj u' h3
        cases h1.symm.trans h4
        exact .inr (.inl ⟨hj, rfl, h5⟩)
      | none =>
        obtain ⟨_, _, _, _, _, _, h4⟩ := T.born j u h3 h1
        rw [h4]
        exact .inr (.inr (Z.start_rooms _))
  -- the rooms of the thread that steps and those of another
  have apart : ∀ {j u}, o ≠ .gone → j ≠ k → s.threads j = some u → u.done = false → ∀ r ∈ (γ' k).rooms,
      ∀ q ∈ (γ j).rooms, Off r q := fun {j u} h1 h2 h3 h4 r hr q hq => by
    rcases (own h1 r hr).2.2.2 with h5 | h5
    · exact h.across old T.runs h3 h4 (Ne.symm h2) r h5 q hq
    · exact h5 q (h.room h3 h4 q hq).2.1
  refine ⟨fun {j u} h1 h2 r hr => ?_, fun {j u} h1 h2 => ?_, fun {j i t u} h1 h2 h3 h4 h5 r hr q hq => ?_⟩
  · rcases which h1 h2 with ⟨rfl, h3⟩ | ⟨h3, h4, h5⟩ | h3
    · exact let ⟨a1, a2, a3, _⟩ := own h3 r hr; ⟨a1, a2, a3⟩
    · rw [h5] at hr
      obtain ⟨a1, _, a3⟩ := h.room h4 h2 r hr
      exact ⟨a1, stay j u h3 h4 h2 r hr, a3⟩
    · rw [h3] at hr
      cases hr
  · rcases which h1 h2 with ⟨rfl, h3⟩ | ⟨h3, h4, h5⟩ | h3
    · exact off h3
    · rw [h5]
      exact h.off h4 h2
    · rw [h3]
      exact .nil
  · rcases which h1 h2 with ⟨rfl, a1⟩ | ⟨a1, a2, a3⟩ | a1 <;> rcases which h3 h4 with ⟨rfl, b1⟩ | ⟨b1, b2, b3⟩ | b1
    · exact absurd rfl h5
    · rw [b3] at hq
      exact apart a1 b1 b2 h4 r hr q hq
    · rw [b1] at hq
      cases hq
    · rw [a3] at hr
      exact (apart b1 a1 a2 h2 q hq r hr).symm
    · rw [a3] at hr
      rw [b3] at hq
      exact h.across a2 h2 b2 h4 h5 r hr q hq
    · rw [b1] at hq
      cases hq
    all_goals
      rw [a1] at hr
      cases hr

/-- What an event of no thread leaves of the machine. -/
theorem idle_step (hs : S.SStep img.code os hw s e s') (he : S.Ledger.Tame e) (h1 : howOf os e = none) (h2 : ∀ k a, e ≠
    .flush k a) :
    s'.mapped = s.mapped ∧ s'.stopping = s.stopping ∧ ∀ j, (s.threads j = none → s'.threads j = none) ∧
      ∀ u, s.threads j = some u → ∃ u', s'.threads j = some u' ∧ norm u' = norm u := by
  have upd : ∀ {k : Nat} {u u' : S.Thread} {z : S.SState}, s.threads k = some u →
      z.threads = (fun x => if x = k then some u' else s.threads x) → norm u' = norm u → ∀ j,
        (s.threads j = none → z.threads j = none) ∧ ∀ u, s.threads j = some u → ∃ u', z.threads j = some u' ∧
          norm u' = norm u := by
    intro k u u' z h1 h3 h4 j
    rw [h3]
    by_cases hj : j = k
    · subst hj
      exact ⟨fun h => (by cases h1.symm.trans h), fun v h => ⟨u', if_pos rfl, by cases h1.symm.trans h; exact h4⟩⟩
    · exact ⟨fun h => (if_neg hj).trans h, fun v h => ⟨v, (if_neg hj).trans h, rfl⟩⟩
  cases hs with
  | exec | call | miss | intr => cases h1
  | drain h3 => exact ⟨rfl, rfl, upd h3 rfl rfl⟩
  | wait h3 => exact ⟨rfl, rfl, upd h3 rfl rfl⟩
  | flush => exact absurd rfl (h2 _ _)
  | _ => first | exact he.elim | exact ⟨rfl, rfl, fun j => ⟨id, fun u h => ⟨u, h, rfl⟩⟩⟩

/-- The threads after an event of no thread are those before it. -/
theorem idle_back (h : ∀ j, (s.threads j = none → s'.threads j = none) ∧ ∀ u, s.threads j = some u → ∃ u',
    s'.threads j = some u' ∧ norm u' = norm u) {j : Nat} {u' : S.Thread} (h1 : s'.threads j = some u') :
    ∃ u, s.threads j = some u ∧ norm u' = norm u := by
  cases h2 : s.threads j with
  | none => cases ((h j).1 h2).symm.trans h1
  | some u =>
    obtain ⟨u₁, h3, h4⟩ := (h j).2 u h2
    cases h1.symm.trans h3
    exact ⟨u, rfl, h4⟩

theorem Housed.idle (h : Housed γ s) (h0 : s'.mapped = s.mapped) (h1 : ∀ {j u'}, s'.threads j = some u' →
    ∃ u, s.threads j = some u ∧ norm u' = norm u) : Housed γ s' := by
  have back : ∀ {j u'}, s'.threads j = some u' → u'.done = false → ∃ u, s.threads j = some u ∧ u.done = false :=
    fun h2 h3 => let ⟨u, h4, h5⟩ := h1 h2; ⟨u, h4, (congrArg S.Thread.done h5).symm.trans h3⟩
  refine ⟨fun h2 h3 r hr => ?_, fun h2 h3 => ?_, fun h2 h3 h4 h5 => ?_⟩
  · obtain ⟨u, h4, h5⟩ := back h2 h3
    rw [h0]
    exact h.room h4 h5 r hr
  · obtain ⟨u, h4, h5⟩ := back h2 h3
    exact h.off h4 h5
  · obtain ⟨u, h6, h7⟩ := back h2 h3
    obtain ⟨u', h8, h9⟩ := back h4 h5
    exact h.across h6 h7 h8 h9

/-- At a start no thread has a room. -/
theorem Housed.start (h : ∀ k, (γ k).rooms = []) : Housed γ s :=
  ⟨fun {k _} _ _ r hr => (by rw [h k] at hr; cases hr), fun {k _} _ _ => by rw [h k]; exact .nil,
    fun {j _ _ _} _ _ _ _ _ r hr => by rw [h j] at hr; cases hr⟩

end Gabbro.Core.Lang.M0a.OnS
