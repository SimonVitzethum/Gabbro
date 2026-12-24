module
public import Core.Trusted.Proofs.Solo.Next.Carried
public import Core.Trusted.Proofs.Memory.Order.Parts

/-
  A solo execution with one more event of the program context keeps the guarantees of the runtime (`Solo.runtime`), if
  what the event reads is the last update of its word (`Execution.Takes`).
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- What the event `e` accesses after `x`: it writes, or it reads the last update of its word, made since the last
    crash. -/
def Execution.Takes (x : Execution) (e : Ev) : Prop :=
  ∀ h ev a d, e = .access h ev a d → (ev.order = .na ∧ ev.part = {} ∧ ev.base = none) ∧ ((ev.kind = .write ∧ ev.rf =
      none) ∨ (ev.kind = .read ∧
    ∃ w, ev.rf = some w ∧ w < x.size ∧ (∀ k, w < k → k < x.size → ¬ x.Down k) ∧
      (∀ u, u < x.size → x.Updates u ev.loc → ¬ Hb x w u) ∧
      ((∃ h' e' a' d', x.event w = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = ev.loc ∧
        ev.value = e'.value) ∨ (x.Zeroes w ev.loc ∧ ev.value = 0))))

/-- An event that comes neither from a lock nor from a device, and that no other context waits for. -/
def Ev.Solitary : Ev → Prop
  | .lockAcquire .. | .lockWait .. | .lockRelease .. | .join .. | .drainDev .. | .drainDevTo .. | .fault .. |
    .resetDev .. | .allocFresh .. | .undWrite .. | .devWrite .. => False
  | .access _ e _ _ => e.order ≠ .sc ∧ e.kind ≠ .rmw ∧ e.part = {} ∧ e.base = none
  | _ => True

section
variable {x : Execution} {hw : Hw} {e : Ev} (S : Solo x hw)
include S

theorem Solo.solitary (k : Nat) (d : Ev) (h : x.event k = some d) : d.Solitary := by
  rcases S.ev _ _ h with h' | h' | h' <;> cases h' <;> first
    | trivial
    | exact ⟨fun h => (by cases h), fun h => (by cases h), rfl, rfl⟩
    | (rename_i h1 h2 _ _ _ _ _ _ h3 h4 _
       exact ⟨fun h => (by cases h2.symm.trans h), fun h => (by rcases h1 with h1 | h1 <;> cases h1.symm.trans h),
         h3, h4⟩)

/-- Where a read of a solo execution takes its value from. -/
theorem Solo.source {j i : Nat} {h : Handle} {ev : Event} {a : Option Nat} {d : Nat}
    (hj : x.event j = some (.access h ev a d)) (hi : ev.rf = some i) :
    (i < j ∧ ¬ Hb x j i) ∧ ((∃ h' e' a' d', x.event i = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧
      e'.loc = ev.loc ∧ e'.part.meets ev.part = true ∧ (ev.kind = .read → ev.value = ev.part.keep e'.value)) ∨
      (x.Zeroes i ev.loc ∧ (ev.kind = .read → ev.value = 0))) := by
  rcases S.rt.readsFrom _ _ _ _ _ _ hj hi with ⟨h', e', a', d', h1, h2, h3, hm, h4, h5, h6⟩ | ⟨h1, h4, h5, h6⟩ |
    ⟨v, h1, h4, h5, h6⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ |
    ⟨⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩, -⟩
  · exact ⟨⟨h4, h5⟩, .inl ⟨h', e', a', d', h1, h2, h3, hm, h6⟩⟩
  · exact ⟨⟨h4, h5⟩, .inr ⟨h1, h6⟩⟩
  · exact (S.solitary _ _ h1).elim
  · exact (S.solitary _ _ h1).elim
  · exact (S.solitary _ _ h1).elim
  · exact (S.solitary _ _ h1).elim
  · exact (S.solitary _ _ h1).elim

variable (hh : x.handoff = canonicalHandoff x.event) (ha : e.Adds) (ht : x.Takes e)
include hh ha

/-- A crash between two events of the shorter execution is one of the longer. -/
theorem Solo.between {a b : Nat} (hb : b < x.size) (h : x.CrashBetween a b) : (x.snoc 0 e).CrashBetween a b :=
  (S.twin hh ha).crashBetween hb h

include ht

theorem Solo.solitary_snoc (k : Nat) (d : Ev) (h : (x.snoc 0 e).event k = some d) : d.Solitary := by
  rcases snoc_cases S.wf h with ⟨_, h⟩ | ⟨_, rfl⟩
  · exact S.solitary _ _ h
  · cases d <;> first
      | trivial
      | exact ha.elim
      | (obtain ⟨⟨h1, h3⟩, h2⟩ := ht _ _ _ _ rfl
         exact ⟨fun h => (by cases h1.symm.trans h), fun h => (by
          rcases h2 with ⟨h2, -⟩ | ⟨h2, -⟩ <;> cases h2.symm.trans h), h3⟩)

theorem Solo.runtime : Runtime (x.snoc 0 e) := by
  have T := S.twin hh ha
  have sol := S.solitary_snoc hh ha ht
  have wz := T.wy
  have new : ∀ {a b s g o l k p}, (x.snoc 0 e).Created a b s g o l k p → a < x.size ∧ x.Created a b s g o l k p :=
    fun h => ⟨T.cy _ _ _ _ _ _ _ _ h, T.symm.created (T.cy _ _ _ _ _ _ _ _ h) h⟩
  have frees : ∀ {f b g}, x.Frees f b g → (x.snoc 0 e).Frees f b g := fun ⟨c, h, d, s, h1, h2⟩ =>
    ⟨c, h, d, s, T.old (S.wf.lt h1) h1, h2⟩
  have last : ∀ {h ev a d}, e = .access h ev a d → ∀ {w}, ev.rf = some w → ev.kind = .read ∧ w < x.size ∧
      (∀ k, w < k → k < x.size → ¬ x.Down k) ∧ (∀ u, u < x.size → x.Updates u ev.loc → ¬ Hb x w u) ∧
      ((∃ h' e' a' d', x.event w = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = ev.loc ∧
        ev.value = e'.value) ∨ (x.Zeroes w ev.loc ∧ ev.value = 0)) := fun h1 w h2 => by
    rcases (ht _ _ _ _ h1).2 with ⟨-, h3⟩ | ⟨h3, w', h4, h5⟩
    · cases h3.symm.trans h2
    · cases h4.symm.trans h2; exact ⟨h3, h5⟩
  refine ⟨⟨fun a b s g o l k p h => S.rt.disjoint.1 _ _ _ _ _ _ _ _ (new h).2,
      fun a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 h2 h3 h4 h5 => ?_⟩,
    fun a b c₁ c₂ base s₁ s₂ g o₁ o₂ l₁ l₂ k₁ k₂ p₁ p₂ d₁ d₂ y₁ y₂ q₁ q₂ hne h1 h2 => ?_,
    fun j h ev a d i h1 h2 => ?_, fun j h ev a d w h1 h2 => ?_, fun i j c c' l r r' h1 => (sol _ _ h1).elim,
    fun j h ev a d h1 h2 h3 u h4 hm h5 => ?_, fun k i hk hi hne => ?_, fun i j c c' l h1 => (sol _ _ h1).elim,
    fun w₁ w₂ a₂ c₁ c₂ l r₂ h1 => (sol _ _ h1).elim, ⟨fun i j => i < j, Nat.lt_irrefl, fun _ _ _ => Nat.lt_trans,
      fun i j ⟨_, _, _, _, h, h'⟩ => ((sol _ _ h).1 h').elim, fun i j ⟨_, _, _, _, h, h'⟩ => ((sol _ _ h).1 h').elim,
      fun j h ev a d w v h1 h2 => ((sol _ _ h1).1 h2).elim, fun j h ev a d v h1 h2 => ((sol _ _ h1).1 h2).elim⟩,
    fun i j h₁ e₁ a₁ d₁ h₂ e₂ a₂ d₂ h1 _ h3 => ((sol _ _ h1).2.1 h3).elim, fun j c c' h1 => (sol _ _ h1).elim,
    fun a c l r h1 => (sol _ _ h1).elim, fun w₁ w₂ c l h1 => (sol _ _ h1).elim,
    partsInLine_whole fun _ _ _ _ _ h => (sol _ _ h).2.2⟩
  · obtain ⟨h1', h1⟩ := new h1
    obtain ⟨h2', h2⟩ := new h2
    obtain ⟨h6, h7, h8⟩ := S.rt.disjoint.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    refine ⟨h6, h7, ?_⟩
    rcases h8 with ⟨f, h8, h9⟩ | ⟨f, h8, h9⟩ | h8 | h8
    · exact .inl ⟨f, frees h8, (T.hb _ _ h2').mpr h9⟩
    · exact .inr (.inl ⟨f, frees h8, (T.hb _ _ h1').mpr h9⟩)
    · exact .inr (.inr (.inl (T.crashBetween h2' h8)))
    · exact .inr (.inr (.inr (T.crashBetween h1' h8)))
  · have h1' := (new (.inl ⟨_, _, _, _, h1⟩)).1
    have h2' := (new (.inl ⟨_, _, _, _, h2⟩)).1
    exact S.rt.freshGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hne (T.symm.old h1' h1) (T.symm.old h2' h2)
  · rcases snoc_cases S.wf h1 with ⟨hj, h1⟩ | ⟨rfl, h0⟩
    · obtain ⟨⟨h3, h4⟩, h5⟩ := S.source h1 h2
      have hi := Nat.lt_trans h3 hj
      have h4' : ¬ Hb (x.snoc 0 e) j i := fun h => h4 ((T.hb _ _ hi).mp h)
      rcases h5 with ⟨h', e', a', d', h5, h6, h7, hm, h8⟩ | ⟨h5, h6⟩
      · exact .inl ⟨h', e', a', d', T.old hi h5, h6, h7, hm, h3, h4', h8⟩
      · exact .inr (.inl ⟨T.zeroes hi h5, h3, h4', h6⟩)
    · obtain ⟨-, hi, -, -, h5⟩ := last h0.symm h2
      have h4' : ¬ Hb (x.snoc 0 e) x.size i := fun h => Nat.lt_asymm hi (wz.hbForward _ _ h)
      rcases h5 with ⟨h', e', a', d', h5, h6, h7, h8⟩ | ⟨h5, h6⟩
      · have hp := (ht _ _ _ _ h0.symm).1.2.1
        have hp' := (S.solitary _ _ h5).2.2.1
        exact .inl ⟨h', e', a', d', T.old hi h5, h6, h7, by rw [hp, hp']; rfl, hi, h4', fun _ => by
          rw [hp, Bytes.keep_whole]; exact h8⟩
      · exact .inr (.inl ⟨T.zeroes hi h5, hi, h4', fun _ => h6⟩)
  · rcases snoc_cases S.wf h1 with ⟨hj, h1⟩ | ⟨rfl, h0⟩
    · have hw := Nat.lt_trans (S.source h1 h2).1.1 hj
      obtain ⟨h3, h4⟩ := S.rt.coherent _ _ _ _ _ _ h1 h2
      refine ⟨T.survivesAt hw hj h3, fun u h5 hm h6 h7 h8 => ?_⟩
      have hu := T.symm.ltl h7 hj
      exact h4 u (T.symm.updates hu h5) (fun _ _ _ _ h => hm _ _ _ _ (T.old hu h)) ((T.hb _ _ hu).mp h6) ((T.hb _ _
          hj).mp h7) (T.symm.surelyAt hj h8)
    · obtain ⟨-, hi, h3, h4, -⟩ := last h0.symm h2
      refine ⟨fun k h5 h6 h7 => ?_, fun u h5 _ h6 h7 => ?_⟩
      · have hk := wz.hbForward _ _ h7
        exact (h3 k (wz.hbForward _ _ h6) hk (T.symm.crash hk h5)).elim
      · have hu := wz.hbForward _ _ h7
        exact (h4 u hu (T.symm.updates hu h5) ((T.hb _ _ hu).mp h6)).elim
  · rcases snoc_cases S.wf h1 with ⟨hj, h1⟩ | ⟨rfl, h0⟩
    · have hu := T.symm.ltl h5 hj
      exact fun h8 => S.rt.fresh _ _ _ _ _ h1 h2 h3 u (T.symm.updates hu h4) (fun _ _ _ _ h => hm _ _ _ _ (T.old hu h))
          ((T.hb _ _ hj).mp h5)
        (T.symm.surelyAt hj h8)
    · rcases (ht _ _ _ _ h0.symm).2 with ⟨h6, -⟩ | ⟨-, w, h6, -⟩
      · exact (h2 h6).elim
      · cases h3.symm.trans h6
  · rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact .inl (wz.crashIn k i hk h1)
    · exact .inr (wz.crashOut k i hk (Option.isSome_iff_exists.mp ((wz.domain i).mpr hi)) h1)

theorem Solo.multiCopy {outside : Ctx → Bool} (ho : outside 0 = false) (h : x.MultiCopyAtomic outside) :
    (x.snoc 0 e).MultiCopyAtomic outside := by
  have T := S.twin hh ha
  have sol := S.solitary_snoc hh ha ht
  have old : ∀ {i}, (x.snoc 0 e).IsScOrOutside outside i → i < x.size ∧ x.IsScOrOutside outside i := by
    rintro i (⟨_, _, _, _, h1, h2⟩ | ⟨h, ev, a, d, h1, h2, h3⟩)
    · exact ((sol _ _ h1).1 h2).elim
    · rcases snoc_cases S.wf h1 with ⟨hi, h1⟩ | ⟨rfl, rfl⟩
      · exact ⟨hi, .inr ⟨h, ev, a, d, h1, h2, h3⟩⟩
      · rw [show ev.ctx = 0 from ha] at h3
        cases ho.symm.trans h3
  obtain ⟨R, h1, h2, h3, h4, -⟩ := h
  exact ⟨R, h1, h2, fun i j hi hj => h3 i j (old hi).2 (old hj).2,
    fun i j hi hj hb => h4 i j (old hi).2 (old hj).2 ((T.hb _ _ (old hj).1).mp hb),
    fun j h ev a d w v h1 h2 => ((sol _ _ h1).1 h2).elim, fun j h ev a d v h1 h2 => ((sol _ _ h1).1 h2).elim⟩

end
end Gabbro.Core.Axiomatic
