module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Twin

/-
  In no run of a program of two contexts on their lanes do both find the other's word still empty, if no store ever
  waits while its thread makes another one (`Duo.apart`). That is so in a sequentially consistent run (`dry_ordered`),
  and in every run on a processor whose buffer has room for one store (`dry_narrow`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section apart

variable {A B : Lane} {c a b : Nat} {img : S.SImage} {o : S.OsContract} {hw : S.SHw} {s s' s'' : S.SState} {e : S.SEv}
  {tr : S.STrace}

/-- The step is a load of context `x` that finds nothing in the word at `d`. -/
def Bare₁ (img : S.SImage) (x d : Nat) (q : S.SState × S.SEv) : Prop := ∃ m, recordOf img x q = some (m, d, [], 0, [])

/-- An instruction of a thread leaves nothing in the behaviour of a context it does not run. -/
theorem record_foreign {t : S.Thread} {k r x y : Nat} (ht : s.threads k = some t) (hx : img.decl.ctxOf t.entry = some y)
    (h : y ≠ x) : recordOf img x (s, .exec k r) = none := by
  have h1 : S.STrace.ctx [(s, S.SEv.exec k r)] img 0 k = some y := by
    show (s.threads k).bind _ = _
    rw [ht]
    exact hx
  show (if S.STrace.ctx [(s, S.SEv.exec k r)] img 0 k = some x then _ else none) = none
  rw [h1, if_neg fun h2 => h (Option.some.inj h2)]

/-- Such a load is an instruction of a thread that runs the context. -/
theorem bare_load {x d : Nat} (h : Bare₁ img x d (s, e)) (hs : S.SStep img.code (hostFor o) hw s e s') :
    ∃ k t i, e = .exec k t.rip ∧ s.threads k = some t ∧ t.done = false ∧ img.code t.rip = some i ∧
      (∀ y, img.decl.ctxOf t.entry = some y → y = x ∧ seenBy t s.mem i = (d, [], 0, [])) := by
  obtain ⟨m, h⟩ := h
  rcases record_other h with ⟨k, r, rfl⟩ | ⟨k, n, args, r, ps, rfl, h1⟩ | h1
  · cases hs with
    | exec h1 h2 _ h3 =>
      refine ⟨k, _, _, rfl, h1, h2, h3, fun y hy => ?_⟩
      by_cases hx : y = x
      · subst hx
        rw [record_exec h1 h3 hy] at h
        exact ⟨rfl, congrArg Prod.snd (Option.some.inj h)⟩
      · rw [record_foreign h1 hy hx] at h
        cases h
  · cases hs
    cases h1
  · exact absurd rfl h1

theorem Twin.finds₀ (D : Duo A B c img) (T : Twin A B c s a b) (hs : S.SStep img.code (hostFor o) hw s e s')
    (h : Bare₁ img 0 A.aim (s, e)) : (∃ r, e = .exec 0 r) ∧ a = A.look ∧ b ≤ B.dry := by
  obtain ⟨k, t, i, rfl, h1, h2, h3, h4⟩ := bare_load h hs
  rcases T.who h1 with rfl | rfl
  · obtain ⟨g1, g2⟩ := T.at₀ h1
    obtain ⟨-, h5⟩ := h4 0 (by rw [g1]; exact D.ctxA)
    obtain ⟨h6, h7⟩ := g2.finds D.fitA h2 h3 ⟨0, h5, rfl⟩
    refine ⟨⟨_, rfl⟩, h6, ?_⟩
    rcases T.second with ⟨-, rfl, -⟩ | ⟨u, h8, -, h9, -⟩
    · exact Nat.zero_le _
    · rw [D.farA] at h7
      exact Nat.le_of_not_lt fun h => h7 (h9.past h)
  · obtain ⟨g1, -⟩ := T.at₁ h1
    cases (h4 1 (by rw [g1]; exact D.ctxB)).1

theorem Twin.finds₁ (D : Duo A B c img) (T : Twin A B c s a b) (hs : S.SStep img.code (hostFor o) hw s e s')
    (h : Bare₁ img 1 B.aim (s, e)) : (∃ r, e = .exec 1 r) ∧ b = B.look ∧ a ≤ A.dry := by
  obtain ⟨k, t, i, rfl, h1, h2, h3, h4⟩ := bare_load h hs
  rcases T.who h1 with rfl | rfl
  · obtain ⟨g1, -⟩ := T.at₀ h1
    cases (h4 0 (by rw [g1]; exact D.ctxA)).1
  · obtain ⟨g1, g2, -⟩ := T.at₁ h1
    obtain ⟨-, h5⟩ := h4 1 (by rw [g1]; exact D.ctxB)
    obtain ⟨h6, h7⟩ := g2.finds D.fitB h2 h3 ⟨0, h5, rfl⟩
    refine ⟨⟨_, rfl⟩, h6, ?_⟩
    obtain ⟨u, h8, -, h9⟩ := T.first
    rw [D.farB] at h7
    exact Nat.le_of_not_lt fun h => h7 (h9.past h)

/-- No store waits in the buffer of a thread that makes one. -/
def DryStores (img : S.SImage) (tr : S.STrace) : Prop := ∀ q ∈ tr, ∀ k r w g t, q.2 = .exec k r →
  img.code r = some (.store w g) → q.1.threads k = some t → t.buf = []

/-- An ended program takes no instruction, and stays ended. -/
theorem Ended.step (Q : QuietHw hw) (he : envOf e = none) (E : Ended s)
    (h : S.SStep img.code (hostFor o) hw s e s') : Ended s' ∧ ∀ k r, e ≠ .exec k r := by
  have no : ∀ {k t} {P : Prop}, s.threads k = some t → t.done = false → P := fun h1 h2 => by
    rw [E _ _ h1] at h2
    cases h2
  have un : ∀ {P : Prop}, hw.noUndeclaredAccess = false → P := fun h => by
    rw [Q.own.und] at h
    cases h
  cases h with
  | exec h1 h2 | call h1 h2 | flush h1 h2 | trap h1 h2 | splitTrap h1 h2 | udTrap h1 h2 | memTrap h1 h2 | wait h1 h2
    | intr h1 h2 | miss h1 h2 | stopNow h1 h2 => exact no h1 h2
  | drain h1 =>
    refine ⟨fun j t ht => ?_, nofun⟩
    dsimp only at ht
    split at ht
    · cases ht
      have h2 := E _ _ h1
      exact h2
    · exact E _ _ ht
  | resetDev h1 =>
    rw [Q.own.reset] at h1
    cases h1
  | undWrite h1 | undSet h1 | undRip h1 | undFlagsSet h1 => exact un h1
  | restore h1 =>
    rw [Q.own.restores] at h1
    cases h1
  | crash | crashWarm | fault | glitch | glitchPc | outside | giveWin => cases he
  | _ => exact ⟨E, nofun⟩

/-- Along a run the threads stay on their lanes and only go on. -/
theorem Twin.runs (D : Duo A B c img) (Q : QuietHw hw) (h : S.SRun img (hostFor o) hw s tr s')
    (hs : Ended s ∨ ∃ a' b', Twin A B c s a' b' ∧ a ≤ a' ∧ b ≤ b') (he : ∀ q ∈ tr, envOf q.2 = none)
    (hd : DryStores img tr) :
    (Ended s' ∨ ∃ a' b', Twin A B c s' a' b' ∧ a ≤ a' ∧ b ≤ b') ∧
    ∀ q ∈ tr, (∃ z, S.SStep img.code (hostFor o) hw q.1 q.2 z) ∧
      (Ended q.1 ∨ ∃ a' b', Twin A B c q.1 a' b' ∧ a ≤ a' ∧ b ≤ b') := by
  induction h with
  | nil => exact ⟨hs, nofun⟩
  | cons h1 _ ih =>
    have hq := he _ (.head _)
    have h2 := ih ?_ (fun q hq => he q (.tail _ hq)) fun q hq => hd q (.tail _ hq)
    · refine ⟨h2.1, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨⟨_, h1⟩, hs⟩
      · exact h2.2 q hq
    · rcases hs with E | ⟨a', b', T, h3, h4⟩
      · exact .inl (E.step Q hq h1).1
      · rcases T.step D Q hq h1 (hd _ (.head _)) with E | ⟨a'', b'', T', h5, h6, -⟩
        · exact .inl E
        · exact .inr ⟨a'', b'', T', Nat.le_trans h3 h5, Nat.le_trans h4 h6⟩

theorem run_cut : ∀ {l r : S.STrace} {s : S.SState}, S.SRun img (hostFor o) hw s (l ++ r) s' →
    ∃ m, S.SRun img (hostFor o) hw s l m ∧ S.SRun img (hostFor o) hw m r s'
  | [], _, _, h => ⟨_, .nil _, h⟩
  | _ :: _, _, _, h => by
    cases h with
    | cons h1 h2 =>
      obtain ⟨m, h3, h4⟩ := run_cut h2
      exact ⟨m, .cons h1 h3, h4⟩

/-- A load of the kind is not one of an ended program. -/
theorem Ended.none {x d : Nat} (Q : QuietHw hw) (he : envOf e = Option.none) (E : Ended s)
    (hs : S.SStep img.code (hostFor o) hw s e s') : ¬ Bare₁ img x d (s, e) := fun h => by
  obtain ⟨k, t, -, h1, -⟩ := bare_load h hs
  exact (E.step Q he hs).2 _ _ h1

/-- Where one of the two came before the other's store, the other comes behind the first one's. -/
theorem Duo.later (D : Duo A B c img) (Q : QuietHw hw) {l r : S.STrace} {q : S.SState × S.SEv}
    (h : S.SRun img (hostFor o) hw (S.SState.start (hostFor o)) (l ++ q :: r) s')
    (he : ∀ p ∈ l ++ q :: r, envOf p.2 = none) (hd : DryStores img (l ++ q :: r)) :
    (Bare₁ img 0 A.aim q → ¬ Bare₁ img 1 B.aim q ∧ ∀ p ∈ r, ¬ Bare₁ img 1 B.aim p) ∧
      (Bare₁ img 1 B.aim q → ∀ p ∈ r, ¬ Bare₁ img 0 A.aim p) := by
  obtain ⟨m, h1, h2⟩ := run_cut h
  have he' : ∀ p ∈ q :: r, envOf p.2 = none := fun p hp => he p (List.mem_append_right _ hp)
  have hd' : DryStores img (q :: r) := fun p hp => hd p (List.mem_append_right _ hp)
  have h3 := (Twin.runs (a := 0) (b := 0) D Q h1 (.inr ⟨0, 0, Twin.start D, Nat.le_refl _, Nat.le_refl _⟩)
    (fun p hp => he p (List.mem_append_left _ hp)) fun p hp => hd p (List.mem_append_left _ hp)).1
  obtain ⟨s, e⟩ := q
  cases h2 with
  | cons h4 h5 =>
    have hq := he' _ (.head _)
    have go : ∀ {a b : Nat}, (Ended _ ∨ ∃ a' b', Twin A B c _ a' b' ∧ a ≤ a' ∧ b ≤ b') → ∀ p ∈ r, _ := fun {a b} h6 =>
      (Twin.runs (a := a) (b := b) D Q h5 h6 (fun p hp => he' p (.tail _ hp)) fun p hp => hd' p (.tail _ hp)).2
    rcases h3 with E | ⟨a, b, T, -⟩
    · exact ⟨fun h => absurd h (E.none Q hq h4), fun h => absurd h (E.none Q hq h4)⟩
    · refine ⟨fun h6 => ⟨fun h7 => ?_, fun p hp h7 => ?_⟩, fun h6 p hp h7 => ?_⟩
      · obtain ⟨⟨k, rfl⟩, -⟩ := T.finds₀ D h4 h6
        obtain ⟨⟨k', h8⟩, -⟩ := T.finds₁ D h4 h7
        cases h8
      · obtain ⟨⟨k, rfl⟩, rfl, -⟩ := T.finds₀ D h4 h6
        have h8 := T.step D Q hq h4 (hd' _ (.head _))
        obtain ⟨⟨z, h9⟩, h10⟩ := go (a := A.look + 1) (b := 0) (h8.imp id fun ⟨a', b', T', _, _, h11, _⟩ =>
          ⟨a', b', T', Nat.succ_le_of_lt (h11 k rfl), Nat.zero_le _⟩) p hp
        rcases h10 with E | ⟨a', b', T', h11, -⟩
        · exact E.none Q (he' p (.tail _ hp)) h9 h7
        · obtain ⟨-, -, h12⟩ := T'.finds₁ D h9 h7
          exact Nat.not_succ_le_self _ (Nat.le_trans h11 (Nat.le_trans h12 (Nat.le_of_lt D.fitA.order.2.1)))
      · obtain ⟨⟨k, rfl⟩, rfl, -⟩ := T.finds₁ D h4 h6
        have h8 := T.step D Q hq h4 (hd' _ (.head _))
        obtain ⟨⟨z, h9⟩, h10⟩ := go (a := 0) (b := B.look + 1) (h8.imp id fun ⟨a', b', T', _, _, _, h11⟩ =>
          ⟨a', b', T', Nat.zero_le _, Nat.succ_le_of_lt (h11 k rfl)⟩) p hp
        rcases h10 with E | ⟨a', b', T', -, h11⟩
        · exact E.none Q (he' p (.tail _ hp)) h9 h7
        · obtain ⟨-, -, h12⟩ := T'.finds₀ D h9 h7
          exact Nat.not_succ_le_self _ (Nat.le_trans h11 (Nat.le_trans h12 (Nat.le_of_lt D.fitB.order.2.1)))

/-- **The two do not both come before the other's store.** -/
theorem Duo.apart (D : Duo A B c img) (Q : QuietHw hw)
    (h : S.SRun img (hostFor o) hw (S.SState.start (hostFor o)) tr s') (he : ∀ q ∈ tr, envOf q.2 = none)
    (hd : DryStores img tr) : ¬ ((∃ q ∈ tr, Bare₁ img 0 A.aim q) ∧ ∃ q ∈ tr, Bare₁ img 1 B.aim q) := by
  rintro ⟨⟨q₀, m₀, h₀⟩, q₁, m₁, h₁⟩
  obtain ⟨l, r, rfl⟩ := List.append_of_mem m₀
  rcases List.mem_append.mp m₁ with m₁ | m₁
  · obtain ⟨l', m, rfl⟩ := List.append_of_mem m₁
    rw [List.append_assoc] at h he hd
    exact (D.later Q h he hd).2 h₁ q₀ (List.mem_append_right _ (.head _)) h₀
  · rcases List.mem_cons.mp m₁ with rfl | m₁
    · exact ((D.later Q h he hd).1 h₀).1 h₁
    · exact ((D.later Q h he hd).1 h₀).2 q₁ m₁ h₁

/-- Where the buffer has room for one store alone, none waits when its thread makes another. -/
theorem dry_narrow (hb : hw.bufLimit = some 0) (h : S.SRun img (hostFor o) hw s tr s') : DryStores img tr := by
  induction h with
  | nil => nofun
  | cons h1 _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro k r w g t he hc ht
      dsimp only at he ht
      subst he
      cases h1 with
      | exec h1 _ _ h2 _ h3 h4 =>
        cases h1.symm.trans ht
        cases h2.symm.trans hc
        cases h3
        have h5 : (t.buf ++ [_]).length ≤ 0 + 1 := h4 0 hb
        rw [List.length_append] at h5
        exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (Nat.le_of_succ_le_succ h5))
    · exact ih q hq

/-- No store waits. -/
def Dry (s : S.SState) : Prop := ∀ k t, s.threads k = some t → t.buf = []

theorem exec_buf {t u : S.Thread} {i : S.SInstr} {m m' : S.Bytes} {st : Nat} (h : S.Exec hw st m t i u m')
    (hb : t.buf = []) : u.buf = [] ∨ ∃ w g p, i = .store w g ∧ u.buf = [p] := by
  cases h with
  | store w g => exact .inr ⟨w, g, _, rfl, by dsimp only; rw [hb]; rfl⟩
  | locked l w r f => cases l <;> exact .inl hb
  | _ => exact .inl hb

/-- Only a store leaves one behind. -/
theorem Dry.step (Q : QuietHw hw) (he : envOf e = none) (E : Dry s) (h : S.SStep img.code (hostFor o) hw s e s') :
    Dry s' ∨ ∃ k r w g p, e = .exec k r ∧ img.code r = some (.store w g) ∧ (∃ t, s'.threads k = some t ∧ t.buf = [p]) ∧
      ∀ j t, j ≠ k → s'.threads j = some t → t.buf = [] := by
  have un : ∀ {P : Prop}, hw.noUndeclaredAccess = false → P := fun h => by
    rw [Q.own.und] at h
    cases h
  have put : ∀ {z : S.SState} {k : Nat} {u : S.Thread}, u.buf = [] →
      (∀ j, z.threads j = if j = k then some u else s.threads j) → Dry z := fun h1 h2 j t h3 => by
    rw [h2] at h3
    split at h3
    · cases h3
      exact h1
    · exact E j t h3
  cases h with
  | @exec k t t' i m' h1 h2 h3 h4 h5 h6 =>
    rcases exec_buf h6 (E _ _ h1) with h7 | ⟨w, g, p, rfl, h7⟩
    · exact .inl (put h7 fun _ => rfl)
    · exact .inr ⟨_, _, w, g, p, rfl, h4, ⟨t', if_pos rfl, h7⟩, fun j u hj hu => E j u ((if_neg hj).symm.trans hu)⟩
  | drain h1 h2 =>
    rw [E _ _ h1] at h2
    cases h2
  | @call k r t ps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    obtain rfl : ps = [] := h10.1
    refine .inl fun j u hu => ?_
    unfold S.callState at hu
    dsimp only at hu
    split at hu
    · cases hu
      show (if _ then _ else _) = _
      rw [E _ _ h1]
      split <;> rfl
    · split at hu
      · split at hu
        · cases hu
          rfl
        · exact E j u hu
      · exact E j u hu
  | trap | splitTrap | udTrap | memTrap =>
    refine .inl fun j u hu => ?_
    obtain ⟨v, h8, rfl⟩ := Option.map_eq_some_iff.mp hu
    show (if _ then _ else _) = _
    rw [E _ _ h8]
    split <;> rfl
  | flush h1 | wait h1 | intr h1 | miss h1 | stopNow h1 =>
    have h2 := E _ _ h1
    refine .inl (put ?_ fun _ => rfl)
    exact h2
  | resetDev h1 =>
    rw [Q.own.reset] at h1
    cases h1
  | undSet h1 | undRip h1 | undFlagsSet h1 => exact un h1
  | restore h1 =>
    rw [Q.own.restores] at h1
    cases h1
  | crash | crashWarm | fault | glitch | glitchPc | outside | giveWin => cases he
  | _ => exact .inl E

theorem ordered_tail {q : S.SState × S.SEv} (h : S.SCRun img (q :: tr)) : S.SCRun img tr := by
  refine ⟨fun i s k rip w r h1 h2 h3 => ?_, fun i s k n args r ps m h1 h2 h3 => ?_⟩
  · exact h.1 (i + 1) s k rip w r h1 h2 (Nat.succ_lt_succ h3)
  · obtain ⟨z, p, h4⟩ := h.2 (i + 1) s k n args r ps m h1 h2 (by rw [List.length_cons]; omega)
    exact ⟨z, p, by rw [← h4, show i + 1 + 1 + m = i + 1 + m + 1 by omega]; rfl⟩

/-- Along a sequentially consistent run no store waits when its thread makes another. -/
theorem dry_ordered (Q : QuietHw hw) (h : S.SRun img (hostFor o) hw s tr s') (he : ∀ q ∈ tr, envOf q.2 = none)
    (hc : S.SCRun img tr) (hs : Dry s ∨ ∃ k p, (∃ t, s.threads k = some t ∧ t.buf = [p]) ∧
      (∀ j t, j ≠ k → s.threads j = some t → t.buf = []) ∧ ∀ q, tr[0]? = some q → ∃ p', q.2 = .drain k p') :
    DryStores img tr := by
  induction h with
  | nil => nofun
  | @cons s e z tr s' h1 _ ih =>
    have hq := he _ (.head _)
    have ih' := ih (fun q hq => he q (.tail _ hq)) (ordered_tail hc)
    rcases hs with E | ⟨k, p, ⟨t, h2, h3⟩, h4, h5⟩
    · have h6 := ih' ((E.step Q hq h1).imp id fun ⟨k, r, w, g, p, h6, h7, h8, h9⟩ => ⟨k, p, h8, h9, fun q h10 => ?_⟩)
      · subst h6
        obtain ⟨_, p', _, h11, -⟩ := hc.1 0 s k r w g rfl h7 (Nat.succ_lt_succ (List.getElem?_eq_some_iff.mp h10).1)
        cases h10.symm.trans h11
        exact ⟨p', rfl⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun k r w g t _ _ ht => E k t ht
        · exact h6 q hq
    · obtain ⟨p', h6⟩ := h5 _ rfl
      dsimp only at h6
      subst h6
      have h6 := ih' (.inl ?_)
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact fun _ _ _ _ _ h => nomatch h
        · exact h6 q hq
      · cases h1 with
        | drain h7 h8 =>
          cases h2.symm.trans h7
          rw [h3] at h8
          cases h8
          intro j u hu
          dsimp only at hu
          split at hu
          · cases hu
            rfl
          · exact h4 j u (by assumption) hu

end apart

end Gabbro.Core.Lang.M0a
