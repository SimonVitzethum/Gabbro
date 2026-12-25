module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Turns

/-
  A room whose region ended (`Returned`): its thread is about to give it back; or the host refused to take it, and it
  stays mapped for good; or the host has it again, and whoever has a room there since asked for it later.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (Unmaps)
open Gabbro.Core.S.Ledger (How Sites Sight Few howOf norm)

/-- The call at `m` maps the range `x`. -/
def MapsAt (tr : S.STrace) (img : S.SImage) (m : Nat) (x : Nat × Nat) : Prop :=
  ∃ s k n args r ps, tr[m]? = some (s, S.SEv.call k n args r ps) ∧ img.io.maps n args r = some x

/-- What became of room `r` before step `n`, whose region thread `k` ended at step `f`. -/
inductive Returned (tr : S.STrace) (img : S.SImage) (γ : Nat → Tale) (s : S.SState) (n f k : Nat) (r : Nat × Nat) :
    Prop where
  | due {t : S.Thread} : s.threads k = some t → t.done = false → (γ k).due = .gone r.1 r.2 → Returned tr img γ s n f k r
  | kept : (8 * r.1, 8 * r.2) ∈ s.mapped →
      (∀ j u, s.threads j = some u → u.done = false → ∀ q ∈ (γ j).rooms, Off r q) → Returned tr img γ s n f k r
  | gone {u : Nat} : f < u → u < n → tr.thread u = some k → Unmaps tr img u (8 * r.1, 8 * r.2) →
      (∀ j t, s.threads j = some t → t.done = false → ∀ q ∈ (γ j).rooms, Off r q ∨
        ∃ m, u < m ∧ m < n ∧ tr.thread m = some j ∧ MapsAt tr img m (8 * q.1, 8 * q.2)) → Returned tr img γ s n f k r

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {γ γ' : Nat → Tale} {f i j k n : Nat} {o : How} {μ ν : Sight} {t t' u : S.Thread} {r q : Nat × Nat} {tr : S.STrace}

section turn

variable (O : Z.Ok img os hw Q) (hap : S.Ledger.Apart os) (E : Z.Estate γ s)
  (T : Z.Turn img os hw Q s e s' γ γ' k o μ ν t t') (hq : tr[n]? = some (s, e))

include O T hap E

/-- A room is there as before, or the step is the call that mapped it apart from all that was mapped. -/
theorem Cast.Turn.rooms_from (hq : tr[n]? = some (s, e)) (h : s'.threads j = some u) (hd : u.done = false)
    (hr : r ∈ (γ' j).rooms) : (∃ u, s.threads j = some u ∧ u.done = false ∧ r ∈ (γ j).rooms) ∨
      (tr.thread n = some j ∧ MapsAt tr img n (8 * r.1, 8 * r.2) ∧ ∀ x ∈ s.mapped, 8 * r.1 + 8 * r.2 ≤ x.1 ∨
        x.1 + x.2 ≤ 8 * r.1) := by
  rcases T.who h with ⟨rfl, _⟩ | ⟨_, h3, h4⟩ | ⟨_, _, c, _, _, h4⟩
  · cases T.traded O hap with
    | kept h3 => exact .inl ⟨t, T.stepped.before, T.runs, (h3 r).mp hr⟩
    | map _ _ _ h3 _ _ h4 h5 h6 =>
      rw [h3] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · subst h5
        exact .inr ⟨thread_how hq T.stepped.how, ⟨_, _, _, _, _, _, hq, (O.host.img_maps _ _ _).trans h6⟩, h4⟩
      · exact .inl ⟨t, T.stepped.before, T.runs, hr⟩
    | unmap _ _ h3 => exact .inl ⟨t, T.stepped.before, T.runs, by rw [h3]; exact .tail _ hr⟩
  · rw [h4] at hr
    exact .inl ⟨u, h3, hd, hr⟩
  · rw [h4, Z.start_rooms] at hr
    cases hr

/-- A room whose mark ended still waits behind the step of its thread, or the step is the call that gives it back. -/
theorem Cast.Turn.waits (h : (γ k).due = .gone r.1 r.2) : (t'.done = false ∧ (γ' k).due = .gone r.1 r.2) ∨
    ∃ a args, e = .call k 10 args a [] ∧ os.unmaps 10 args = some (8 * r.1, 8 * r.2) ∧ (a ≠ 0 → s'.mapped = s.mapped) ∧
      (γ k).rooms = r :: (γ' k).rooms := by
  have h1 : ((γ' k).due = .gone r.1 r.2 ∧ t'.done = false) ∨ (γ' k).due = .no ∧ (γ k).rooms = r :: (γ' k).rooms := by
    rcases T.tale with ⟨v, hv, ha⟩ | ⟨_, h1, h2⟩
    · have hr := Tale.rooms_on (g := γ k) hv
      rcases ha.waits.1 h with h2 | ⟨h2, h3⟩
      · refine .inl ⟨h2, ?_⟩
        rcases Bool.eq_false_or_eq_true t'.done with hd | hd
        · exact absurd (T.done.mp hd) (ha.waits.2 h2)
        · exact hd
      · exact .inr ⟨h2, hr.symm.trans h3⟩
    · refine .inl ⟨by rw [h2]; exact h, ?_⟩
      rcases Bool.eq_false_or_eq_true t'.done with hd | hd
      · cases h1.symm.trans (T.done.mp hd)
      · exact hd
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact .inl ⟨h1.2, h1.1⟩
  · refine .inr ?_
    cases T.traded O hap with
    | kept h3 =>
      have h4 := E.housed.off T.stepped.before T.runs
      have h5 := E.housed.room T.stepped.before T.runs r (by rw [h2]; exact .head _)
      rw [h2] at h4
      refine absurd ((h3 r).mpr (by rw [h2]; exact .head _)) fun h6 => ?_
      exact Off.not_self ((List.pairwise_cons.mp h4).1 _ h6) h5.1
    | map _ _ h3 => cases h1.symm.trans h3
    | unmap h3 _ _ h4 h5 h6 =>
      cases h.symm.trans h3
      exact ⟨_, _, h4, h5, h6, h2⟩

include hq

omit T in
/-- **What became of a room, step by step.** -/
theorem Returned.turn (hf : f < n) (h0 : 0 < r.2) (h : Returned tr img γ s n f k r)
    (T : Z.Turn img os hw Q s e s' γ γ' i o μ ν t t') : Returned tr img γ' s' (n + 1) f k r := by
  cases h with
  | @due u h1 h2 h3 =>
    by_cases hi : k = i
    · subst hi
      cases h1.symm.trans T.stepped.before
      rcases T.waits O hap E h3 with ⟨h4, h5⟩ | ⟨a, args, rfl, h5, h6, h7⟩
      · exact .due T.stepped.behind h4 h5
      · have hr : r ∈ (γ k).rooms := by rw [h7]; exact .head _
        have off : ∀ j u, s'.threads j = some u → u.done = false → ∀ q ∈ (γ' j).rooms, Off r q :=
            fun j u h8 h9 q h10 => by
          rcases T.who h8 with ⟨rfl, _⟩ | ⟨h11, h12, h13⟩ | ⟨_, _, c, _, _, h12⟩
          · have h11 := E.housed.off T.stepped.before T.runs
            rw [h7] at h11
            exact (List.pairwise_cons.mp h11).1 _ h10
          · rw [h13] at h10
            exact E.housed.across h1 h2 h12 h9 (Ne.symm h11) r hr q h10
          · rw [h12, Z.start_rooms] at h10
            cases h10
        by_cases ha : a = 0
        · subst ha
          exact .gone hf (Nat.lt_succ_self n) (thread_how hq T.stepped.how)
            ⟨_, _, _, _, _, hq, (O.host.img_unmaps _ _).trans h5⟩
            fun j u h8 h9 q h10 => .inl (off j u h8 h9 q h10)
        · exact .kept (by rw [h6 ha]; exact (E.housed.room h1 h2 r hr).2.1) off
    · obtain ⟨h4, h5⟩ := T.others k hi u h1
      exact .due h4 h2 (h5 ▸ h3)
  | kept h1 h2 =>
    refine .kept ?_ fun j u h3 h4 q h5 => ?_
    · cases T.traded O hap with
      | kept _ h3 => exact h3 _ h1
      | map _ _ _ _ _ h3 => rw [h3]; exact .tail _ h1
      | @unmap b m _ _ _ _ h3 _ _ _ h4 =>
        have h5 : (b, m) ∈ (γ i).rooms := by rw [h3]; exact .head _
        exact h4 _ h1 (off_range_ne (h2 _ _ T.stepped.before T.runs _ h5).symm
          (E.housed.room T.stepped.before T.runs _ h5).1 h0)
    · rcases T.rooms_from O hap E hq h3 h4 h5 with ⟨u', h6, h7, h8⟩ | ⟨_, _, h6⟩
      · exact h2 _ _ h6 h7 _ h8
      · exact (off_eight (h6 _ h1)).symm
  | @gone u h1 h2 h3 h4 h5 =>
    refine .gone h1 (Nat.lt_succ_of_lt h2) h3 h4 fun j u' h6 h7 q h8 => ?_
    rcases T.rooms_from O hap E hq h6 h7 h8 with ⟨u', h6, h7, h8⟩ | ⟨h9, h10, _⟩
    · exact (h5 _ _ h6 h7 _ h8).imp_right fun ⟨m, a1, a2, a3⟩ => ⟨m, a1, Nat.lt_succ_of_lt a2, a3⟩
    · exact .inr ⟨n, h2, Nat.lt_succ_self n, h9, h10⟩

end turn

theorem Returned.idle (h : Returned tr img γ s n f k r) (h0 : s'.mapped = s.mapped)
    (h1 : ∀ j, (s.threads j = none → s'.threads j = none) ∧ ∀ u, s.threads j = some u → ∃ u',
      s'.threads j = some u' ∧ norm u' = norm u) : Returned tr img γ s' (n + 1) f k r := by
  have back : ∀ {j u'}, s'.threads j = some u' → u'.done = false → ∃ u, s.threads j = some u ∧ u.done = false :=
    fun h2 h3 => let ⟨u, h4, h5⟩ := idle_back h1 h2; ⟨u, h4, (congrArg S.Thread.done h5).symm.trans h3⟩
  cases h with
  | due h2 h3 h4 =>
    obtain ⟨u', h5, h6⟩ := (h1 k).2 _ h2
    exact .due h5 ((congrArg S.Thread.done h6).trans h3) h4
  | kept h2 h3 => exact .kept (h0 ▸ h2) fun j u h4 h5 => let ⟨_, h6, h7⟩ := back h4 h5; h3 _ _ h6 h7
  | gone h2 h3 h4 h5 h6 =>
    refine .gone h2 (Nat.lt_succ_of_lt h3) h4 h5 fun j u h7 h8 q h9 => ?_
    obtain ⟨_, a1, a2⟩ := back h7 h8
    exact (h6 _ _ a1 a2 q h9).imp_right fun ⟨m, b1, b2, b3⟩ => ⟨m, b1, Nat.lt_succ_of_lt b2, b3⟩

end Gabbro.Core.Lang.M0a.OnS
