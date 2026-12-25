module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Disjoint

/-
  The threads of a run of a program of several contexts between two crashes: a thread stays, with its entry, its context
  and its end (`Cast.slot`); each began where its context does (`Cast.entries`); and one that has ended did so by a step
  of its own, which the books know (`Cast.over`, `Cast.own_ends`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {W : Sites} {n k : Nat} {B B' : Book} {s s' : SState} {e : SEv}

/-- A thread that runs no more behind a step ended by it. -/
theorem Act.over (h : Act tr img os W n B s e s' B') (hc : e ≠ .crash) (h1 : B.live k) (h2 : ¬ B'.live k) :
    ∃ i, B'.done k = some i := by
  cases h with
  | start => exact absurd (.inl h1) h2
  | @finish k' =>
    by_cases hk : k = k'
    · exact ⟨n, if_pos hk⟩
    · exact absurd ⟨h1, hk⟩ h2
  | crash h3 => exact absurd h3 hc
  | _ => exact absurd h1 h2

end Gabbro.Core.S.Ledger

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S (CrashBetween SHb)
open Gabbro.Core.S.Ledger (How Sites Sight Book Annals howOf EndedAt)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {s s' : S.SState} {e : S.SEv}
  {a b i j k n : Nat} {tr : S.STrace} {u : S.Thread}

/-- No crash from step `a` on, before step `b`. -/
def Smooth (tr : S.STrace) (a b : Nat) : Prop := ∀ m s, a ≤ m → m < b → tr[m]? ≠ some (s, .crash)

theorem Smooth.sub (h : Smooth tr a b) (h1 : a ≤ i) (h2 : j ≤ b) : Smooth tr i j :=
  fun m s h3 h4 => h m s (Nat.le_trans h1 h3) (Nat.lt_of_lt_of_le h4 h2)

theorem Smooth.calm (h : Smooth tr a b) : ¬ CrashBetween tr a b :=
  fun ⟨m, s, h1, h2, h3⟩ => h m s (Nat.le_of_lt h1) h2 h3

theorem smooth_of (h : ¬ CrashBetween tr a b) (h1 : tr.thread a = some k) : Smooth tr a b := fun m s h2 h3 h4 => by
  rcases Nat.lt_or_eq_of_le h2 with h2 | rfl
  · exact h ⟨m, s, h2, h3, h4⟩
  · rw [S.STrace.thread, h4] at h1
    cases h1

section run

variable {γ : Nat → Nat → Tale} {K : Nat → Book} {V : Nat → S.SState} (O : Z.Ok img os hw Q)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include h

/-- A thread stays until the next crash, with its entry, its context and its end. -/
theorem Cast.slot (hs : Smooth tr a b) (hab : a ≤ b) (hu : (V a).threads k = some u) : b ≤ tr.length →
    ∃ u', (V b).threads k = some u' ∧ u'.entry = u.entry ∧ (γ b k).ctx = (γ a k).ctx ∧
      (u.done = true → u'.done = true) := by
  induction b, hab using Nat.le_induction with
  | base => exact fun _ => ⟨u, hu, rfl, rfl, id⟩
  | succ b hab ih =>
    intro hb
    obtain ⟨u₁, h1, h2, h3, h4⟩ := ih (hs.sub (Nat.le_refl a) (Nat.le_succ b)) (Nat.le_of_succ_le hb)
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[b]? = some q := ⟨_, List.getElem?_eq_getElem hb⟩
    obtain ⟨rfl, hp, ⟨rfl, _⟩ | ⟨he, h5⟩⟩ := Cast.went h hb hq
    · exact absurd hq (hs b _ hab (Nat.lt_succ_self b))
    obtain ⟨u₂, a1, a2, a3⟩ := S.Ledger.calm_thread hp he.calm h1
    refine ⟨u₂, a1, a2.trans h2, ?_, fun hd => ?_⟩
    · rcases h5 with ⟨_, h5⟩ | ⟨i, o, μ, ν, t, t', T⟩
      · rw [h5]
        exact h3
      · by_cases hi : k = i
        · subst hi
          exact T.ctx.trans h3
        · rw [(T.others k hi u₁ h1).2]
          exact h3
    · rcases a3 with a3 | ⟨_, _, _, _, _, _, a3⟩
      · exact a3.trans (h4 hd)
      · cases a3.symm.trans (h4 hd)

/-- A thread that is not there yet was not there before, since the last crash. -/
theorem Cast.no_slot (hs : Smooth tr a b) (hab : a ≤ b) (hb : b ≤ tr.length) (hu : (V b).threads k = none) :
    (V a).threads k = none := by
  cases h1 : (V a).threads k with
  | none => rfl
  | some u =>
    obtain ⟨_, h2, _⟩ := Cast.slot h hs hab h1 hb
    cases hu.symm.trans h2

/-- Every thread began where its context does. -/
theorem Cast.entries (h0 : Z.entry 0 = 0) : ∀ n ≤ tr.length, ∀ k u, (V n).threads k = some u →
    u.entry = (Z.entry (γ n k).ctx, 0) := by
  have first : ∀ {s : S.SState}, (∀ k u, s.threads k = some u → u.entry = (0, 0)) → ∀ k u, s.threads k = some u →
      u.entry = (Z.entry (Z.start 0).ctx, 0) := fun h1 k u h2 => by
    rw [h1 k u h2]
    exact congrArg (·, 0) h0.symm
  intro n
  induction n with
  | zero =>
    intro _
    rw [h.tale, h.state]
    refine first fun k u hu => ?_
    change (if k = 0 then some _ else none) = _ at hu
    split at hu
    · cases hu
      rfl
    · cases hu
  | succ n ih =>
    intro hn k u hu
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn⟩
    obtain ⟨rfl, hp, ⟨rfl, h1⟩ | ⟨he, h1⟩⟩ := Cast.went h hn hq
    · rw [h1]
      refine first (fun k u hu => ?_) k u hu
      have h2 : ∀ {z s'}, S.SStep img.code os hw z .crash s' → s'.threads k = some u → u.entry = (0, 0) := by
        intro z s' h3 h4
        cases h3
        change (if k = 0 then some _ else none) = _ at h4
        split at h4
        · cases h4
          rfl
        · cases h4
      exact h2 hp hu
    have ih := ih (Nat.le_of_succ_le hn)
    rcases h1 with ⟨h2, h3⟩ | ⟨i, o, μ, ν, t, t', T⟩
    · rw [h3]
      cases h4 : (V n).threads k with
      | none =>
        obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hp he.calm h4 (by rw [hu]; exact nofun)
        cases h2
      | some u₁ =>
        obtain ⟨u₂, a1, a2, _⟩ := S.Ledger.calm_thread hp he.calm h4
        cases hu.symm.trans a1
        exact a2.trans (ih k u₁ h4)
    · rcases T.who hu with ⟨rfl, rfl⟩ | ⟨_, h3, h4⟩ | ⟨_, h3, c, _, _, h4⟩
      · rw [T.entry, T.ctx]
        exact ih k t T.stepped.before
      · rw [h4]
        exact ih k u h3
      · obtain ⟨_, d, _, _, _, a1, a2⟩ := T.born k u h3 hu
        rw [a1, a2]
        rfl

/-- The books know every thread that has ended. -/
theorem Cast.over : ∀ n < tr.length, ∀ k u, (V n).threads k = some u → u.done = true → ∃ e, (K n).done k = some e := by
  intro n
  induction n with
  | zero =>
    intro _ k u hu hd
    rw [h.state] at hu
    change (if k = 0 then some _ else none) = _ at hu
    split at hu
    · cases hu
      cases hd
    · cases hu
  | succ n ih =>
    intro hn k u hu hd
    have hn' := Nat.lt_of_succ_lt hn
    obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem hn'⟩
    obtain ⟨rfl, hp⟩ := h.passed n hn' _ _ hq
    obtain ⟨_, hw'⟩ := h.passed (n + 1) hn _ _ (List.getElem?_eq_getElem hn)
    have ended : ¬ (K (n + 1)).live k := fun h1 => by
      obtain ⟨u', h2, h3⟩ := (hw'.world.runs k).mp h1
      cases hu.symm.trans h2
      cases hd.symm.trans h3
    rcases hp.goes with ⟨rfl, _, h2⟩ | ⟨he, ho, ha, _⟩
    · have h3 := crash_only hp.step hu
      subst h3
      refine absurd ?_ ended
      rw [h2]
      exact rfl
    have hcr : e ≠ .crash := fun h1 => by
      subst h1
      exact he
    cases h4 : (V n).threads k with
    | none =>
      obtain ⟨_, _, _, _, _, rfl, _⟩ := S.Ledger.calm_none hp.step he.calm h4 (by rw [hu]; exact nofun)
      cases (show _ = [] from he)
      obtain ⟨⟨u', h5, h6⟩, _⟩ := S.Ledger.step_new hp.step h4 (by rw [hu]; exact nofun)
      cases hu.symm.trans h5
      cases hd.symm.trans h6
    | some u₁ =>
      cases h5 : u₁.done with
      | false => exact ha.over hcr ((hp.world.runs k).mpr ⟨u₁, h4, h5⟩) ended
      | true =>
        obtain ⟨i, h6⟩ := ih hn' k u₁ h4 h5
        exact ⟨i, ha.ended hcr (hp.world.quiet ho hq hp.step he.calm h6) h6⟩

/-- A thread ends by a step of its own. -/
theorem Cast.own_ends {v : S.Thread} (hq : tr[i]? = some (s, e)) (h1 : (V i).threads k = some u) (h2 : u.done = false)
    (h3 : (V (i + 1)).threads k = some v) (h4 : v.done = true) :
    s = V i ∧ howOf os e = some (k, .gone) ∧ tr.thread i = some k := by
  obtain ⟨rfl, hp, h5⟩ := Cast.went h (List.getElem?_eq_some_iff.mp hq).1 hq
  refine ⟨rfl, ?_⟩
  rcases h5 with ⟨rfl, _⟩ | ⟨he, _⟩
  · have h6 : ∀ {z s'}, S.SStep img.code os hw z .crash s' → s'.threads k = some v → v.done = false := fun h6 h7 => by
      cases h6
      change (if k = 0 then some _ else none) = _ at h7
      split at h7
      · cases h7
        rfl
      · cases h7
    cases h4.symm.trans (h6 hp h3)
  · obtain ⟨v', a1, _, a2 | ⟨_, _, _, _, rfl, a2, _⟩⟩ := S.Ledger.calm_thread hp he.calm h1
    · cases h3.symm.trans a1
      cases h4.symm.trans (a2.trans h2)
    · refine ⟨?_, by rw [S.STrace.thread, hq]; rfl⟩
      rw [howOf, if_pos a2]

end run

end Gabbro.Core.Lang.M0a.OnS
