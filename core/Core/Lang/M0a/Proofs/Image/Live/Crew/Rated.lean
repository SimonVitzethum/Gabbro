module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Near
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Sum
public import Core.Lang.M0a.Proofs.Image.Live.Crew.Kept

/-
  The threads of a run with their ranks (`Rated`): a step takes the rank of one thread down, and those it starts have
  smaller ones; or it is a turn of a thread in the loop of a lock, or a step of no thread, and every rank stays
  (`Rated.goes`). The first happens only so often (`Drops.wf`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- Thread `k` is there and has not ended. -/
def Up (s : SState) (k : Nat) : Prop := ∃ t, s.threads k = some t ∧ t.done = false

/-- What tells of the tales which context a thread runs, `tag`: the tale keeps it, a started thread runs the one of its
    entry, only context 0 waits for another one, outside every queue, and no call of the text waits for the outside. -/
structure Tagged {Γ : Type} (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (tag : Γ → Nat) : Prop where
  link : ∀ {g σ w τ g'}, G.link g σ w τ g' → tag g' = tag g
  born : ∀ {g σ j τ g'}, G.born g σ j τ g' → img.decl.ctxOf τ.t.entry = some (tag g')
  waits : ∀ {g σ}, G.waits g σ → tag g = 0 ∧ (∀ l, σ.stand l = .out) ∧ ∃ r, img.ann σ.t.rip = some (.join r) ∧
    σ.t.reg r ≠ 0
  awake : ∀ {P k σ}, Goes img os hw W G P k σ → img.code σ.t.rip = some .syscall →
    os.blocks (σ.t.reg .rax) σ.t.args = false

/-- The tale of each thread, its rank, and the loop it is in. -/
structure Rates (Γ : Type) where
  tale : Nat → Γ
  rank : Nat → Ordinal.{0}
  lap : Nat → Option Lap

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R R' : Rates Γ} {S S' : Nat → Sight} {D : Nat → Deal} {B : Book} {s s' : SState} {e : SEv} {k j : Nat} {t : Thread}
  {σ τ : Sight} {w : How} {r : Ordinal.{0}} {f : Option Lap} {g : Γ} {L : Lap}

open Classical in
/-- The ranks of the threads that run. -/
noncomputable def Rates.of (R : Rates Γ) (s : SState) : Nat → Option Ordinal.{0} :=
  fun k => if Up s k then some (R.rank k) else none

theorem Rates.of_up (h : Up s k) : R.of s k = some (R.rank k) := if_pos h

theorem Rates.of_down (h : ¬ Up s k) : R.of s k = none := if_neg h

/-- The threads of the run, each with its tale and its rank. -/
structure Rated (tr : STrace) (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (tag : Γ → Nat)
    (R : Rates Γ) (S : Nat → Sight) (D : Nat → Deal) (B : Book) (s : SState) : Prop where
  kept : Kept tr img os W S D B s
  near : ∀ k, Up s k → Near img os hw W G (R.rank k) (R.lap k) ⟨R.tale k, k⟩ (S k)
  tags : ∀ k t, s.threads k = some t → t.done = false → img.decl.ctxOf t.entry = some (tag (R.tale k))

/-- The event moves no thread, or takes one through the loop it is in; no rank changes. -/
structure Rests (R : Rates Γ) (os : Os) (s : SState) (e : SEv) (s' : SState) (S S' : Nat → Sight) : Prop where
  up : ∀ j, Up s' j ↔ Up s j
  moves : howOf os e = none ∧ (∀ j, Up s j → S' j = S j) ∨ ∃ k rip L, e = .exec k rip ∧ Up s k ∧ R.lap k = some L ∧
    L.Turns (S k) (S' k) ∧ ∀ j, j ≠ k → Up s j → S' j = S j

/-- Where the next instruction of a thread of rank `r` leads: to a smaller rank, or on through the loop. -/
theorem Near.leads (h : Near img os hw W G r f ⟨g, k⟩ σ) : ∃ P, Goes img os hw W G P ⟨g, k⟩ σ ∧ ∀ i τ, P i τ →
    ∃ r' f', Near img os hw W G r' f' i τ ∧
      (r' < r ∨ i = ⟨g, k⟩ ∧ r' = r ∧ f' = f ∧ ∃ L, f = some L ∧ L.Turns σ τ) := by
  cases f with
  | none => exact ⟨_, h.next, fun i τ ⟨r', h1, f', h2⟩ => ⟨r', f', h2, .inl h1⟩⟩
  | some L =>
    obtain ⟨h1, h2⟩ := h.lap
    refine ⟨_, h1.turns h2, fun i τ h3 => ?_⟩
    rcases h3 with ⟨r', h3, f', h4⟩ | ⟨rfl, h3⟩
    · exact ⟨r', f', h4, .inl h3⟩
    · exact ⟨r, some L, .of_loop h1 h3.here, .inr ⟨rfl, rfl, rfl, L, rfl, h3⟩⟩

/-- Where a thread `j` stands after thread `k` went on in the way `w`. -/
def Fates (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (tag : Γ → Nat) (R : Rates Γ) (S : Nat → Sight)
    (k : Nat) (w : How) (j : Nat) (τ : Sight) : Prop :=
  w = .gone ∨ ∃ g r f, Near img os hw W G r f ⟨g, j⟩ τ ∧ (j = k → tag g = tag (R.tale k)) ∧
    (j ≠ k → img.decl.ctxOf τ.t.entry = some (tag g)) ∧
    (r < R.rank k ∨ j = k ∧ ∃ L, R.lap k = some L ∧ L.Turns (S k) τ)

theorem Rated.fates (T : Tagged img os hw W G tag) (h : Rated tr img os hw W G tag R S D B s) (hk : Up s k) :
    Case img os hw W (Fates img os hw W G tag R S k) k (S k) ∧
      (img.code (S k).t.rip = some .syscall → os.blocks ((S k).t.reg .rax) (S k).t.args = false) := by
  obtain ⟨P, h1, h2⟩ := (h.near k hk).leads
  refine ⟨h1.case.mono fun w j τ h3 => ?_, T.awake h1⟩
  by_cases hw : w = .gone
  · exact .inl hw
  obtain ⟨g, h4, h5⟩ := h3
  obtain ⟨r', f', h6, h7⟩ := h2 _ _ (h4 hw)
  refine .inr ⟨g, r', f', h6, fun hj => ?_, fun hj => ?_, h7.imp id fun ⟨h8, _, _, h9⟩ => ⟨congrArg Walk.thread h8, h9⟩⟩
  · rcases h5 with ⟨_, h5 | ⟨_, _, h5⟩⟩ | ⟨h5, _⟩
    · exact T.link h5
    · exact congrArg tag h5
    · exact absurd hj h5
  · rcases h5 with ⟨h5, _⟩ | ⟨_, h5⟩
    · exact absurd h5 hj
    · exact T.born h5

/-- The instruction of the loop the thread is at. -/
theorem Lap.Good.code {P : Walk Γ → Sight → Prop} {i : Walk Γ} (h : L.Good img W P i) (hσ : L.Here σ) :
    img.code σ.t.rip = some (.movRR .rax .rsi) ∨
      img.code σ.t.rip = some (.locked .cmpxchg ⟨.rdi, 0⟩ .rsi) ∨ img.code σ.t.rip = some (.jcc .ne (L.a + 4)) := by
  obtain ⟨y, r, ht⟩ := h.text
  rcases hσ with ⟨x, hσ⟩ | hσ | ⟨u, _, _, hσ⟩ <;> rw [hσ.rip]
  · exact .inl (ht.at_ (p := L.first x) (i := 4) rfl rfl).1
  · exact .inr (.inl (ht.at_ (p := L.second) (i := 5) rfl rfl).1)
  · exact .inr (.inr (ht.at_ (p := L.third u) (i := 6) rfl rfl).1)

/-- What a thread in the loop of a lock does is an instruction. -/
theorem Rated.turns (h : Rated tr img os hw W G tag R S D B s) (hs : SStep img.code os hw s e s') (hk : Up s k)
    (hL : R.lap k = some L) (he : howOf os e = some (k, w)) : ∃ rip, e = .exec k rip := by
  obtain ⟨t, h1, h2⟩ := hk
  obtain ⟨h3, h4⟩ := (hL ▸ h.near k ⟨t, h1, h2⟩).lap
  obtain ⟨tr', h5⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have h6 : (S k).t.rip = t.rip := by rw [(h.kept.sees _ h5.back.1 k t h1 h2).self]; rfl
  have no : img.code t.rip ≠ some .syscall := fun h7 => by
    rcases h3.code h4 with h8 | h8 | h8 <;> rw [h6, h7] at h8 <;> cases h8
  cases hs with
  | exec => cases he; exact ⟨_, rfl⟩
  | call a1 _ a3 | miss a1 _ a3 | intr a1 _ a3 =>
    cases he
    cases h1.symm.trans a1
    first | exact absurd a3 no | exact absurd (by assumption) no
  | _ => cases he

/-- **A step takes the ranks on.** -/
theorem Rated.goes (E : Home img os hw W) (T : Tagged img os hw W G tag) (h : Rated tr img os hw W G tag R S D B s)
    (hs : SStep img.code os hw s e s') (he : Tame e) : ∃ R' S' D' B',
      Rated (tr ++ [(s, e)]) img os hw W G tag R' S' D' B' s' ∧
      (Drops (2 ^ 64 - 1) (R'.of s') (R.of s) ∨ R' = R ∧ Rests R os s e s' S S') := by
  classical
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have self : ∀ {k t}, s.threads k = some t → t.done = false → (S k).t = norm t := fun h1 h2 =>
    (h.kept.sees _ hon.back.1 _ _ h1 h2).self
  obtain ⟨S', D', B', hk, hm⟩ := h.kept.goes E hs he (T := Fates img os hw W G tag R S)
    (fun k t h1 h2 => (h.fates T ⟨t, h1, h2⟩).1) (fun k t h1 h2 h3 => by
      have h4 := (h.fates T ⟨t, h1, h2⟩).2
      rw [self h1 h2] at h4
      exact h4 h3)
  obtain ⟨tr₁, hon'⟩ := Onward.some_ (s := s') (s' := s') (e := .crash) hk.cold nofun
  have self' : ∀ {k t}, s'.threads k = some t → t.done = false → (S' k).t = norm t := fun h1 h2 =>
    (hk.sees _ hon'.back.1 _ _ h1 h2).self
  have down : ∀ {j}, Up s j → (∀ w, howOf os e ≠ some (j, w)) → Up s' j := fun {j} ⟨t, h1, h2⟩ h3 => by
    obtain ⟨t', h4, _, h5⟩ := calm_thread hs he.calm h1
    refine ⟨t', h4, h5.elim (fun h5 => h5.trans h2) fun ⟨n, args, r, ps, h6, _⟩ => ?_⟩
    subst h6
    exact absurd rfl (h3 _)
  have entry : ∀ {j t'}, s.threads j ≠ none → s'.threads j = some t' → t'.done = false →
      img.decl.ctxOf t'.entry = some (tag (R.tale j)) := fun h1 h2 h3 => by
    obtain ⟨t, h4, h5⟩ := ran_before hs he.calm h1 h2 h3
    obtain ⟨t₁, h6, h7, _⟩ := calm_thread hs he.calm h4
    cases h2.symm.trans h6
    rw [h7]
    exact h.tags _ t h4 h5
  cases hm with
  | idle h1 h2 =>
    have up : ∀ {j}, Up s' j → S' j = S j ∧ Up s j := fun ⟨t', h3, h4⟩ => h2 _ t' h3 h4
    refine ⟨R, S', D', B', ⟨hk, fun j hj => ?_, fun j t' h3 h4 => ?_⟩, .inr ⟨rfl, fun j => ⟨fun h => (up h).2,
      fun hj => down hj fun w h3 => by cases h1.symm.trans h3⟩, .inl ⟨h1, fun j hj => (up (down hj fun w h3 => by
        cases h1.symm.trans h3)).1⟩⟩⟩
    · rw [(up hj).1]
      exact h.near j (up hj).2
    · obtain ⟨_, t, h5, _⟩ := h2 j t' h3 h4
      exact entry (by rw [h5]; exact nofun) h3 h4
  | @step k t w h1 h2 h3 h4 h5 =>
    have hu : Up s k := ⟨t, h2, h3⟩
    have other : ∀ {j}, j ≠ k → Up s j → Up s' j := fun hj h6 => down h6 fun w' h7 => by
      cases h1.symm.trans h7
      exact hj rfl
    by_cases hr : Up s' k ∧ ∃ L, R.lap k = some L ∧ L.Turns (S k) (S' k)
    · obtain ⟨hu', L, h6, h7⟩ := hr
      obtain ⟨rip, rfl⟩ := h.turns hs hu h6 h1
      have old : ∀ {j}, Up s' j → s.threads j ≠ none := fun ⟨t', h8, _⟩ h9 => by
        obtain ⟨_, _, _, _, _, h10, _⟩ := calm_none hs he.calm h9 (by rw [h8]; exact nofun)
        cases h10
      have was : ∀ {j}, Up s' j → Up s j := fun {j} hj =>
        let ⟨t', h8, h9⟩ := hj
        ran_before hs he.calm (old hj) h8 h9
      have stay : ∀ {j}, j ≠ k → Up s' j → S' j = S j := fun {j} hj hj' => by
        obtain ⟨t', h8, h9⟩ := id hj'
        rcases h5 j t' h8 h9 with ⟨h10, _⟩ | ⟨_, h10, _⟩ | ⟨_, _, h10⟩
        · exact absurd h10 hj
        · exact absurd h10 (old hj')
        · exact h10
      refine ⟨R, S', D', B', ⟨hk, fun j hj => ?_, fun j t' h8 h9 => entry (old ⟨t', h8, h9⟩) h8 h9⟩, .inr ⟨rfl,
        fun j => ⟨was, fun hj => ?_⟩, .inr ⟨k, rip, L, rfl, hu, h6, h7, fun j hj hj' => stay hj (other hj hj')⟩⟩⟩
      · by_cases h8 : j = k
        · subst h8
          have h9 := h.near j hu
          rw [h6] at h9 ⊢
          exact .of_loop h9.lap.1 h7.here
        · rw [stay h8 hj]
          exact h.near j (was hj)
      · by_cases h8 : j = k
        · exact h8 ▸ hu'
        · exact other h8 hj
    · have each : ∀ j, ∃ (g : Γ) (r : Ordinal.{0}) (f : Option Lap), (Up s' j → Near img os hw W G r f ⟨g, j⟩ (S' j) ∧
          ∀ t', s'.threads j = some t' → t'.done = false → img.decl.ctxOf t'.entry = some (tag g)) ∧
          (j ≠ k → s.threads j ≠ none → r = R.rank j) ∧ (Up s' j → j = k ∨ s.threads j = none → r < R.rank k) := by
        intro j
        by_cases hj : Up s' j
        · obtain ⟨t', h6, h7⟩ := id hj
          rcases h5 j t' h6 h7 with ⟨rfl, h8⟩ | ⟨h9, h10, h8⟩ | ⟨h9, h10, h8⟩
          · rcases h8 with rfl | ⟨g, r, f, h8, h9, _, h10⟩
            · cases (gone_done hs he h1 h6).symm.trans h7
            · refine ⟨g, r, f, fun _ => ⟨h8, fun t₁ h11 h12 => ?_⟩, fun h => absurd rfl h, fun _ _ =>
                h10.resolve_right fun h11 => hr ⟨hj, h11.2⟩⟩
              rw [h9 rfl]
              exact entry (by rw [h2]; exact nofun) h11 h12
          · rcases h8 with h8 | ⟨g, r, f, h8, _, h11, h12⟩
            · cases h8
            · refine ⟨g, r, f, fun _ => ⟨h8, fun t₁ h13 h14 => ?_⟩, fun _ h => absurd h10 h, fun _ _ =>
                h12.resolve_right fun h13 => h9 h13.1⟩
              have h15 := h11 h9
              rw [self' h13 h14] at h15
              exact h15
          · refine ⟨R.tale j, R.rank j, R.lap j, fun _ => ⟨?_, fun t₁ h11 h12 => entry h10 h11 h12⟩, fun _ _ => rfl,
              fun _ h => absurd h (not_or.mpr ⟨h9, h10⟩)⟩
            rw [h8]
            exact h.near j (ran_before hs he.calm h10 h6 h7)
        · exact ⟨R.tale j, R.rank j, none, fun h => absurd h hj, fun _ _ => rfl, fun h => absurd h hj⟩
      choose g r f h6 h7 h8 using each
      refine ⟨⟨g, r, f⟩, S', D', B', ⟨hk, fun j hj => (h6 j hj).1, fun j t' h9 h10 => (h6 j ⟨t', h9, h10⟩).2 t' h9 h10⟩,
        .inl ⟨k, Nat.lt_of_not_le fun h9 => ?_, _, Rates.of_up hu, fun b hb => ?_, fun j hj => ?_⟩⟩
      · cases (h.kept.few k h9).symm.trans h2
      · by_cases h9 : Up s' k
        · rw [Rates.of_up h9] at hb
          cases hb
          exact h8 k h9 (.inl rfl)
        · rw [Rates.of_down h9] at hb
          cases hb
      · by_cases h9 : s.threads j = none
        · have h10 : ¬ Up s j := fun ⟨_, h11, _⟩ => by cases h9.symm.trans h11
          refine .inr ⟨Rates.of_down h10, fun b hb => ?_⟩
          by_cases h11 : Up s' j
          · rw [Rates.of_up h11] at hb
            cases hb
            exact h8 j h11 (.inr h9)
          · rw [Rates.of_down h11] at hb
            cases hb
        · refine .inl ?_
          by_cases h10 : Up s j
          · rw [Rates.of_up h10, Rates.of_up (other hj h10)]
            exact congrArg some (h7 j hj h9)
          · rw [Rates.of_down h10, Rates.of_down fun ⟨t', h11, h12⟩ => h10 (ran_before hs he.calm h9 h11 h12)]

end Gabbro.Core.S.Ledger
