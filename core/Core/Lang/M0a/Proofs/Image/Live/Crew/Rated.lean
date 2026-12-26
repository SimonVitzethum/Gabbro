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

/-- How an instruction at the place of `σ` changes where its thread stands at each lock: nothing, or it takes the lock,
    or gives it back; and one that shows nothing may enter the queue, or learn that the thread is served. -/
def Shifts (img : SImage) (σ τ : Sight) : Prop := ∀ l,
  (τ.stand l = σ.stand l ∧ (∀ r, img.ann σ.t.rip ≠ some (.acquire l r)) ∧ img.ann σ.t.rip ≠ some (.release l)) ∨
    (τ.stand l = .holds ∧ ∃ r, img.ann σ.t.rip = some (.acquire l r)) ∨
    (τ.stand l = .out ∧ img.ann σ.t.rip = some (.release l)) ∨
    Silent img σ ∧ (σ.stand l = .out ∧ (∃ v, τ.stand l = .waits v) ∨ (∃ v, σ.stand l = .waits v) ∧ τ.stand l = .turn)

/-- After its next instruction a thread stands at the locks as the instruction says, and one it starts in no queue. -/
theorem Case.shifts {P : How → Nat → Sight → Prop} (h : Case img os hw W P k σ) :
    Case img os hw W (fun w j τ => P w j τ ∧ (j = k → Shifts img σ τ) ∧ (j ≠ k → ∀ l, τ.stand l = .out)) k σ := by
  have same : ∀ {τ : Sight}, τ.stand = σ.stand → Quiet (img.ann σ.t.rip) →
      (k = k → Shifts img σ τ) ∧ (k ≠ k → ∀ l, τ.stand l = .out) := fun h1 h2 =>
    ⟨fun _ l => .inl ⟨congrFun h1 l, fun r h3 => (h2 _ h3).2.1 l r rfl, fun h3 => (h2 _ h3).2.2.1 l rfl⟩,
      fun h => absurd rfl h⟩
  have mute : img.ann σ.t.rip = none → Quiet (img.ann σ.t.rip) := fun h1 => by rw [h1]; exact nofun
  -- an instruction that shows nothing and moves the thread at one lock
  have move : ∀ {τ : Sight} {i l st}, img.ann σ.t.rip = none → img.code σ.t.rip = some i → i ≠ .syscall →
      τ.stand = Function.update σ.stand l st →
      (σ.stand l = .out ∧ (∃ v, st = .waits v) ∨ (∃ v, σ.stand l = .waits v) ∧ st = .turn) →
      (k = k → Shifts img σ τ) ∧ (k ≠ k → ∀ l, τ.stand l = .out) := fun {τ i l st} h1 h2 h3 h4 h5 => by
    refine ⟨fun _ l' => ?_, fun h => absurd rfl h⟩
    by_cases hl : l' = l
    · subst hl
      have h6 : τ.stand l' = st := by rw [h4]; exact Function.update_self ..
      exact .inr (.inr (.inr ⟨⟨h1, fun h => h3 (Option.some.inj (h2.symm.trans h))⟩, by rw [h6]; exact h5⟩))
    · refine .inl ⟨by rw [h4]; exact Function.update_of_ne hl _ _, ?_⟩
      rw [h1]
      exact ⟨fun _ => nofun, nofun⟩
  cases h with
  | step h1 h2 h0 h3 h4 h5 => exact .step h1 h2 h0 h3 h4 fun a b c d => ⟨h5 a b c d, same rfl h4⟩
  | look h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .look h1 h2 h3 h4 h5 h6 h7 ⟨h8, move h7 h1 nofun rfl (.inr ⟨⟨_, h6⟩, rfl⟩)⟩ fun a b c =>
      ⟨h9 a b c, same rfl (mute h7)⟩
  | enter h1 h2 h3 h4 h5 h6 =>
    exact .enter h1 h2 h3 h4 h5 fun a b c => ⟨h6 a b c, move h5 h1 nofun rfl (.inl ⟨h4, _, rfl⟩)⟩
  | @take l i h1 h2 h0 h3 h4 h5 h6 h7 =>
    refine .take h1 h2 h0 h3 h4 h5 h6 fun a b c d e f => ⟨h7 a b c d e f, fun _ l' => ?_, fun h => absurd rfl h⟩
    by_cases hl : l' = l
    · subst hl
      exact .inr (.inl ⟨Function.update_self .., _, h4⟩)
    · refine .inl ⟨Function.update_of_ne hl _ _, fun r h8 => ?_, by rw [h4]; exact nofun⟩
      cases h4.symm.trans h8
      exact hl rfl
  | @leave l o d h1 h2 h3 h4 h5 h0 h6 =>
    refine .leave h1 h2 h3 h4 h5 h0 fun a b c => ⟨h6 a b c, fun _ l' => ?_, fun h => absurd rfl h⟩
    by_cases hl : l' = l
    · subst hl
      exact .inr (.inr (.inl ⟨Function.update_self .., h4⟩))
    · refine .inl ⟨Function.update_of_ne hl _ _, by rw [h4]; exact fun _ => nofun, fun h8 => ?_⟩
      cases h4.symm.trans h8
      exact hl rfl
  | call h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 =>
    exact .call h1 h2 h3 h4 h0 h5 h6 (fun a b => ⟨h7 a b, same rfl h6⟩) (fun a => ⟨h8 a, same rfl h6⟩) fun a b =>
      ⟨h9 a b, same rfl h6⟩
  | exit h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 h10 => exact .exit h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 ⟨h10, same rfl h6⟩
  | spawn Q R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .spawn Q R h1 h2 h3 h4 h5 h6 h7 (fun a b c d e f => ⟨h8 a b c d e f, same rfl h6⟩)
      (fun a b c d e f g => ⟨h9 a b c d e f g, same rfl h6⟩)
      (fun a b c d e f => ⟨h10 a b c d e f, fun h => absurd h e, fun _ _ => rfl⟩) h11
  | join h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 h10 =>
    refine .join h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 fun a b c d e f g => ⟨h10 a b c d e f g, fun _ l => .inl ⟨rfl, ?_⟩,
      fun h => absurd rfl h⟩
    rw [h6.1]
    exact ⟨fun _ => nofun, nofun⟩
  | map h1 h2 h3 h4 h5 h6 h7 h0 h8 h9 =>
    exact .map h1 h2 h3 h4 h5 h6 h7 h0 (fun a b c d e f g i j k => ⟨h8 a b c d e f g i j k, same rfl h7⟩)
      fun a b c => ⟨h9 a b c, same rfl h7⟩
  | unmap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .unmap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun a b => ⟨h12 a b, same rfl h10⟩) ⟨h13, same rfl h10⟩

/-- How the tale `g` of the thread that sees `σ` goes on to `g'`, where the thread goes on in the way `w`
    and sees `τ`. -/
def Trail.Leads (G : Trail Γ) (img : SImage) (g : Γ) (σ : Sight) (w : How) (τ : Sight) (g' : Γ) : Prop :=
  G.link g σ w τ g' ∨ G.Rests img g σ ∧ w = .on ∧ g' = g

/-- Where a thread `j` stands after thread `k` went on in the way `w`. -/
def Fates (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (R : Rates Γ) (S : Nat → Sight)
    (k : Nat) (w : How) (j : Nat) (τ : Sight) : Prop :=
  ((j = k → Shifts img (S k) τ) ∧ (j ≠ k → ∀ l, τ.stand l = .out)) ∧
    ∃ g, (j = k → G.Leads img (R.tale k) (S k) w τ g) ∧ (j ≠ k → G.born (R.tale k) (S k) j τ g) ∧
      (w = .gone ∨ ∃ r f, Near img os hw W G r f ⟨g, j⟩ τ ∧
        (r < R.rank k ∨ j = k ∧ g = R.tale k ∧ ∃ L, R.lap k = some L ∧ L.Turns (S k) τ))

theorem Rated.fates (T : Tagged img os hw W G tag) (h : Rated tr img os hw W G tag R S D B s) (hk : Up s k) :
    Case img os hw W (Fates img os hw W G R S k) k (S k) ∧
      (img.code (S k).t.rip = some .syscall → os.blocks ((S k).t.reg .rax) (S k).t.args = false) := by
  obtain ⟨P, h1, h2⟩ := (h.near k hk).leads
  refine ⟨h1.case.shifts.mono fun w j τ ⟨h3, h0⟩ => ⟨h0, ?_⟩, T.awake h1⟩
  obtain ⟨g, h4, h5⟩ := h3
  refine ⟨g, fun hj => ?_, fun hj => ?_, ?_⟩
  · exact h5.elim And.right fun h6 => absurd hj h6.1
  · exact h5.elim (fun h6 => absurd h6.1 hj) And.right
  · by_cases hw : w = .gone
    · exact .inl hw
    obtain ⟨r', f', h6, h7⟩ := h2 _ _ (h4 hw)
    exact .inr ⟨r', f', h6, h7.imp id fun ⟨h8, _, _, h9⟩ =>
      ⟨congrArg Walk.thread h8, congrArg Walk.tale h8, h9⟩⟩

/-- What the event `e` makes of the tales `γ` and the sights `S` of the threads. -/
inductive Carried (G : Trail Γ) (img : SImage) (os : Os) (s : SState) (e : SEv) (s' : SState)
    (γ : Nat → Γ) (S : Nat → Sight)
    (S' : Nat → Sight) : (Nat → Γ) → Prop
  | idle : howOf os e = none → (∀ j, Up s' j → S' j = S j) → Carried G img os s e s' γ S S' γ
  | step {γ' : Nat → Γ} {k : Nat} {w : How} : howOf os e = some (k, w) → Up s k →
      (∀ j, j ≠ k → s.threads j ≠ none → γ' j = γ j) → (∀ j, j ≠ k → Up s j → S' j = S j) →
      (w = .gone → G.Leads img (γ k) (S k) .gone (S k) (γ' k)) →
      (Up s' k → Shifts img (S k) (S' k) ∧ G.Leads img (γ k) (S k) w (S' k) (γ' k)) →
      (∀ j, j ≠ k → s.threads j = none → Up s' j → (∀ l, (S' j).stand l = .out) ∧ G.born (γ k) (S k) j (S' j) (γ' j)) →
      Carried G img os s e s' γ S S' γ'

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
      (Drops (2 ^ 64 - 1) (R'.of s') (R.of s) ∨ R' = R ∧ Rests R os s e s' S S') ∧
      Carried G img os s e s' R.tale S S' R'.tale ∧ Booked tr img os W B s e B' s' := by
  classical
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have self : ∀ {k t}, s.threads k = some t → t.done = false → (S k).t = norm t := fun h1 h2 =>
    (h.kept.sees _ hon.back.1 _ _ h1 h2).self
  obtain ⟨S', D', B', hk, hm, hbk⟩ := h.kept.goes E hs he (T := Fates img os hw W G R S)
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
        cases h1.symm.trans h3)).1⟩⟩, .idle h1 fun j hj => (up hj).1, hbk⟩
    · rw [(up hj).1]
      exact h.near j (up hj).2
    · obtain ⟨_, t, h5, _⟩ := h2 j t' h3 h4
      exact entry (by rw [h5]; exact nofun) h3 h4
  | @step k t w h1 h2 h3 h4 h5 =>
    have hu : Up s k := ⟨t, h2, h3⟩
    have other : ∀ {j}, j ≠ k → Up s j → Up s' j := fun hj h6 => down h6 fun w' h7 => by
      cases h1.symm.trans h7
      exact hj rfl
    have live : Up s' k → w ≠ .gone := fun ⟨t', h6, h7⟩ hw => by
      subst hw
      cases (gone_done hs he h1 h6).symm.trans h7
    have mine : Up s' k → Fates img os hw W G R S k w k (S' k) := fun ⟨t', h6, h7⟩ => by
      rcases h5 k t' h6 h7 with ⟨_, h8⟩ | ⟨h9, _⟩ | ⟨h9, _⟩
      · exact h8
      · exact absurd rfl h9
      · exact absurd rfl h9
    by_cases hr : Up s' k ∧ G.Leads img (R.tale k) (S k) w (S' k) (R.tale k) ∧
        ∃ L, R.lap k = some L ∧ L.Turns (S k) (S' k)
    · obtain ⟨hu', hld, L, h6, h7⟩ := hr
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
        fun j => ⟨was, fun hj => ?_⟩, .inr ⟨k, rip, L, rfl, hu, h6, h7, fun j hj hj' => stay hj (other hj hj')⟩⟩,
        .step h1 hu (fun _ _ _ => rfl) (fun j hj hj' => stay hj (other hj hj')) (fun h8 => absurd h8 (live hu'))
          (fun _ => ⟨(mine hu').1.1 rfl, hld⟩) fun j _ h8 h9 => absurd h8 (old h9), hbk⟩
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
          (j ≠ k → s.threads j ≠ none → r = R.rank j ∧ g = R.tale j) ∧
          (Up s' j → j = k ∨ s.threads j = none → r < R.rank k) ∧
          (j = k → (w = .gone → G.Leads img (R.tale k) (S k) .gone (S k) g) ∧
            (Up s' k → Shifts img (S k) (S' k) ∧ G.Leads img (R.tale k) (S k) w (S' k) g)) ∧
          (j ≠ k → s.threads j = none → Up s' j → (∀ l, (S' j).stand l = .out)
            ∧ G.born (R.tale k) (S k) j (S' j) g) := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          by_cases hj : Up s' j
          · obtain ⟨t', h6, h7⟩ := id hj
            obtain ⟨⟨h8, _⟩, g, h9, _, h10 | ⟨r, f, h10, h11⟩⟩ := mine hj
            · exact absurd h10 (live hj)
            · have h12 := h9 rfl
              refine ⟨g, r, f, fun _ => ⟨h10, fun t₁ h13 h14 => ?_⟩, fun h => absurd rfl h, fun _ _ =>
                h11.resolve_right fun ⟨_, h13, h14⟩ => hr ⟨hj, h13 ▸ h12, h14⟩,
                 fun _ => ⟨fun h13 => absurd h13 (live hj),
                  fun _ => ⟨h8 rfl, h12⟩⟩, fun h => absurd rfl h⟩
              rw [show tag g = tag (R.tale j) from h12.elim T.link fun h => congrArg tag h.2.2]
              exact entry (by rw [h2]; exact nofun) h13 h14
          · by_cases hw : w = .gone
            · obtain ⟨_, g, h6, _⟩ := h4 hw
              exact ⟨g, R.rank j, none, fun h => absurd h hj, fun h => absurd rfl h, fun h => absurd h hj,
                 fun _ => ⟨fun _ =>
                h6 rfl, fun h => absurd h hj⟩, fun h => absurd rfl h⟩
            · exact ⟨R.tale j, R.rank j, none, fun h => absurd h hj, fun h => absurd rfl h, fun h => absurd h hj,
               fun _ =>
                ⟨fun h => absurd h hw, fun h => absurd h hj⟩, fun h => absurd rfl h⟩
        · by_cases hj : Up s' j
          · obtain ⟨t', h6, h7⟩ := id hj
            rcases h5 j t' h6 h7 with ⟨h8, _⟩ | ⟨h9, h10, ⟨_, h8⟩, g, _, h11, h12⟩ | ⟨h9, h10, h8⟩
            · exact absurd h8 hjk
            · rcases h12 with h12 | ⟨r, f, h12, h13⟩
              · cases h12
              · refine ⟨g, r, f, fun _ => ⟨h12, fun t₁ h14 h15 => ?_⟩, fun _ h => absurd h10 h, fun _ _ =>
                  h13.resolve_right fun h14 => h9 h14.1, fun h => absurd h h9, fun _ _ _ => ⟨h8 h9, h11 h9⟩⟩
                have h16 := T.born (h11 h9)
                rw [self' h14 h15] at h16
                exact h16
            · refine ⟨R.tale j, R.rank j, R.lap j, fun _ => ⟨?_, fun t₁ h11 h12 => entry h10 h11 h12⟩, fun _ _ => ⟨rfl,
                rfl⟩, fun _ h => absurd h (not_or.mpr ⟨h9, h10⟩), fun h => absurd h h9, fun _ h => absurd h h10⟩
              rw [h8]
              exact h.near j (ran_before hs he.calm h10 h6 h7)
          · exact ⟨R.tale j, R.rank j, none, fun h => absurd h hj, fun _ _ => ⟨rfl, rfl⟩, fun h => absurd h hj,
              fun h => absurd h hjk, fun _ _ h => absurd h hj⟩
      choose g r f h6 h7 h8 h0 h00 using each
      refine ⟨⟨g, r, f⟩, S', D', B', ⟨hk, fun j hj => (h6 j hj).1, fun j t' h9 h10 => (h6 j ⟨t', h9, h10⟩).2 t' h9 h10⟩,
        .inl ⟨k, Nat.lt_of_not_le fun h9 => ?_, _, Rates.of_up hu, fun b hb => ?_, fun j hj => ?_⟩, .step h1 hu
          (fun j a b => (h7 j a b).2) (fun j a b => ?_) (h0 k rfl).1 (h0 k rfl).2 h00, hbk⟩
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
            exact congrArg some (h7 j hj h9).1
          · rw [Rates.of_down h10, Rates.of_down fun ⟨t', h11, h12⟩ => h10 (ran_before hs he.calm h9 h11 h12)]
      · obtain ⟨t', h9, h10⟩ := other a b
        obtain ⟨u, h11, _⟩ := b
        rcases h5 j t' h9 h10 with ⟨h12, _⟩ | ⟨_, h12, _⟩ | ⟨_, _, h12⟩
        · exact absurd h12 a
        · cases h12.symm.trans h11
        · exact h12

end Gabbro.Core.S.Ledger
