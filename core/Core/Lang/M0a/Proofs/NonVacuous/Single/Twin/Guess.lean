module

public import Core.Lang.M0a.Proofs.NonVacuous.Single.Twin.Stands

/-!
  Transient execution of no instruction: it chooses where to go on, and the choices a code that `Idles` leaves are those
  every such code leaves, on A (`guess_alike`) and on B (`guess_alikeB`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Twin

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

/-- Two instructions that differ in their registers and in plain lines at most. -/
def Same (i i' : Instr) : Prop :=
  plainLine i = true ∧ plainLine i' = true ∨ (∃ r r' t, i = .branch r t ∧ i' = .branch r' t) ∨
    (∃ t, i = .jump t ∧ i' = .jump t) ∨ i = .stop ∧ i' = .stop

/-- The lines a context may be taken to by a guess. -/
def near (j : Nat) : Bool := j ≤ 6 || j == 10 || j == 11

variable {F G : Five} {P Q : Code} {n : Nat} {hw : Hw}

theorem same_at (LP : Lines F P n) (LQ : Lines G Q n) {j : Nat} (hj : near j = true) :
    P.instr (n + j) = none ∧ Q.instr (n + j) = none ∧ j = 11 ∨
      ∃ i i', P.instr (n + j) = some i ∧ Q.instr (n + j) = some i' ∧ Same i i' ∧
        (∀ r t, i = .branch r t → j = 4 ∧ t = n + 6) ∧ ∀ t, i = .jump t → j = 5 := by
  match j, hj with
  | 0, _ => exact .inr ⟨_, _, LP.l0, LQ.l0, .inl ⟨rfl, rfl⟩, nofun, nofun⟩
  | 1, _ => exact .inr ⟨_, _, LP.l1, LQ.l1, .inl ⟨rfl, rfl⟩, nofun, nofun⟩
  | 2, _ => exact .inr ⟨_, _, LP.l2, LQ.l2, .inl ⟨rfl, rfl⟩, nofun, nofun⟩
  | 3, _ => exact .inr ⟨_, _, LP.l3, LQ.l3, .inl ⟨rfl, rfl⟩, nofun, nofun⟩
  | 4, _ => exact .inr ⟨_, _, LP.l4, LQ.l4, .inr (.inl ⟨_, _, _, rfl, rfl⟩),
      fun _ _ h => by cases h; exact ⟨rfl, rfl⟩, nofun⟩
  | 5, _ => exact .inr ⟨_, _, LP.l5, LQ.l5, .inr (.inr (.inl ⟨_, rfl, rfl⟩)), nofun, fun _ _ => rfl⟩
  | 6, _ =>
    obtain ⟨i, h1, h2⟩ := LP.l8
    obtain ⟨i', h3, h4⟩ := LQ.l8
    refine .inr ⟨i, i', h1, h3, .inl ⟨h2, h4⟩, fun r t h => ?_, fun t h => ?_⟩ <;> rw [h] at h2 <;> cases h2
  | 10, _ => exact .inr ⟨_, _, LP.l6, LQ.l6, .inr (.inr (.inr ⟨rfl, rfl⟩)), nofun, nofun⟩
  | 11, _ => exact .inl ⟨LP.l7, LQ.l7, rfl⟩
  | 7, h | 8, h | 9, h => cases h
  | j + 12, h =>
    simp only [near, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    omega

/-- What the instruction at an address allows a guess to be, on a core that follows the code. -/
def guess (o : Option Instr) (pc : Nat) : TChoice → Prop
  | .step => ∃ i, o = some i ∧ i.passable = false
  | .redirect pc' => (∃ r t, o = some (.branch r t) ∧ (pc' = t ∨ pc' = pc + 1)) ∨ ∃ t, o = some (.jump t) ∧ pc' = pc + 1
  | .pass => ∃ i, o = some i ∧ i.passable = true
  | _ => False

theorem dull_cases {i : Instr} (h : plainLine i = true) : (∃ r v, i = .const r v) ∨ (∃ r a b, i = .arith .lor r a b) ∨
    (∃ r a b, i = .arith .eq r a b) ∨ ∃ r, i = .assert r := by
  unfold plainLine at h
  split at h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact .inr (.inr (.inl ⟨_, _, _, rfl⟩))
  · exact .inr (.inr (.inr ⟨_, rfl⟩))
  · cases h

theorem Same.symm {i i' : Instr} (h : Same i i') : Same i' i :=
  h.imp And.symm (Or.imp (fun ⟨r, r', t, h, h'⟩ => ⟨r', r, t, h', h⟩) (Or.imp (fun ⟨t, h, h'⟩ => ⟨t, h', h⟩) And.symm))

theorem guess_same {i i' : Instr} (h : Same i i') {pc : Nat} {ch : TChoice} (h1 : guess (some i') pc ch) :
    guess (some i) pc ch := by
  cases ch with
  | step =>
    obtain ⟨_, h2, h3⟩ := h1
    cases h2
    refine ⟨i, rfl, ?_⟩
    rcases h with ⟨h, -⟩ | ⟨r, r', t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases dull_cases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    · rfl
    · rfl
    · exact h3
  | pass =>
    obtain ⟨_, h2, h3⟩ := h1
    cases h2
    refine ⟨i, rfl, ?_⟩
    rcases h with ⟨-, h⟩ | ⟨r, r', t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases dull_cases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h3
    · cases h3
    · cases h3
    · rfl
  | redirect pc' =>
    rcases h1 with ⟨r, t, h2, h3⟩ | ⟨t, h2, h3⟩ <;> cases h2
    · rcases h with ⟨-, h⟩ | ⟨r, r', t, rfl, h⟩ | ⟨t, rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
      exact .inl ⟨_, _, rfl, h3⟩
    · rcases h with ⟨-, h⟩ | ⟨r, r', t, rfl, h⟩ | ⟨t, rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
      exact .inr ⟨_, rfl, h3⟩
  | _ => exact h1

/-- The core follows the code. -/
structure Follows (hw : Hw) : Prop where
  code : hw.specFollowsCode = true
  rsb : hw.rsbSafe = true
  bhi : hw.bhiSafe = true

/-- An instruction such a line may hold. -/
def held (i : Instr) : Prop :=
  plainLine i = true ∨ (∃ r t, i = .branch r t) ∨ (∃ t, i = .jump t) ∨ i = .stop

theorem held_transient {i : Instr} (h : held i) (a b : Bool) : i.transient a b = true := by
  rcases h with h | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl
  · rcases dull_cases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  all_goals rfl

/-- The instructions a guess could take a value from. -/
def feeds : Instr → Prop
  | .load .. | .alloc .. | .allocS .. | .allocP .. | .switchDomain _ | .arith .div .. | .arith .mod .. => True
  | _ => False

theorem held_feeds {i : Instr} (h : held i) : ¬ feeds i := fun h1 => by
  rcases h with h | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | rfl
  · rcases dull_cases h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact h1
  all_goals exact h1

theorem Same.held {i i' : Instr} (h : Same i i') : held i ∧ held i' :=
  ⟨h.imp And.left (Or.imp (fun ⟨r, _, t, h, _⟩ => ⟨r, t, h⟩) (Or.imp (fun ⟨t, h, _⟩ => ⟨t, h⟩) And.left)),
    h.imp And.right (Or.imp (fun ⟨_, r, t, _, h⟩ => ⟨r, t, h⟩) (Or.imp (fun ⟨t, _, h⟩ => ⟨t, h⟩) And.right))⟩

variable {o : Option Instr} {code : Code} {c : Ctx} {fw : List (Loc × Nat)} {ch : TChoice}

/-- At such an instruction a choice fits on A where `guess` says so. -/
theorem fits_guess (H : Follows hw) (ho : ∀ i, o = some i → held i) {s : State} {l : Ctl} (hc : code.instr l.pc = o) :
    ch.Fits code hw s c fw l ↔ guess o l.pc ch := by
  have hn := fun i h => held_transient (ho i h) hw.specBarrier hw.specFollowsCode
  have no := fun i h => held_feeds (ho i h)
  cases ch with
  | step => exact ⟨fun ⟨i, h1, _, h3⟩ => ⟨i, hc.symm.trans h1, h3⟩, fun ⟨i, h1, h3⟩ => ⟨i, hc.trans h1, hn i h1, h3⟩⟩
  | pass =>
    refine ⟨fun ⟨i, h1, h3⟩ => ⟨i, hc.symm.trans h1, h3.elim id fun ⟨d, h⟩ => ?_⟩,
        fun ⟨i, h1, h3⟩ => ⟨i, hc.trans h1, .inl h3⟩⟩
    exact (no i (hc.symm.trans h1) (h ▸ trivial)).elim
  | redirect pc' =>
    show ((hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) → _) ↔ _
    rw [hc]
    exact ⟨fun h => h ⟨H.code, H.rsb, H.bhi⟩, fun h _ => h⟩
  | stale => exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | forward => exact ⟨fun ⟨_, _, _, _, _, _, _, _, h1, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | alloc =>
    refine ⟨fun h1 => ?_, False.elim⟩
    rcases h1 with ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ <;>
      exact no _ (hc.symm.trans h1) trivial
  | current => exact ⟨fun ⟨⟨_, _, _, _, _, _, h1⟩, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | regSample => exact ⟨fun ⟨⟨_, _, _, _, _, _, h1⟩, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | divStale =>
    refine ⟨fun ⟨⟨_, _, _, h1⟩, _⟩ => ?_, False.elim⟩
    rcases h1 with h1 | h1 <;> exact no _ (hc.symm.trans h1) trivial

/-- The same on B. -/
theorem fits_guessB (H : Follows hw) (ho : ∀ i, o = some i → held i) {x : Execution} {i : Nat} {t : TCtl}
    (hc : code.instr t.pc = o) : ch.FitsB x code hw c i fw t ↔ guess o t.pc ch := by
  have hn := fun i h => held_transient (ho i h) hw.specBarrier hw.specFollowsCode
  have no := fun i h => held_feeds (ho i h)
  cases ch with
  | step => exact ⟨fun ⟨i, h1, _, h3⟩ => ⟨i, hc.symm.trans h1, h3⟩, fun ⟨i, h1, h3⟩ => ⟨i, hc.trans h1, hn i h1, h3⟩⟩
  | pass =>
    refine ⟨fun ⟨i, h1, h3⟩ => ⟨i, hc.symm.trans h1, h3.elim id fun ⟨d, h⟩ => ?_⟩,
        fun ⟨i, h1, h3⟩ => ⟨i, hc.trans h1, .inl h3⟩⟩
    exact (no i (hc.symm.trans h1) (h ▸ trivial)).elim
  | redirect pc' =>
    show ((hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) → _) ↔ _
    rw [hc]
    exact ⟨fun h => h ⟨H.code, H.rsb, H.bhi⟩, fun h _ => h⟩
  | stale => exact ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | forward => exact ⟨fun ⟨_, _, _, _, _, _, _, _, h1, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | alloc =>
    refine ⟨fun h1 => ?_, False.elim⟩
    rcases h1 with ⟨_, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩ <;>
      exact no _ (hc.symm.trans h1) trivial
  | current => exact ⟨fun ⟨⟨_, _, _, _, _, _, h1⟩, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | regSample => exact ⟨fun ⟨⟨_, _, _, _, _, _, h1⟩, _⟩ => no _ (hc.symm.trans h1) trivial, False.elim⟩
  | divStale =>
    refine ⟨fun ⟨⟨_, _, _, h1⟩, _⟩ => ?_, False.elim⟩
    rcases h1 with h1 | h1 <;> exact no _ (hc.symm.trans h1) trivial

/-- **What one code guesses on A without an instruction, every other guesses too.** -/
theorem guess_alike (H : Follows hw) (LP : Lines F P n) (LQ : Lines G Q n) {s : State} {tl done : List (Ctx × Nat)}
    {m w w' ds : Nat} {t : Ctl} {sc : List TChoice} (h : Transient P hw s c tl done fw m t w w' ds sc) :
    m = 0 → ∀ j, near j = true → t.pc = n + j → w' = w ∧ ds = 0 ∧
      ∀ {s' : State} {t' : Ctl}, t'.pc = n + j → Transient Q hw s' c tl done fw 0 t' w w 0 sc := by
  induction h with
  | stop => exact fun _ _ _ _ => ⟨rfl, rfl, fun _ => .stop⟩
  | @redirect _ _ _ t _ _ _ _ pc' h1 _ ih =>
    intro hm j hj hp
    rcases same_at LP LQ hj with ⟨h2, -⟩ | ⟨i, i', h2, h3, h4, h5, h6⟩
    · rw [hp, h2] at h1
      rcases h1 ⟨H.code, H.rsb, H.bhi⟩ with ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
    · rw [hp, h2] at h1
      have h7 : guess (some i) (n + j) (.redirect pc') := h1 ⟨H.code, H.rsb, H.bhi⟩
      have h8 : ∃ k, near k = true ∧ pc' = n + k := by
        rcases h7 with ⟨r, t, h7, h8⟩ | ⟨t, h7, h8⟩ <;> cases h7
        · obtain ⟨rfl, rfl⟩ := h5 _ _ rfl
          exact h8.elim (fun h => ⟨6, rfl, h⟩) fun h => ⟨5, rfl, h⟩
        · cases h6 _ rfl
          exact ⟨6, rfl, h8⟩
      obtain ⟨k, h8, rfl⟩ := h8
      obtain ⟨a1, a2, a3⟩ := ih hm k h8 rfl
      refine ⟨a1, a2, fun hp' => .redirect _ (fun _ => ?_) (a3 rfl)⟩
      rw [hp', h3]
      exact guess_same h4.symm h7
  | @squash _ _ t _ ch _ h1 =>
    intro _ j hj hp
    refine ⟨rfl, rfl, fun hp' => .squash fun h7 => h1 ?_⟩
    rcases same_at LP LQ hj with ⟨h2, h3, -⟩ | ⟨i, i', h2, h3, h4, -⟩
    · rw [fits_guess (o := none) H (fun _ h => nomatch h) (hp' ▸ h3), hp'] at h7
      rw [fits_guess (o := none) H (fun _ h => nomatch h) (hp ▸ h2), hp]
      exact h7
    · rw [fits_guess H (fun _ h => by cases h; exact h4.held.2) (hp' ▸ h3), hp'] at h7
      rw [fits_guess H (fun _ h => by cases h; exact h4.held.1) (hp ▸ h2), hp]
      exact guess_same h4 h7
  | _ => exact fun h => Nat.noConfusion h

/-- **What one code guesses on B without an instruction, every other guesses too.** -/
theorem guess_alikeB (H : Follows hw) (LP : Lines F P n) (LQ : Lines G Q n)
    {x : Execution} {q : Nat} {done : List (Ctx × Nat)}
    {m w w' ds : Nat} {t : TCtl} {sc : List TChoice} (h : TransientB x P hw c q done fw m t w w' ds sc) :
    m = 0 → ∀ j, near j = true → t.pc = n + j → w' = w ∧ ds = 0 ∧
      ∀ {q' : Nat} {t' : TCtl}, t'.pc = n + j → TransientB x Q hw c q' done fw 0 t' w w 0 sc := by
  induction h with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl, fun _ => .done⟩
  | @redirect _ _ _ t _ _ _ _ pc' h1 _ ih =>
    intro hm j hj hp
    rcases same_at LP LQ hj with ⟨h2, -⟩ | ⟨i, i', h2, h3, h4, h5, h6⟩
    · rw [hp, h2] at h1
      rcases h1 ⟨H.code, H.rsb, H.bhi⟩ with ⟨_, _, h1, _⟩ | ⟨_, h1, _⟩ <;> cases h1
    · rw [hp, h2] at h1
      have h7 : guess (some i) (n + j) (.redirect pc') := h1 ⟨H.code, H.rsb, H.bhi⟩
      have h8 : ∃ k, near k = true ∧ pc' = n + k := by
        rcases h7 with ⟨r, t, h7, h8⟩ | ⟨t, h7, h8⟩ <;> cases h7
        · obtain ⟨rfl, rfl⟩ := h5 _ _ rfl
          exact h8.elim (fun h => ⟨6, rfl, h⟩) fun h => ⟨5, rfl, h⟩
        · cases h6 _ rfl
          exact ⟨6, rfl, h8⟩
      obtain ⟨k, h8, rfl⟩ := h8
      obtain ⟨a1, a2, a3⟩ := ih hm k h8 rfl
      refine ⟨a1, a2, fun hp' => .redirect _ (fun _ => ?_) (a3 rfl)⟩
      rw [hp', h3]
      exact guess_same h4.symm h7
  | @squash _ _ t _ ch _ h1 =>
    intro _ j hj hp
    refine ⟨rfl, rfl, fun hp' => .squash fun h7 => h1 ?_⟩
    rcases same_at LP LQ hj with ⟨h2, h3, -⟩ | ⟨i, i', h2, h3, h4, -⟩
    · rw [fits_guessB (o := none) H (fun _ h => nomatch h) (hp' ▸ h3), hp'] at h7
      rw [fits_guessB (o := none) H (fun _ h => nomatch h) (hp ▸ h2), hp]
      exact h7
    · rw [fits_guessB H (fun _ h => by cases h; exact h4.held.2) (hp' ▸ h3), hp'] at h7
      rw [fits_guessB H (fun _ h => by cases h; exact h4.held.1) (hp ▸ h2), hp]
      exact guess_same h4 h7
  | _ => exact fun h => Nat.noConfusion h

end Gabbro.Core.Lang.M0a.Twin
