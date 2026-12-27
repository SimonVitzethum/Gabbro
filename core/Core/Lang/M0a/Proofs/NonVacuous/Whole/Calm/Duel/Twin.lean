module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Lane
public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Story

/-
  A program of two contexts, each on its lane (`Duo`), on hardware where nothing happens but what it does: every state
  of a run has the two threads on their lanes (`Twin`), or the program has ended (`Ended`), if no store waits in a
  buffer that takes another one (`Twin.step`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The image is a program of two contexts: the first starts the second one at instruction `c` of its lane, each stores
    the word the other one reads, and neither makes another call but its last. -/
structure Duo (A B : Lane) (c : Nat) (img : S.SImage) : Prop where
  fitA : A.Fit img
  fitB : B.Fit img
  zero : A.base = 0
  farA : A.far = B.own
  farB : B.far = A.own
  call : A.code[c]? = some .syscall
  calls : ∀ a, a < A.last → A.code[a]? = some .syscall → a = c
  mute : ∀ a, a < B.last → B.code[a]? ≠ some .syscall
  start : c < A.last
  leads : ∃ K sp, A.know c = some K ∧ regWord K.regs .rdi = some B.base ∧ regWord K.regs .rsi = some sp ∧
    regWord K.regs .rdx = some 0 ∧ B.lore = ⟨[(.rsp, some (S.word sp))], none⟩
  blank : A.lore = ⟨[], none⟩
  ctxA : img.decl.ctxOf (0, 0) = some 0
  ctxB : img.decl.ctxOf (B.base, 0) = some 1

/-- Every thread has ended. -/
def Ended (s : S.SState) : Prop := ∀ j t, s.threads j = some t → t.done = true

/-- The first thread stands at instruction `a` of its lane, the second one, once it is started, at instruction `b`. -/
structure Twin (A B : Lane) (c : Nat) (s : S.SState) (a b : Nat) : Prop where
  first : ∃ t, s.threads 0 = some t ∧ t.entry = (0, 0) ∧ A.At t s.mem a
  second : (s.threads 1 = none ∧ b = 0 ∧ a ≤ c) ∨
    ∃ u, s.threads 1 = some u ∧ u.entry = (B.base, 0) ∧ B.At u s.mem b ∧ c < a
  rest : ∀ j, s.threads (j + 2) = none
  quiet : s.stopping = []

section call

variable {k n r : Nat} {c : S.OsContract} {hw : S.SHw} {s : S.SState} {t : S.Thread}

/-- What a call that starts a thread or ends its own leaves, but for the threads of others. -/
theorem call_shape (hn : t.reg .rax = n) (h : n = 3 ∨ n = 4) :
    (S.callState (hostFor c) hw s k t r []).mem = s.mem ∧
    (S.callState (hostFor c) hw s k t r []).stopping = s.stopping ∧
    ∃ u, (S.callState (hostFor c) hw s k t r []).threads k = some u ∧ u.entry = t.entry ∧ u.buf = t.buf ∧
      u.done = decide (n = 4) ∧ u.blocked = false ∧ u.rip = t.rip + 1 ∧ u.reg .rax = S.word r ∧
      ∀ q, q ≠ .rax → q ≠ .rcx → q ≠ .r11 → u.reg q = S.word (t.reg q) := by
  have e1 : (hostFor c).maps n t.args r = none := if_neg (by omega)
  have e2 : (hostFor c).unmaps n t.args = none := if_neg (by omega)
  have e3 : s.stopped (hostFor c) k t = none := by
    unfold S.SState.stopped
    rw [hn, show (hostFor c).stops n t.args = none from if_neg (by omega)]
  unfold S.callState
  dsimp only
  rw [hn, e1, e2, e3]
  refine ⟨rfl, rfl, _, if_pos rfl, rfl, List.append_nil _, rfl, rfl, rfl, rfl, fun q h1 h2 h3 => ?_⟩
  show (if q = .r11 then _ else if q = .rcx then _ else if q = .rax then _ else S.word (t.reg q)) = _
  rw [if_neg h3, if_neg h2, if_neg h1]

theorem call_leaves (hn : t.reg .rax = 4) (j : Nat) (hj : j ≠ k) :
    (S.callState (hostFor c) hw s k t r []).threads j = s.threads j := by
  unfold S.callState
  dsimp only
  rw [hn, if_neg hj, show (hostFor c).spawn s.hist 4 t.args = none from rfl]

/-- The thread a call starts takes the first free number. -/
theorem call_starts (hn : t.reg .rax = 3) (j : Nat) (hj : j ≠ k) :
    (S.callState (hostFor c) hw s k t r []).threads j =
      if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
        some ⟨t.args.getD 0 0, fun q => if q = .rsp then S.word (t.args.getD 1 0) else S.word 0,
          ⟨false, false, false, false, false, false⟩, [], false, (t.args.getD 0 0, t.args.getD 2 0), false⟩
      else s.threads j := by
  unfold S.callState
  dsimp only
  rw [hn, if_neg hj, show (hostFor c).spawn s.hist 3 t.args = some (t.args.getD 0 0, t.args.getD 1 0) from rfl]
  rfl

end call

section step

variable {A B : Lane} {c a b : Nat} {img : S.SImage} {o : S.OsContract} {hw : S.SHw} {s s' : S.SState} {e : S.SEv}

theorem Twin.who (T : Twin A B c s a b) {k : Nat} {t : S.Thread} (h : s.threads k = some t) : k = 0 ∨ k = 1 := by
  match k with
  | 0 => exact .inl rfl
  | 1 => exact .inr rfl
  | k + 2 =>
    rw [T.rest k] at h
    cases h

/-- The thread that acts: its place, and what changes with it. -/
theorem Twin.at₀ (T : Twin A B c s a b) {t : S.Thread} (h : s.threads 0 = some t) :
    t.entry = (0, 0) ∧ A.At t s.mem a := by
  obtain ⟨t', h1, h2⟩ := T.first
  cases h.symm.trans h1
  exact h2

theorem Twin.at₁ (T : Twin A B c s a b) {t : S.Thread} (h : s.threads 1 = some t) :
    t.entry = (B.base, 0) ∧ B.At t s.mem b ∧ c < a := by
  rcases T.second with ⟨h1, -⟩ | ⟨t', h1, h2⟩
  · rw [h1] at h
    cases h
  · cases h.symm.trans h1
    exact h2

/-- Nothing the lanes speak of changes. -/
theorem Twin.same (T : Twin A B c s a b) (h : s'.threads = s.threads) (h1 : s'.mem = s.mem)
    (h2 : s'.stopping = s.stopping) : Twin A B c s' a b := by
  refine ⟨?_, ?_, fun j => ?_, h2.trans T.quiet⟩
  · rw [h, h1]
    exact T.first
  · rw [h, h1]
    exact T.second
  · rw [h]
    exact T.rest j

/-- The first thread moves on its lane; the memory is good for the second one. -/
theorem Twin.first' (T : Twin A B c s a b) {u : S.Thread} {a' : Nat} (h : ∀ j, s'.threads j = if j = 0 then some u else
    s.threads j) (h1 : s'.stopping = s.stopping) (h2 : u.entry = (0, 0)) (h3 : A.At u s'.mem a')
    (h4 : ∀ v, s.threads 1 = some v → B.At v s.mem b → B.At v s'.mem b) (h5 : a ≤ a')
    (h6 : s.threads 1 = none → a' ≤ c) : Twin A B c s' a' b := by
  refine ⟨⟨u, h 0, h2, h3⟩, ?_, fun j => (h (j + 2)).trans (T.rest j), h1.trans T.quiet⟩
  rw [show s'.threads 1 = s.threads 1 from h 1]
  rcases T.second with ⟨h7, h8, -⟩ | ⟨v, h7, h8, h9, h10⟩
  · exact .inl ⟨h7, h8, h6 h7⟩
  · exact .inr ⟨v, h7, h8, h4 v h7 h9, Nat.lt_of_lt_of_le h10 h5⟩

/-- So does the second one. -/
theorem Twin.second' (T : Twin A B c s a b) {u v : S.Thread} {b' : Nat} (hu : s.threads 1 = some v)
    (h : ∀ j, s'.threads j = if j = 1 then some u else s.threads j) (h1 : s'.stopping = s.stopping)
    (h2 : u.entry = (B.base, 0)) (h3 : B.At u s'.mem b')
    (h4 : ∀ w, s.threads 0 = some w → A.At w s.mem a → A.At w s'.mem a) : Twin A B c s' a b' := by
  obtain ⟨t, h5, h6, h7⟩ := T.first
  exact ⟨⟨t, (h 0).trans h5, h6, h4 t h5 h7⟩, .inr ⟨u, h 1, h2, h3, (T.at₁ hu).2.2⟩,
    fun j => (h (j + 2)).trans (T.rest j), h1.trans T.quiet⟩

/-- The start of the program. -/
theorem Twin.start (D : Duo A B c img) : Twin A B c (S.SState.start (hostFor o)) 0 0 := by
  refine ⟨⟨_, rfl, rfl, ⟨Nat.zero_le _, fun _ => ⟨rfl, D.zero.symm, _, rfl, ?_⟩, nofun, nofun⟩, nofun⟩,
    .inl ⟨rfl, rfl, Nat.zero_le _⟩, fun _ => rfl, rfl⟩
  rw [D.blank]
  exact ⟨nofun, nofun⟩

/-- At a call the number says which of the two it is. -/
theorem Twin.number (D : Duo A B c img) (T : Twin A B c s a b) {k : Nat} {t : S.Thread} (h : s.threads k = some t)
    (h1 : t.done = false) (h2 : img.code t.rip = some .syscall) :
    t.reg .rax = 4 ∨ k = 0 ∧ a = c ∧ t.reg .rax = 3 := by
  rcases T.who h with rfl | rfl
  · obtain ⟨h3, ⟨-, -, h4⟩ | ⟨h4, K, K', -, h5, h6⟩⟩ := (T.at₀ h).2.code D.fitA h1 h2
    · exact .inl h4
    · refine .inr ⟨rfl, D.calls a h4 h3, ?_⟩
      unfold learn at h6
      dsimp only at h6
      split at h6
      · rename_i h7
        exact h5.regs _ _ h7
      · cases h6
  · obtain ⟨h3, ⟨-, -, h4⟩ | ⟨h4, -⟩⟩ := (T.at₁ h).2.1.code D.fitB h1 h2
    · exact .inl h4
    · exact absurd h3 (D.mute b h4)

/-- The first context starts the second one. -/
theorem Twin.starts (D : Duo A B c img) (T : Twin A B c s a b) {t : S.Thread} (h : s.threads 0 = some t)
    (h1 : t.done = false) (h2 : img.code t.rip = some .syscall) (h3 : t.reg .rax = 3) (ha : a = c)
    (hb : t.buf = []) : Twin A B c (S.callState (hostFor o) hw s 0 t 1 []) (a + 1) 0 := by
  subst ha
  obtain ⟨h4, h5⟩ := T.at₀ h
  have h0 : s.threads 1 = none := by
    rcases T.second with ⟨h6, -⟩ | ⟨-, -, -, -, h6⟩
    · exact h6
    · exact absurd h6 (Nat.lt_irrefl _)
  obtain ⟨h6, h7⟩ := h5.code D.fitA h1 h2
  obtain ⟨h8, h9, K₀, h10, -⟩ := h5.runs h1
  obtain ⟨K, K', h11, h12, h13⟩ := (h7.resolve_left fun h => Nat.lt_irrefl _ (h.1 ▸ D.start)).2
  obtain ⟨K₁, sp, h14, h15, h16, h17, h18⟩ := D.leads
  cases h11.symm.trans h14
  obtain ⟨m1, m2, u, u1, u2, u3, u4, u5, u6, u7, u8⟩ := call_shape (c := o) (hw := hw) (s := s) (k := 0) (r := 1) h3
    (.inl rfl)
  have w1 := call_starts (c := o) (hw := hw) (s := s) (k := 0) (r := 1) h3 1 Nat.one_ne_zero
  have w2 := fun j => call_starts (c := o) (hw := hw) (s := s) (k := 0) (r := 1) h3 (j + 2) (Nat.succ_ne_zero _)
  generalize S.callState (hostFor o) hw s 0 t 1 [] = s' at m1 m2 u1 w1 w2
  rw [if_pos ⟨by rw [h0]; rfl, fun j hj => by obtain rfl := Nat.lt_one_iff.mp hj; rw [h]; rfl⟩] at w1
  have e1 : t.args.getD 0 0 = B.base := h12.regs _ _ h15
  have e2 : t.args.getD 1 0 = sp := h12.regs _ _ h16
  have e3 : t.args.getD 2 0 = 0 := h12.regs _ _ h17
  rw [e1, e2, e3] at w1
  refine ⟨⟨u, u1, u2.trans h4, ⟨D.start, fun _ => ⟨u5, by rw [u6, h9]; rfl, K', Lane.know_next h6 h11 h13, ?_⟩,
    by rw [u3, hb]; nofun, fun h => ?_⟩, fun h => ?_⟩, .inr ⟨_, w1, rfl, ⟨⟨Nat.zero_le _,
      fun _ => ⟨rfl, rfl, _, rfl, ?_⟩, nofun, nofun⟩, nofun⟩, Nat.lt_succ_self _⟩, fun j => ?_, m2.trans T.quiet⟩
  · unfold learn at h13
    dsimp only at h13
    split at h13
    · cases h13
      refine ⟨fun q v hq => ?_, nofun⟩
      have hq : (if S.GReg.r11 = q then none else if S.GReg.rcx = q then none else if S.GReg.rax = q then some 1 else
        regWord (K.regs.map fun x => (x.1, x.2.map S.word)) q) = some v := hq
      split at hq
      · cases hq
      split at hq
      · cases hq
      split at hq
      · rename_i h20
        cases hq
        rw [← h20, u7]
        rfl
      rename_i n1 n2 n3
      rw [u8 q (Ne.symm n3) (Ne.symm n2) (Ne.symm n1)]
      have go : ∀ l : List (S.GReg × Option Nat), regWord (l.map fun x => (x.1, x.2.map S.word)) q =
          (regWord l q).map S.word := fun l => by
        induction l with
        | nil => rfl
        | cons x l ih =>
          show (if x.1 = q then _ else _) = Option.map S.word (if x.1 = q then _ else _)
          split
          · rfl
          · exact ih
      rw [go] at hq
      obtain ⟨w, h20, rfl⟩ := Option.map_eq_some_iff.mp hq
      rw [h12.regs _ _ h20]
    · cases h13
  · rw [m1, u3]
    refine h5.sent ((Nat.lt_succ_iff_lt_or_eq.mp h).resolve_right fun h => ?_)
    obtain ⟨_, _, h20⟩ := D.fitA.first
    rw [h, h6] at h20
    cases h20
  · rw [m1]
    refine h5.past ((Nat.lt_succ_iff_lt_or_eq.mp h).resolve_right fun h => ?_)
    obtain ⟨_, _, h20⟩ := D.fitA.second
    rw [h, h6] at h20
    cases h20
  · rw [h18]
    refine ⟨fun q v hq => ?_, nofun⟩
    have hq : (if S.GReg.rsp = q then some (S.word sp) else none) = some v := hq
    split at hq
    · rename_i h20
      cases hq
      exact if_pos h20.symm
    · cases hq
  · rw [w2, if_neg fun h => ?_, T.rest]
    have h := h.2 1 (Nat.succ_lt_succ (Nat.succ_pos _))
    rw [h0] at h
    cases h

/-- The state behind a step, and how far each thread came with it. -/
def Moved (A B : Lane) (c a b : Nat) (e : S.SEv) (s' : S.SState) : Prop := Ended s' ∨ ∃ a' b', Twin A B c s' a' b' ∧
  a ≤ a' ∧ b ≤ b' ∧ (∀ r, e = .exec 0 r → a < a') ∧ ∀ r, e = .exec 1 r → b < b'

theorem Moved.stays (T : Twin A B c s' a b) (h : ∀ k r, e ≠ .exec k r) : Moved A B c a b e s' :=
  .inr ⟨a, b, T, Nat.le_refl _, Nat.le_refl _, fun r h1 => absurd h1 (h 0 r), fun r h1 => absurd h1 (h 1 r)⟩

/-- **A step on quiet hardware leaves the threads on their lanes**, or it ends the program. -/
theorem Twin.step (D : Duo A B c img) (Q : QuietHw hw) (he : envOf e = none) (T : Twin A B c s a b)
    (h : S.SStep img.code (hostFor o) hw s e s')
    (hd : ∀ k r w q t, e = .exec k r → img.code r = some (.store w q) → s.threads k = some t → t.buf = []) :
    Moved A B c a b e s' := by
  have un : ∀ {P : Prop}, hw.noUndeclaredAccess = false → P := fun h => by
    rw [Q.own.und] at h
    cases h
  have ends : ∀ {z : S.SState} {f : Nat → S.Thread → S.Thread}, (∀ j, z.threads j = (s.threads j).map (f j)) →
      (∀ j t, (f j t).done = true) → Moved A B c a b e z := fun h1 h2 => .inl fun j t h3 => by
    rw [h1] at h3
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.mp h3
    exact h2 _ _
  have number := fun {k t} h1 h2 h3 => T.number (k := k) (t := t) D h1 h2 h3
  cases h with
  | @exec k t t' i m' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    have hd' : ∀ w q, i = .store w q → t.buf = [] := fun w q h => hd k _ w q t rfl (h ▸ h4) h1
    rcases T.who h1 with rfl | rfl
    · obtain ⟨g1, g2⟩ := T.at₀ h1
      obtain ⟨g3, g4, g5⟩ := g2.exec D.fitA h2 h4 h6 hd'
      subst g4
      refine .inr ⟨a + 1, b, T.first' (fun _ => rfl) rfl (g5.trans g1) g3 (fun _ _ h => h) (Nat.le_succ _)
        fun h11 => ?_, Nat.le_succ _, Nat.le_refl _, fun _ _ => Nat.lt_succ_self _, nofun⟩
      rcases T.second with ⟨-, -, h12⟩ | ⟨_, h12, -⟩
      · refine Nat.succ_le_of_lt (Nat.lt_of_le_of_ne h12 fun h13 => ?_)
        have h14 := (g2.code D.fitA h2 h4).1
        rw [h13, D.call] at h14
        cases h14
        cases h6
      · rw [h11] at h12
        cases h12
    · obtain ⟨g1, g2, -⟩ := T.at₁ h1
      obtain ⟨g3, g4, g5⟩ := g2.exec D.fitB h2 h4 h6 hd'
      subst g4
      exact .inr ⟨a, b + 1, T.second' h1 (fun _ => rfl) rfl (g5.trans g1) g3 fun _ _ h => h,
        Nat.le_refl _, Nat.le_succ _, nofun, fun _ _ => Nat.lt_succ_self _⟩
  | @drain k t p rest h1 h2 =>
    have h3 := fun (L : Lane) (m : S.Bytes) (x : Nat) (h : L.At t m x) => (h.own p (by rw [h2]; exact .head _)).far
    rcases T.who h1 with rfl | rfl
    · obtain ⟨g1, g2⟩ := T.at₀ h1
      refine .stays (T.first' (fun _ => rfl) rfl g1 (g2.drain h2) (fun v _ h => h.other ?_) (Nat.le_refl _) fun h => ?_)
        nofun
      · rw [← D.farA]
        exact h3 _ _ _ g2
      · rcases T.second with ⟨-, -, h12⟩ | ⟨_, h12, -⟩
        · exact h12
        · rw [h] at h12
          cases h12
    · obtain ⟨g1, g2, -⟩ := T.at₁ h1
      refine .stays (T.second' h1 (fun _ => rfl) rfl g1 (g2.drain h2) fun v _ h => h.other ?_) nofun
      rw [← D.farB]
      exact h3 _ _ _ g2
  | @call k r t ps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    obtain rfl : ps = [] := h10.1
    rcases number h1 h2 h3 with h11 | ⟨rfl, rfl, h11⟩
    · obtain ⟨m1, m2, u, u1, u2, u3, u4, -⟩ := call_shape (c := o) (hw := hw) (s := s) (k := k) (r := r) h11 (.inr rfl)
      have w := call_leaves (c := o) (hw := hw) (s := s) (k := k) (r := r) h11
      generalize S.callState (hostFor o) hw s k t r [] = s' at m1 m2 u1 w
      have w : ∀ j, s'.threads j = if j = k then some u else s.threads j := fun j => by
        split
        · rename_i h
          rw [h, u1]
        · exact w j (by assumption)
      rcases T.who h1 with rfl | rfl
      · obtain ⟨g1, g2⟩ := T.at₀ h1
        refine .stays (T.first' w m2 (u2.trans g1) (by rw [m1]; exact g2.over u3 u4) (fun v _ h => by rw [m1]; exact h)
          (Nat.le_refl _) fun h => ?_) nofun
        rcases T.second with ⟨-, -, h12⟩ | ⟨_, h12, -⟩
        · exact h12
        · rw [h] at h12
          cases h12
      · obtain ⟨g1, g2, -⟩ := T.at₁ h1
        refine .stays (T.second' h1 w m2 (u2.trans g1) (by rw [m1]; exact g2.over u3 u4) fun v _ h => ?_) nofun
        rw [m1]
        exact h
    · have h0 : s.threads 1 = none := by
        rcases T.second with ⟨h6, -⟩ | ⟨-, -, -, -, h6⟩
        · exact h6
        · exact absurd h6 (Nat.lt_irrefl _)
      obtain ⟨g1, g2⟩ := h5 (by rw [h11]; rfl)
      obtain ⟨rfl, -⟩ := g2 1 (by rw [h0]; rfl) fun j hj => by
        obtain rfl := Nat.lt_one_iff.mp hj
        rw [h1]
        rfl
      have T' := T.starts (o := o) (hw := hw) D h1 h2 h3 h11 rfl g1
      have hb : b = 0 := by
        rcases T.second with ⟨-, h, -⟩ | ⟨_, h, -⟩
        · exact h
        · rw [h0] at h
          cases h
      exact .inr ⟨_, _, T', Nat.le_succ _, Nat.le_of_eq hb, nofun, nofun⟩
  | trap | splitTrap | udTrap | memTrap => exact ends (fun _ => rfl) fun _ _ => rfl
  | flush h1 h2 h3 h4 =>
    rcases T.who h1 with rfl | rfl
    · obtain ⟨-, ⟨-, h, -⟩ | ⟨-, _, _, _, _, h⟩⟩ := (T.at₀ h1).2.code D.fitA h2 h4 <;> cases h
    · obtain ⟨-, ⟨-, h, -⟩ | ⟨-, _, _, _, _, h⟩⟩ := (T.at₁ h1).2.1.code D.fitB h2 h4 <;> cases h
  | wait h1 h2 h3 h4 | intr h1 h2 _ h3 h4 =>
    rcases number h1 h2 h3 with h | ⟨-, -, h⟩ <;>
    · rw [h] at h4
      cases h4
  | miss h1 h2 h3 h4 =>
    rcases number h1 h2 h3 with h | ⟨-, -, h⟩ <;>
    · rw [h] at h4
      cases h4
  | stopNow _ _ h1 =>
    rw [T.quiet] at h1
    cases h1
  | resetDev h1 =>
    rw [Q.own.reset] at h1
    cases h1
  | undWrite h1 | undSet h1 | undRip h1 | undFlagsSet h1 => exact un h1
  | restore h1 =>
    rw [Q.own.restores] at h1
    cases h1
  | crash | crashWarm | fault | glitch | glitchPc | outside | giveWin => cases he
  | _ => exact .stays (T.same rfl rfl rfl) nofun

end step

end Gabbro.Core.Lang.M0a
