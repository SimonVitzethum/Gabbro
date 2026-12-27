module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Calm.Duel.Apart

/-
  A thread on its lane can go on, whatever the other one does (`Lane.fare`): each instruction it stands at runs, and
  what it stores waits in its buffer. So the two threads of a program of two contexts can both come to their loads with
  the words they stored still in their buffers (`Duo.both`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- An instruction of a stretch: no call, and a fence only in one without stores. -/
def softI (dry : Bool) : S.SInstr → Bool
  | .syscall => false
  | .mfence => dry
  | .store _ _ => !dry
  | _ => true

/-- How many stores an instruction buffers. -/
def weighI : S.SInstr → Nat
  | .store _ _ => 1
  | _ => 0

/-- How many stores stand in the `n` instructions from `a` on, if they are a stretch. -/
def Lane.ride (L : Lane) (dry : Bool) : Nat → Nat → Option Nat
  | _, 0 => some 0
  | a, n + 1 => match L.code[a]? with
    | some i => if (i.encodable && softI dry i) = true then
        (L.ride dry (a + 1) n).map (· + weighI i) else none
    | none => none

/-- Thread `k` runs and stands at instruction `a`. -/
structure Lane.Stand (L : Lane) (k : Nat) (s : S.SState) (a : Nat) (t : S.Thread) : Prop where
  here : s.threads k = some t
  runs : t.done = false
  near : L.Near t s.mem a
  quiet : s.stopping = []
  still : s.flushing = []

section fare

variable {A B L : Lane} {c a k : Nat} {img : S.SImage} {o : S.OsContract} {hw : S.SHw} {s : S.SState} {t : S.Thread}

/-- One instruction that is no call. -/
theorem Lane.Stand.goes (F : L.Fit img) (H : L.Stand k s a t) {i : S.SInstr} (hc : L.code[a]? = some i)
    (h1 : i.encodable = true) (h2 : i ≠ .syscall) (h3 : i = .mfence → t.buf = []) (hl : hw.bufLimit = some 7)
    (h4 : (t.buf ++ buffered t i).length ≤ 8) (h6 : hw.splitDetect = false) :
    ∃ s' u, S.SStep img.code (hostFor o) hw s (.exec k (L.base + a)) s' ∧ L.Stand k s' (a + 1) u ∧
      s'.mem = s.mem ∧ (∀ j, j ≠ k → s'.threads j = s.threads j) ∧ u.buf = t.buf ++ buffered t i ∧
      u.entry = t.entry := by
  obtain ⟨h7, h8, K, h9, h10⟩ := H.near.runs H.runs
  have h11 := F.at_ _ _ hc
  rw [← h8] at h11
  obtain ⟨-, ⟨-, h12, -⟩ | ⟨-, K₁, K', h12, h13, h14⟩⟩ := H.near.code F H.runs h11
  · exact absurd h12 h2
  obtain ⟨u, h15⟩ := h13.goes (hw := hw) (st := s.starts) (m := s.mem) h14 h2 h3
  obtain ⟨N, G⟩ := H.near.exec F H.runs h11 h15
  have h16 := S.SStep.exec (os := hostFor o) H.here H.runs h7 h11 h1 h15 (fun n hn => by
      rw [hl] at hn
      cases hn
      rw [G.buf]
      exact h4)
    (fun _ a => by rw [H.still]; exact List.not_mem_nil) (fun _ _ _ _ => .inl h6)
    (by rw [H.quiet]; exact List.not_mem_nil)
  rw [h8] at h16
  exact ⟨_, u, h16, ⟨if_pos rfl, G.done.trans H.runs, N, H.quiet, H.still⟩, rfl, fun j hj => if_neg hj, G.buf, G.entry⟩

/-- Thread `k`, started with `e`, executes one of the instructions of the lane from `a` up to `b`. -/
def Lane.Does (L : Lane) (k : Nat) (e : Nat × Nat) (a b : Nat) (q : S.SState × S.SEv) : Prop :=
  ∃ y t K, a ≤ y ∧ y < b ∧ q.2 = .exec k (L.base + y) ∧ q.1.threads k = some t ∧ t.entry = e ∧ L.know y = some K ∧
    K.Of t

theorem Lane.Does.wide {e : Nat × Nat} {a' b b' : Nat} {q : S.SState × S.SEv} (h : L.Does k e a b q) (h1 : a' ≤ a)
    (h2 : b ≤ b') : L.Does k e a' b' q :=
  let ⟨y, t, K, h3, h4, h5⟩ := h
  ⟨y, t, K, Nat.le_trans h1 h3, Nat.lt_of_lt_of_le h4 h2, h5⟩

theorem Lane.Stand.does (H : L.Stand k s a t) : L.Does k t.entry a (a + 1) (s, .exec k (L.base + a)) :=
  let ⟨_, _, K, h1, h2⟩ := H.near.runs H.runs
  ⟨a, t, K, Nat.le_refl _, Nat.lt_succ_self _, rfl, H.here, rfl, h1, h2⟩

/-- **A thread can take a stretch of its lane.** -/
theorem Lane.fare (F : L.Fit img) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false) (dry : Bool) :
    ∀ (n a x : Nat) (s : S.SState) (t : S.Thread), L.Stand k s a t → L.ride dry a n = some x → t.buf.length + x ≤ 8 →
      (dry = true → t.buf = []) → ∃ tr s' u, S.SRun img (hostFor o) hw s tr s' ∧ L.Stand k s' (a + n) u ∧
        s'.mem = s.mem ∧ (∀ j, j ≠ k → s'.threads j = s.threads j) ∧ u.buf.length = t.buf.length + x ∧
        u.entry = t.entry ∧ ∀ q ∈ tr, L.Does k t.entry a (a + n) q
  | 0, a, x, s, t, H, h, _, _ => by
    cases h
    exact ⟨[], s, t, .nil _, H, rfl, fun _ _ => rfl, rfl, rfl, nofun⟩
  | n + 1, a, x, s, t, H, h, hb, hd => by
    unfold Lane.ride at h
    split at h
    · rename_i i hc
      split at h
      · rename_i h1
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
        obtain ⟨y, h3, rfl⟩ := Option.map_eq_some_iff.mp h
        have h4 : (buffered t i).length = weighI i := by cases i <;> rfl
        have h5 : dry = true → buffered t i = [] := fun h => by
          subst h
          cases i <;> first | rfl | cases h2
        have h6 : a < L.last := by
          refine Nat.lt_of_le_of_ne H.near.le fun h => ?_
          rw [h, F.ends.1] at hc
          cases hc
          cases h2
        obtain ⟨s₁, u, r1, r2, r3, r4, r5, r7⟩ := H.goes (o := o) (hw := hw) F hc h1
          (fun h => by rw [h] at h2; cases h2) (fun h => hd (by rw [h] at h2; exact h2)) hl
          (by rw [List.length_append, h4]; omega) hs
        have r6 : u.buf.length = t.buf.length + weighI i := by rw [r5, List.length_append, h4]
        obtain ⟨tr, s₂, v, q1, q2, q3, q4, q5, q7, q6⟩ := Lane.fare F hl hs dry n (a + 1) y s₁ u r2 h3 (by omega)
          fun h => by
            rw [r5, hd h, h5 h]
            rfl
        refine ⟨_ :: tr, s₂, v, .cons r1 q1, by rw [show a + (n + 1) = a + 1 + n by omega]; exact q2, q3.trans r3,
          fun j hj => (q4 j hj).trans (r4 j hj), by omega, q7.trans r7, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact H.does.wide (Nat.le_refl _) (Nat.add_le_add_left (Nat.succ_pos n) a)
        · have h := q6 q hq
          rw [r7] at h
          exact h.wide (Nat.le_succ a) (by omega)
      · cases h
    · cases h

/-- A step of one of the two threads: one of the instructions of the first lane up to `a` or of the second one up to
    `b`, or the start of the second thread. -/
def Ours (A B : Lane) (a b : Nat) (q : S.SState × S.SEv) : Prop :=
  A.Does 0 (0, 0) 0 a q ∨ (∃ args r t y K, q.2 = .call 0 3 args r [] ∧ q.1.threads 0 = some t ∧ t.entry = (0, 0) ∧
      y ≤ a ∧ t.rip = A.base + y ∧ A.know y = some K ∧ K.Of t) ∨
    B.Does 1 (B.base, 0) 0 b q

theorem Ours.wide {a b a' b' : Nat} {q : S.SState × S.SEv} (h : Ours A B a b q) (h1 : a ≤ a') (h2 : b ≤ b') :
    Ours A B a' b' q := h.imp (·.wide (Nat.le_refl _) h1) (·.imp
      (fun ⟨x, r, t, y, K, e1, e2, e3, e4, e5⟩ => ⟨x, r, t, y, K, e1, e2, e3, Nat.le_trans e4 h1, e5⟩)
      (·.wide (Nat.le_refl _) h2))

/-- At its call the first thread asks for the start. -/
theorem Duo.asks (D : Duo A B c img) {m : S.Bytes} (N : A.Near t m c) (hr : t.done = false) :
    img.code t.rip = some .syscall ∧ t.reg .rax = 3 := by
  obtain ⟨-, h1, -⟩ := N.runs hr
  have h2 := D.fitA.at_ _ _ D.call
  rw [← h1] at h2
  obtain ⟨-, ⟨h3, -⟩ | ⟨-, K, K', -, h3, h4⟩⟩ := N.code D.fitA hr h2
  · exact absurd (h3 ▸ D.start) (Nat.lt_irrefl _)
  · unfold learn at h4
    dsimp only at h4
    split at h4
    · exact ⟨h2, h3.regs _ _ (by assumption)⟩
    · cases h4

/-- The second thread started, with nothing under way. -/
theorem Duo.started (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    (h₁ : A.ride true 0 c = some 0) (h₄ : c < A.hot) :
    ∃ tr s, S.SRun img (hostFor o) hw (S.SState.start (hostFor o)) tr s ∧ Twin A B c s (c + 1) 0 ∧ Dry s ∧
      (∃ t, A.Stand 0 s (c + 1) t) ∧ (∃ t, B.Stand 1 s 0 t) ∧ s.mem = (S.SState.start (hostFor o)).mem ∧
      ∀ q ∈ tr, Ours A B c 0 q := by
  have T := Twin.start (o := o) D
  obtain ⟨t₀, g1, g2, g3⟩ := T.first
  have hr : t₀.done = false ∧ t₀.buf = [] := by cases g1; exact ⟨rfl, rfl⟩
  obtain ⟨tr, s, t, q1, q2, q3, q4, q5, q6, q7⟩ := Lane.fare (o := o) D.fitA hl hs true c 0 0 _ t₀
    ⟨g1, hr.1, g3.toNear, rfl, rfl⟩ h₁ (by rw [hr.2]; exact Nat.zero_le _) fun _ => hr.2
  rw [Nat.zero_add] at q2
  have hb : t.buf = [] := List.length_eq_zero_iff.mp (by rw [q5, hr.2]; rfl)
  have T' : Twin A B c s c 0 := ⟨⟨t, q2.here, q6.trans g2, ⟨q2.near, fun h => absurd (Nat.lt_trans h₄
      (Nat.lt_trans D.fitA.order.1 h)) (Nat.lt_irrefl _)⟩⟩, .inl ⟨q4 1 Nat.one_ne_zero, rfl, Nat.le_refl _⟩,
    fun j => q4 (j + 2) (Nat.succ_ne_zero _), q2.quiet⟩
  obtain ⟨w1, w2⟩ := D.asks q2.near q2.runs
  have w3 := T'.starts (o := o) (hw := hw) D q2.here q2.runs w1 w2 rfl hb
  have h1 : 1 < 2 ^ 64 := small_word (Nat.le_of_ble_eq_true rfl)
  have w4 := S.SStep.call (code := img.code) (os := hostFor o) (hw := hw) (r := 1) (ps := []) q2.here q2.runs w1
    (by rw [w2]; exact nofun) (fun _ => ⟨hb, fun j h1 h2 => by
      match j with
      | 0 =>
        rw [q2.here] at h1
        cases h1
      | 1 => exact ⟨rfl, Nat.lt_sub_of_add_lt (small_word (Nat.le_of_ble_eq_true rfl))⟩
      | j + 2 =>
        have h3 := h2 1 (Nat.succ_lt_succ (Nat.succ_pos _))
        rw [q4 1 Nat.one_ne_zero] at h3
        cases h3⟩)
    (fun n _ => by rw [hb]; exact Nat.zero_le _) (by rw [w2]; exact nofun) h1 nofun
    (by rw [w2]; exact ⟨rfl, h1⟩) (by rw [q2.quiet]; exact List.not_mem_nil) (by rw [w2]; exact nofun)
  have dry : Dry s := fun j u hu => by
    match j with
    | 0 =>
      cases q2.here.symm.trans hu
      exact hb
    | j + 1 =>
      rw [q4 (j + 1) (Nat.succ_ne_zero _)] at hu
      cases hu
  have w5 := (dry.step Q rfl w4).resolve_right nofun
  obtain ⟨m1, m2, u, u1, u2, u3, u4, -⟩ := call_shape (c := o) (hw := hw) (s := s) (k := 0) (r := 1) w2 (.inl rfl)
  have m3 : (S.callState (hostFor o) hw s 0 t 1 []).flushing = s.flushing := rfl
  have v1 := call_starts (c := o) (hw := hw) (s := s) (k := 0) (r := 1) w2 1 Nat.one_ne_zero
  rw [if_pos ⟨by rw [q4 1 Nat.one_ne_zero]; rfl,
    fun j hj => by obtain rfl := Nat.lt_one_iff.mp hj; rw [q2.here]; rfl⟩] at v1
  rw [w2] at w4
  generalize S.callState (hostFor o) hw s 0 t 1 [] = s' at w3 w4 w5 m1 m2 m3 u1 v1
  refine ⟨tr ++ [(s, .call 0 3 t.args 1 [])], s', q1.append (.cons w4 (.nil _)), w3, w5,
    ⟨u, u1, u4, (w3.at₀ u1).2.toNear, m2.trans q2.quiet, m3.trans q2.still⟩,
    ⟨_, v1, rfl, (w3.at₁ v1).2.1.toNear, m2.trans q2.quiet, m3.trans q2.still⟩, m1.trans q3, fun q hq => ?_⟩
  rcases List.mem_append.mp hq with hq | hq
  · have h := q7 q hq
    rw [g2, Nat.zero_add] at h
    exact .inl h
  · rw [List.mem_singleton.mp hq]
    obtain ⟨-, g3, K, g4, g5⟩ := q2.near.runs q2.runs
    exact .inr (.inl ⟨_, _, t, _, K, rfl, q2.here, q6.trans g2, Nat.le_refl _, g3, g4, g5⟩)

/-- The two threads at their loads, both words still in the buffers. -/
theorem Duo.both (D : Duo A B c img) (Q : QuietHw hw) (hl : hw.bufLimit = some 7) (hs : hw.splitDetect = false)
    {x y : Nat} (h₁ : A.ride true 0 c = some 0) (h₂ : A.ride false (c + 1) (A.look - (c + 1)) = some x) (hx : x ≤ 8)
    (h₃ : B.ride false 0 B.look = some y) (hy : y ≤ 8) (h₄ : c < A.hot) :
    ∃ tr s t u, S.SRun img (hostFor o) hw (S.SState.start (hostFor o)) tr s ∧ A.Stand 0 s A.look t ∧
      B.Stand 1 s B.look u ∧ t.entry = (0, 0) ∧ u.entry = (B.base, 0) ∧
      s.mem = (S.SState.start (hostFor o)).mem ∧ (∀ q ∈ tr, Ours A B A.look B.look q) ∧ t.buf.length ≤ 8 ∧
      u.buf.length ≤ 8 := by
  obtain ⟨tr, s, r1, T, E, ⟨t, H⟩, ⟨u, G⟩, r2, r3⟩ := D.started (o := o) Q hl hs h₁ h₄
  have h5 : c + 1 + (A.look - (c + 1)) = A.look :=
    Nat.add_sub_of_le (Nat.lt_trans h₄ (Nat.lt_trans D.fitA.order.1 D.fitA.order.2.1))
  obtain ⟨tr₁, s₁, t₁, q1, q2, q3, q4, q5, q6, q7⟩ := Lane.fare (o := o) D.fitA hl hs false _ _ x s t H h₂
    (by rw [E _ _ H.here]; exact (Nat.zero_add x).symm ▸ hx) nofun
  rw [h5] at q2
  have G' : B.Stand 1 s₁ 0 u :=
    ⟨(q4 1 Nat.one_ne_zero).trans G.here, G.runs, by rw [q3]; exact G.near, q2.quiet, q2.still⟩
  obtain ⟨tr₂, s₂, u₁, p1, p2, p3, p4, p5, p6, p7⟩ := Lane.fare (o := o) D.fitB hl hs false _ _ y s₁ u G' h₃
    (by rw [E _ _ G.here]; exact (Nat.zero_add y).symm ▸ hy) nofun
  rw [Nat.zero_add] at p2
  rw [E _ _ H.here] at q5
  rw [E _ _ G.here] at p5
  refine ⟨tr ++ (tr₁ ++ tr₂), s₂, t₁, u₁, r1.append (q1.append p1),
    ⟨(p4 0 Nat.zero_ne_one).trans q2.here, q2.runs, by rw [p3]; exact q2.near, p2.quiet, p2.still⟩, p2,
    q6.trans (T.at₀ H.here).1, p6.trans (T.at₁ G.here).1, p3.trans (q3.trans r2), fun q hq => ?_,
    by rw [q5]; exact (Nat.zero_add x).symm ▸ hx, by rw [p5]; exact (Nat.zero_add y).symm ▸ hy⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact (r3 q hq).wide (by omega) (Nat.zero_le _)
  · rcases List.mem_append.mp hq with hq | hq
    · have h := q7 q hq
      rw [(T.at₀ H.here).1, h5] at h
      exact .inl (h.wide (Nat.zero_le _) (Nat.le_refl _))
    · have h := p7 q hq
      rw [(T.at₁ G.here).1, Nat.zero_add] at h
      exact .inr (.inr h)

end fare

end Gabbro.Core.Lang.M0a
