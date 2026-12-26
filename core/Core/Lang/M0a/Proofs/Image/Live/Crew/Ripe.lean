module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Rated

/-
  A thread is ripe (`Ripe`) when the thread it waits for has ended, or the lock it stands at serves its number. While no
  rank changes it stays ripe, its buffer grows no longer and it comes no further from the look at the lock; and with
  every step of its own, and every store of it that arrives, one of the two becomes smaller (`Rated.stays`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R : Rates Γ} {S S' : Nat → Sight} {D D' : Nat → Deal} {B B' : Book} {s s' : SState} {e : SEv} {k j : Nat}
  {t t' : Thread} {σ τ : Sight} {f : Option Lap} {L : Lap}

/-- What the thread that sees `σ` in the state `s`, in the loop `f`, waits for is there. -/
def Served (img : SImage) (os : Os) (W : Sites) (f : Option Lap) (s : SState) (σ : Sight) : Prop :=
  match f with
  | none => img.code σ.t.rip = some .syscall → ∀ j, os.awaits (σ.t.reg .rax) σ.t.args = some j →
      ∃ u, s.threads j = some u ∧ u.done = true
  | some L => wordOf s.mem (W.turn L.l) = L.v

/-- Thread `k` runs, and waits for nothing. -/
def Ripe (img : SImage) (os : Os) (W : Sites) (R : Rates Γ) (s : SState) (S : Nat → Sight) (k : Nat) : Prop :=
  Up s k ∧ Served img os W (R.lap k) s (S k)

/-- How many instructions of the loop come before the one behind the look. -/
def lapse (f : Option Lap) (a : Nat) : Nat :=
  f.elim 0 fun L => if a = L.a + 5 then 1 else if a = L.a + 4 then 2 else 3

theorem lapse_second (h : Meets σ L.second) : lapse (some L) σ.t.rip = 1 := by rw [h.rip]; exact if_pos rfl

theorem lapse_first {x : Nat} (h : Meets σ (L.first x)) : lapse (some L) σ.t.rip = 2 := by
  rw [h.rip]
  exact (if_neg (Nat.ne_of_lt (Nat.lt_succ_self _))).trans (if_pos rfl)

theorem lapse_third {u : Nat} (h : Meets σ (L.third u)) : lapse (some L) σ.t.rip = 3 := by
  rw [h.rip]
  exact (if_neg (Nat.ne_of_gt (Nat.lt_succ_self _))).trans
    (if_neg (Nat.ne_of_gt (Nat.lt_succ_of_lt (Nat.lt_succ_self _))))

/-- No buffer grows by a tame step that is no store and no call, and an arrival leaves its own shorter. -/
theorem buf_shrinks (hs : SStep img.code os hw s e s') (he : Tame e)
    (h : ∀ j rip, e = .exec j rip → ∀ o r, img.code rip ≠ some (.store o r))
    (hc : ∀ j n args r ps, e ≠ .call j n args r ps)
    (h1 : s.threads k = some t) (h2 : s'.threads k = some t') :
    t'.buf.length ≤ t.buf.length ∧ ((∃ p, e = .drain k p) → t'.buf.length < t.buf.length) := by
  have same : s'.threads k = s.threads k → (∀ p, e ≠ .drain k p) →
      t'.buf.length ≤ t.buf.length ∧ ((∃ p, e = .drain k p) → t'.buf.length < t.buf.length) := fun h3 h4 => by
    cases h1.symm.trans (h3.symm.trans h2)
    exact ⟨Nat.le_refl _, fun ⟨p, h5⟩ => absurd h5 (h4 p)⟩
  have upd : ∀ {j : Nat} {u u' : Thread}, s.threads j = some u → u'.buf = u.buf →
      s'.threads = (fun x => if x = j then some u' else s.threads x) → (∀ p, e ≠ .drain k p) →
      t'.buf.length ≤ t.buf.length ∧ ((∃ p, e = .drain k p) → t'.buf.length < t.buf.length) :=
    fun {j u u'} h3 h4 h5 h6 => by
    rw [h5] at h2
    change (if k = j then _ else _) = _ at h2
    split at h2
    · next hj =>
      subst hj
      cases h1.symm.trans h3
      cases h2
      exact ⟨Nat.le_of_eq (congrArg List.length h4), fun ⟨p, h7⟩ => absurd h7 (h6 p)⟩
    · cases h1.symm.trans h2
      exact ⟨Nat.le_refl _, fun ⟨p, h7⟩ => absurd h7 (h6 p)⟩
  cases hs with
  | exec a1 _ _ a4 _ a6 =>
    refine upd a1 ((exec_buf a6).elim (fun ⟨o, r, h3, _⟩ => ?_) And.right) rfl nofun
    subst h3
    exact absurd a4 (h _ _ rfl _ _)
  | @drain j u p rest a1 a2 =>
    change (if k = j then _ else _) = _ at h2
    split at h2
    · next hj =>
      subst hj
      cases h1.symm.trans a1
      cases h2
      rw [a2]
      exact ⟨Nat.le_succ _, fun _ => Nat.lt_succ_self _⟩
    · next hj =>
      cases h1.symm.trans h2
      exact ⟨Nat.le_refl _, fun ⟨q, h7⟩ => by cases h7; exact absurd rfl hj⟩
  | call => exact absurd rfl (hc _ _ _ _ _)
  | miss a1 | intr a1 | flush a1 | wait a1 => refine upd a1 ?_ rfl nofun; rfl
  | _ => first | exact he.elim | exact same rfl nofun

/-- What a thread before the look has in its registers. -/
theorem Lap.Good.at_look {P : Walk Γ → Sight → Prop} {i : Walk Γ} (h : L.Good img W P i) (h1 : Meets σ L.second)
    (h2 : σ.t = norm t) : img.code t.rip = some (.locked .cmpxchg ⟨.rdi, 0⟩ .rsi) ∧ t.reg .rsi = L.v ∧
      t.reg .rax = L.v ∧ t.addr ⟨.rdi, 0⟩ = 8 * W.turn L.l := by
  obtain ⟨y, r, ht⟩ := h.text
  have hreg : t.reg = put L.at_.reg .rax L.v := by rw [show t.reg = σ.t.reg by rw [h2]; rfl]; exact h1.reg
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show t.rip = σ.t.rip by rw [h2]; rfl, h1.rip]
    exact (ht.at_ (p := L.second) (i := 5) rfl rfl).1
  · rw [hreg]
    exact (put_other (by exact nofun)).trans h.num
  · rw [hreg]
    exact put_same.trans (word_id h.small)
  · rw [Thread.addr, hreg]
    exact addr_zero (p := L.second) ((put_other (by exact nofun)).trans h.addr) h.room

/-- A step of no thread writes no word of a lock, and neither does a turn of the loop. -/
theorem Rated.words (h : Rated tr img os hw W G tag R S D B s) (hs : SStep img.code os hw s e s') (he : Tame e)
    (hr : Rests R os s e s' S S') (l : Nat) : wordOf s'.mem (W.turn l) = wordOf s.mem (W.turn l) := by
  obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
  have hw' := h.kept.world _ hon.back.1
  have free : Free img os s e → wordOf s'.mem (W.turn l) = wordOf s.mem (W.turn l) := fun h1 =>
    (hw'.words_free (h.kept.ordered _ hon.back.1) hs he.calm h1 l).turn.trans (hw'.words l).turn.symm
  rcases hr.moves with ⟨h1, _⟩ | ⟨k, rip, L, rfl, hk, h2, h3, _⟩
  · refine free ?_
    cases e <;> first | exact he.elim | exact trivial | cases h1
  · obtain ⟨t, h4, h5⟩ := id hk
    have h6 := (h.kept.sees _ hon.back.1 k t h4 h5).self
    obtain ⟨h7, _⟩ := (h2 ▸ h.near k hk).lap
    have hrip : rip = (S k).t.rip := by
      rw [h6]
      cases hs with
      | exec a1 => cases h4.symm.trans a1; rfl
    subst hrip
    obtain ⟨y, r, ht⟩ := h7.text
    cases h3 with
    | copy x h8 =>
      refine free fun _ _ _ h9 => ?_
      rw [h8.rip, (ht.at_ (p := L.first x) (i := 4) rfl rfl).1] at h9
      cases h9
    | back u _ _ h8 =>
      refine free fun _ _ _ h9 => ?_
      rw [h8.rip, (ht.at_ (p := L.third u) (i := 6) rfl rfl).1] at h9
      cases h9
    | look u h8 =>
      obtain ⟨h9, h10, h11, h12⟩ := h7.at_look h8 h6
      rw [show t.rip = (S k).t.rip by rw [h6]; rfl] at h9
      exact (step_look hs h9 h4 h12 (h11.trans h10.symm) (h10 ▸ h7.small)).2.2 _

/-- **While no rank changes, a ripe thread stays ripe and comes nearer to its next step.** -/
theorem Rated.stays (h : Rated tr img os hw W G tag R S D B s) (hs : SStep img.code os hw s e s') (he : Tame e)
    (h' : Rated (tr ++ [(s, e)]) img os hw W G tag R S' D' B' s') (hr : Rests R os s e s' S S')
    (hk : Ripe img os W R s S k) : Ripe img os W R s' S' k ∧ (bufOf s' k).length ≤ (bufOf s k).length ∧
      lapse (R.lap k) (S' k).t.rip ≤ lapse (R.lap k) (S k).t.rip ∧
      ((∃ p, e = .drain k p) → (bufOf s' k).length < (bufOf s k).length) ∧
      ((∃ w, howOf os e = some (k, w)) → lapse (R.lap k) (S' k).t.rip < lapse (R.lap k) (S k).t.rip) := by
  obtain ⟨hup, hserved⟩ := hk
  obtain ⟨t, h1, h2⟩ := id hup
  have hup' := (hr.up k).mpr hup
  obtain ⟨t', h3, h4⟩ := id hup'
  have hbuf := buf_shrinks hs he (fun j rip h5 o r h6 => by
    rcases hr.moves with ⟨h7, _⟩ | ⟨k', _, L, h7, h8, h9, h10, _⟩
    · subst h5
      cases h7
    · subst h5
      cases h7
      obtain ⟨u, h11, h12⟩ := id h8
      obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
      have h13 := (h.kept.sees _ hon.back.1 _ u h11 h12).self
      have h15 : rip = (S j).t.rip := by
        rw [h13]
        cases hs with
        | exec a1 => cases h11.symm.trans a1; rfl
      obtain ⟨h16, h17⟩ := (h9 ▸ h.near j h8).lap
      rw [h15] at h6
      rcases h16.code h17 with h18 | h18 | h18 <;> cases h6.symm.trans h18) (fun j n args r ps h5 => by
    rcases hr.moves with ⟨h7, _⟩ | ⟨_, _, _, h7, _⟩ <;> rw [h5] at h7 <;> cases h7) h1 h3
  rw [← bufOf_some h1, ← bufOf_some h3] at hbuf
  have over : ∀ {j}, (∃ u, s.threads j = some u ∧ u.done = true) → ∃ u, s'.threads j = some u ∧ u.done = true :=
    fun {j} ⟨u, h5, h6⟩ => by
      obtain ⟨u', h7, _, h8⟩ := calm_thread hs he.calm h5
      refine ⟨u', h7, h8.elim (fun h9 => h9.trans h6) fun ⟨_, _, _, _, _, _, h9⟩ => ?_⟩
      cases h6.symm.trans h9
  have still : S' k = S k → (∀ w, howOf os e ≠ some (k, w)) →
      Ripe img os W R s' S' k ∧ (bufOf s' k).length ≤ (bufOf s k).length ∧
      lapse (R.lap k) (S' k).t.rip ≤ lapse (R.lap k) (S k).t.rip ∧
      ((∃ p, e = .drain k p) → (bufOf s' k).length < (bufOf s k).length) ∧
      ((∃ w, howOf os e = some (k, w)) → lapse (R.lap k) (S' k).t.rip < lapse (R.lap k) (S k).t.rip) := fun h5 h6 => by
    rw [h5]
    refine ⟨⟨hup', ?_⟩, hbuf.1, Nat.le_refl _, hbuf.2, fun ⟨w, h7⟩ => absurd h7 (h6 w)⟩
    rw [h5]
    cases h7 : R.lap k with
    | none =>
      rw [h7] at hserved
      exact fun h8 j h9 => over (hserved h8 j h9)
    | some L =>
      rw [h7] at hserved
      exact (h.words hs he hr L.l).trans hserved
  rcases hr.moves with ⟨h5, h6⟩ | ⟨k', rip, L, rfl, h5, h6, h7, h8⟩
  · exact still (h6 k hup) fun w h7 => by cases h5.symm.trans h7
  by_cases hj : k = k'
  · subst hj
    rw [h6] at hserved ⊢
    have h9 : lapse (some L) (S' k).t.rip < lapse (some L) (S k).t.rip := by
      cases h7 with
      | copy x h9 h10 =>
        rw [lapse_first h9, lapse_second h10]
        exact Nat.lt_succ_self 1
      | back u _ _ h9 h10 =>
        rw [lapse_third h9, lapse_first h10]
        exact Nat.lt_succ_self 2
      | look u h9 h10 h11 h12 =>
        exfalso
        obtain ⟨tr', hon⟩ := Onward.some_ (s := s) (s' := s) (e := .crash) h.kept.cold nofun
        obtain ⟨tr₁, hon'⟩ := Onward.some_ (s := s') (s' := s') (e := .crash) h'.kept.cold nofun
        have g1 := (h.kept.sees _ hon.back.1 k t h1 h2).self
        have g2 := (h'.kept.sees _ hon'.back.1 k t' h3 h4).self
        obtain ⟨g3, _⟩ := (h6 ▸ h.near k hup).lap
        obtain ⟨g4, _, g5, g6⟩ := g3.at_look h9 g1
        have g7 : t'.reg .rax = u := by
          rw [show t'.reg = put L.at_.reg .rax u from by
            rw [show put L.at_.reg .rax u = (S' k).t.reg from h12.reg.symm, g2]; rfl]
          exact put_same.trans (word_id h11)
        have g8 : read64 s.mem (t.addr ⟨.rdi, 0⟩) = L.v := by rw [g6]; exact hserved
        clear h' hr h8 still over hbuf
        cases hs with
        | exec a1 _ _ a4 _ a6 =>
          cases h1.symm.trans a1
          cases g4.symm.trans a4
          cases (if_pos rfl).symm.trans h3
          cases a6 with
          | locked =>
            rw [g8, look_free g5 g3.small] at g7
            exact h10 (g7.symm.trans g5)
    refine ⟨⟨hup', ?_⟩, hbuf.1, Nat.le_of_lt h9, hbuf.2, fun _ => h9⟩
    rw [h6]
    exact (h.words hs he hr L.l).trans hserved
  · refine still (h8 k hj hup) fun w h9 => ?_
    cases h9
    exact hj rfl

end Gabbro.Core.S.Ledger
