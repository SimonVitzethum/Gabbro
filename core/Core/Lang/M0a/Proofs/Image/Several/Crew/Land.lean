module

public import Core.Lang.M0a.Proofs.Image.Several.Calls

/-
  The bytes of no mapped range (`Land`): nobody owns them, no lock keeps them, no buffer holds a store of them, and
  every access they ever had comes before a call that gave them back. So a thread that is given them later, by a call
  that maps them, comes after all of these (`Land.fresh`): the machine orders the call that gives a range back before
  the one that hands it out again.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The byte lies in one of the ranges. -/
def Covered (m : List (Nat × Nat)) (b : Nat) : Prop := ∃ q ∈ m, q.1 ≤ b ∧ b < q.1 + q.2

/-- The machine crashed after the step `i`; or `i` is, or comes before, a call that gave the byte `b` back, in the start
    of the step `n`. -/
def Returned (tr : STrace) (img : SImage) (n b i : Nat) : Prop :=
  CrashBetween tr i n ∨ ∃ f < n, (i = f ∨ SHb tr img i f) ∧ ¬ CrashBetween tr f n ∧ ∃ s k nn args a len,
    tr[f]? = some (s, SEv.call k nn args 0 []) ∧ img.io.unmaps nn args = some (a, len) ∧ a ≤ b ∧ b < a + len

/-- The byte is nobody's, and was given back after its last access. -/
structure Idle (tr : STrace) (img : SImage) (W : Sites) (n : Nat) (B : Book) (b : Nat) : Prop where
  own : B.own b = none
  locks : ∀ l, ¬ W.Of l b
  hits : ∀ i < n, Hits tr img i b → Returned tr img n b i
  pend : ∀ j, ∀ s ∈ B.pend j, ¬ Hits tr img s b

/-- What the image was loaded with stays mapped, and each byte of no mapped range is idle. -/
structure Land (tr : STrace) (img : SImage) (os : Os) (W : Sites) (n : Nat) (B : Book) (s : SState) : Prop where
  loaded : ∀ q ∈ os.loaded, q ∈ s.mapped
  idle : ∀ b, b < 2 ^ 64 → Covered s.mapped b ∨ Idle tr img W n B b

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {c : OsContract}
  {a b i j k l len n nn r w : Nat} {args : List Nat} {s s' : SState} {t : Thread} {e : SEv}

theorem Returned.mono (h : Returned tr img n b i) (hn : ∀ u, tr[n]? ≠ some (u, SEv.crash)) :
    Returned tr img (n + 1) b i :=
  h.imp (fun ⟨c, s, h1, h2, h3⟩ => ⟨c, s, h1, Nat.lt_succ_of_lt h2, h3⟩)
    fun ⟨f, h1, h2, h3, h4⟩ => ⟨f, Nat.lt_succ_of_lt h1, h2, no_crash h3 hn, h4⟩

/-- What a buffer of the books holds after a step it held before, or is the step. -/
theorem held_sub (h : i ∈ pendAfter tr img n B j) : i ∈ B.pend j ∨ i = n ∧ tr.thread n = some j := by
  change i ∈ held tr img n j (B.pend j) at h
  rw [held] at h
  split at h
  · rename_i u k rip h1
    split at h
    · rename_i hk
      subst hk
      split at h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr ⟨List.mem_singleton.mp h, by rw [STrace.thread, h1]; rfl⟩
      · exact .inl h
    · exact .inl h
  · split at h
    · exact .inl (List.mem_of_mem_tail h)
    · exact .inl h
  · split at h
    · cases h
    · exact .inl h
  · exact .inl h

theorem Plain.idle (h : Plain tr img B n) (hb : B.own b = none) : ¬ Hits tr img n b := fun ⟨x, h1, h2, h3⟩ => by
  cases hb.symm.trans ((h x h1).2.2 b h2 h3)

theorem Idle.free (h : Idle tr img W n B b) (hw' : W.Word l w) : ¬ InWord w b := fun hb =>
  h.locks l (.inl ⟨w, hw', hb⟩)

/-- No step a text describes touches an idle byte. -/
theorem Idle.untouched (h : Idle tr img W n B b) (ha : Act tr img os W n B s e s' B') (hw' : World tr img W n B s)
    (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) : ¬ Hits tr img n b := by
  have lock : ∀ {k l w}, LocksAt tr img n k w → W.Word l w → ¬ Hits tr img n b := fun h1 h3 ⟨x, h4, h5, h6⟩ => by
    obtain ⟨v, h7⟩ := locks_touch h1
    rw [h7] at h4
    cases List.mem_singleton.mp h4
    exact h.free h3 ⟨h5, h6⟩
  cases ha with
  | run _ _ _ h4 => exact h4.idle h.own
  | @drain k p he =>
    subst he
    obtain ⟨a, a1, a2, a3, a4⟩ := hw'.held
    obtain ⟨m, b1, b2, _⟩ := (a4 k).arrives hn hs a1 a2 a3
    rintro ⟨x, h1, h2, h3⟩
    rw [STrace.touches, hn] at h1
    cases List.mem_singleton.mp h1
    exact h.pend k m (b1 ▸ List.mem_cons_self) (puts_hits b2 h2 h3)
  | look he h1 h2 h3 =>
    subst he
    exact lock (step_locks hn h1 h2 h3) (.inr rfl)
  | enter he h1 h2 h3 =>
    subst he
    exact lock (step_locks hn h1 h2 h3) (.inl rfl)
  | take _ _ _ h4 => exact h4.idle h.own
  | leave he h1 h2 h3 =>
    subst he
    exact lock (step_locks hn h1 h2 h3) (.inr rfl)
  | start _ _ _ _ h4 => exact h4.idle h.own
  | finish _ _ _ _ h4 => exact h4.idle h.own
  | join _ _ _ h4 => exact h4.idle h.own
  | gain _ _ _ _ h4 => exact h4.idle h.own
  | crash h1 => exact absurd h1 hcr
  | lose _ _ _ _ _ _ h4 => exact h4.idle h.own

/-- An idle byte stays idle, but where a call maps it. -/
theorem Idle.goes (h : Idle tr img W n B b) (ha : Act tr img os W n B s e s' B') (hw' : World tr img W n B s)
    (hn : tr[n]? = some (s, e)) (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash)
    (hg : ∀ k nn args r a len, e = .call k nn args r [] → os.maps nn args r = some (a, len) → ¬ (a ≤ b ∧ b < a + len)) :
    Idle tr img W (n + 1) B' b := by
  have h0 := h.untouched ha hw' hn hs hcr
  have pend : ∀ j, ∀ x ∈ pendAfter tr img n B j, ¬ Hits tr img x b := fun j x hx h1 => by
    rcases held_sub hx with h2 | ⟨rfl, _⟩
    · exact h.pend j x h2 h1
    · exact h0 h1
  have hits : ∀ i < n + 1, Hits tr img i b → Returned tr img (n + 1) b i := fun i hi h1 => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact (h.hits i hi h1).mono (calm_crash (ha.calm hcr) hn)
    · exact absurd h1 h0
  have give : ∀ {P : Nat → Prop} {o : Option Nat}, (P b → o = none) → handed B.own P o b = none := by
    intro P o h1
    by_cases h2 : P b
    · exact (handed_in h2).trans (h1 h2)
    · exact (handed_out h2).trans h.own
  have mine : ∀ {j}, B.own b ≠ some j := fun h1 => by cases h.own.symm.trans h1
  cases ha with
  | run | drain | look | finish | enter => exact ⟨h.own, h.locks, hits, pend⟩
  | @take l => exact ⟨give fun h1 => absurd (.inr h1) (h.locks l), h.locks, hits, pend⟩
  | leave => exact ⟨give fun _ => rfl, h.locks, hits, pend⟩
  | start P _ _ _ _ _ _ _ h8 => exact ⟨give fun h1 => absurd (h8 b h1) mine, h.locks, hits, pend⟩
  | @join _ t => exact ⟨give (P := fun b => B.own b = some t) fun h1 => absurd h1 mine, h.locks, hits, pend⟩
  | @gain _ _ _ a len _ h1 _ _ h4 =>
    exact ⟨give (P := fun b => a ≤ b ∧ b < a + len) fun h5 => absurd h5 (hg _ _ _ _ _ _ h1 h4), h.locks, hits, pend⟩
  | crash h1 => exact absurd h1 hcr
  | @lose _ _ a len => exact ⟨give (P := fun b => a ≤ b ∧ b < a + len) fun _ => rfl, h.locks, hits, pend⟩

/-- What a call leaves mapped. -/
theorem call_mapped (h1 : os.maps (t.reg .rax) t.args r = none) (h2 : Keeps os (t.reg .rax) t.args r) :
    (callState os hw s k t r []).mapped = s.mapped := by
  rw [callState, h1]
  show ((os.unmaps (t.reg .rax) t.args).filter fun _ => decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args =
      false)).elim
    s.mapped s.mapped.erase = s.mapped
  cases h3 : os.unmaps (t.reg .rax) t.args with
  | none => rfl
  | some q =>
    have h4 : decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false) = false := decide_eq_false fun h5 => by
      rcases h2 with h2 | h2 | h2
      · cases h3.symm.trans h2
      · exact h2 h5.1
      · cases h5.2.symm.trans h2
    rw [Option.filter, h4]
    rfl

/-- A call that gives a range back leaves the others mapped. -/
theorem call_erased {q x : Nat × Nat} (h1 : os.maps (t.reg .rax) t.args r = none)
    (h2 : os.unmaps (t.reg .rax) t.args = some q) (h3 : x ∈ s.mapped) (h4 : x ≠ q) :
    x ∈ (callState os hw s k t r []).mapped := by
  rw [callState, h1]
  show x ∈ ((os.unmaps (t.reg .rax) t.args).filter fun _ =>
    decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false)).elim s.mapped s.mapped.erase
  rw [h2, Option.filter]
  split
  · exact (List.mem_erase_of_ne h4).mpr h3
  · exact h3

theorem call_added {q : Nat × Nat} (h1 : os.maps (t.reg .rax) t.args r = some q) :
    (callState os hw s k t r []).mapped = q :: s.mapped := by
  rw [callState, h1]

/-- A call that may give memory back leaves the buffer of its thread empty. -/
theorem call_drained (h1 : (os.unmaps (t.reg .rax) t.args).isSome = true) :
    ∃ t', (callState os hw s k t 0 []).threads k = some t' ∧ t'.buf = [] := by
  refine ⟨_, if_pos rfl, ?_⟩
  show (if ((os.maps (t.reg .rax) t.args 0).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && (0 : Nat) == 0)) = true
    then [] else t.buf ++ []) = []
  rw [h1]
  exact if_pos (Bool.or_true _)

theorem calm_mapped (hs : SStep img.code os hw s e s') (hf : Free img os s e) (hc : Calm e) (hcr : e ≠ .crash) :
    s'.mapped = s.mapped := by
  cases hs with
  | call => cases (show _ = [] from hc); exact call_mapped hf.2.2.1 hf.2.2.2
  | crash => exact absurd rfl hcr
  | _ => first | exact hc.elim | rfl

/-- The step of a text keeps what holds of the bytes of no range. -/
theorem Land.goes (h : Land tr img os W n B s) (ha : Act tr img os W n B s e s' B') (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B) (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    (hn : tr[n]? = some (s, e)) (hq : ∀ {k nn args q}, e = .call k nn args 0 [] → os.unmaps nn args = some q → Quits tr
        n k)
    (hs : SStep img.code os hw s e s') (hcr : e ≠ .crash) : Land tr img os W (n + 1) B' s' := by
  have same : s'.mapped = s.mapped → (∀ k nn args r, e = .call k nn args r [] → os.maps nn args r = none) →
      Land tr img os W (n + 1) B' s' := fun h1 h2 =>
    ⟨fun q hq => h1 ▸ h.loaded q hq, fun b hb => (h.idle b hb).imp (fun h3 => h1 ▸ h3) fun h3 =>
      h3.goes ha hw' hn hs hcr fun _ _ _ _ _ _ h4 h5 => by cases (h2 _ _ _ _ h4).symm.trans h5⟩
  have free : Free img os s e → Land tr img os W (n + 1) B' s' := fun h1 =>
    same (calm_mapped hs h1 (ha.calm hcr) hcr) fun _ _ _ _ h2 => by subst h2; exact h1.2.2.1
  have call : ∀ {k nn args r}, e = .call k nn args r [] → os.maps nn args r = none → Keeps os nn args r →
      Land tr img os W (n + 1) B' s' := by
    rintro k nn args r rfl h2 h3
    obtain ⟨t, _, _, rfl, rfl, rfl, _⟩ := step_call hs
    exact same (call_mapped h2 h3) fun _ _ _ _ h4 => by cases h4; exact h2
  have ha' := ha
  cases ha with
  | run _ _ h1 => exact free h1
  | drain h1 => subst h1; exact free trivial
  | look h1 | enter h1 | leave h1 =>
    subst h1
    refine same ?_ nofun
    cases hs
    rfl
  | take _ _ h1 => exact free h1
  | start _ h1 _ h3 _ _ _ _ _ h4 => exact call h1 h3 h4
  | finish h1 _ _ h3 _ _ _ _ h4 => exact call h1 h3 h4
  | join _ _ h1 => exact free h1
  | @gain k _ _ a len _ h1 _ _ h4 =>
    subst h1
    obtain ⟨t, _, _, rfl, rfl, rfl, _⟩ := step_call hs
    have h5 := call_added (hw := hw) (s := s) (k := k) (t := t) h4
    refine ⟨fun q hq => h5 ▸ List.mem_cons_of_mem _ (h.loaded q hq), fun b hlt => ?_⟩
    rw [h5]
    by_cases h6 : a ≤ b ∧ b < a + len
    · exact .inl ⟨_, List.mem_cons_self, h6⟩
    · refine (h.idle b hlt).imp (fun ⟨q, h7, h8⟩ => ⟨q, List.mem_cons_of_mem _ h7, h8⟩) fun h7 =>
        h7.goes ha' hw' hn hs hcr fun _ _ _ _ _ _ h8 h9 => ?_
      cases h8
      cases h4.symm.trans h9
      exact h6
  | crash h1 => exact absurd h1 hcr
  | @lose j _ a len _ h1 _ _ h4 h5 h6 h7 _ h9 h10 =>
    subst h1
    have hset := ho.settled (hq rfl h5) (hw'.acting hn hs rfl (thread_call hn))
    have hback := pend_back (B := B) hun hn h5
    obtain ⟨t, _, _, rfl, rfl, rfl, _⟩ := step_call hs
    refine ⟨fun q hq => call_erased h4 h5 (h.loaded q hq) fun h11 => h6 (h11 ▸ hq), fun b hlt => ?_⟩
    by_cases hb : a ≤ b ∧ b < a + len
    · have hmine := h9 b hb
      refine .inr ⟨handed_in (P := fun b => a ≤ b ∧ b < a + len) hb, ?_, fun i hi h11 => ?_, fun i x hx h8 => ?_⟩
      · rintro l (⟨w, h12, h14⟩ | h12)
        · cases hmine.symm.trans (ho.queue_free h12 h14)
        · exact h10 l b hb h12
      · exact .inr ⟨n, Nat.lt_succ_self n, hset b hmine i hi h11,
          fun ⟨c, _, h12, h13, _⟩ => Nat.not_lt.mpr (Nat.le_of_lt_succ h13) h12, _, _, _, _, _, _, hn,
          (hun _ _).symm.trans h5, hb⟩
      · change x ∈ pendAfter tr img n B i at hx
        rcases held_sub hx with h11 | ⟨rfl, h11⟩
        · cases hmine.symm.trans ((ho.pend i x h11).2.2.2 b h8)
          rw [hback] at hx
          cases hx
        · cases (thread_call hn).symm.trans h11
          rw [hback] at hx
          cases hx
    · refine (h.idle b hlt).imp (fun ⟨q, h11, h12⟩ => ⟨q, call_erased h4 h5 h11 fun h13 => by
        subst h13
        exact hb h12, h12⟩) fun h11 =>
        h11.goes ha' hw' hn hs hcr fun _ _ _ _ _ _ h12 h13 => ?_
      cases h12
      cases h4.symm.trans h13

end Gabbro.Core.S.Ledger
