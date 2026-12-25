module

public import Core.Lang.M0a.Proofs.Image.Several.Moves

/-
  Each call a text describes for one thread is a step the books allow: one that only answers (`went_call`), one that
  ends the thread (`went_exit`), and one that starts a thread and gives it what it sees (`went_spawn`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a.OnS (drainAll_fst)

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n nn r rip w v f : Nat} {args : List Nat} {s s' : SState} {t t' u : Thread} {e e' : SEv}
  {x : Nat → Option Nat} {P : Nat → Sight → Prop} {Q : Nat → Prop} {R : (Nat → Prop) → Bytes → Prop} {σ : Sight}
  {ι : SInstr} {o : Mem} {d : GReg}

theorem step_code (hs : SStep img.code os hw s (.call k nn args r []) s') :
    ∃ t, s.threads k = some t ∧ img.code t.rip = some .syscall ∧ r < 2 ^ 64 := by
  cases hs with
  | call h1 _ h3 _ _ _ _ h8 => exact ⟨_, h1, h3, h8⟩

/-- The answer to the call that starts a thread is the number of the new one. -/
theorem step_number (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : (os.spawn s.hist nn args).isSome = true) (h2 : s.threads j = none)
    (h3 : ∀ j' < j, (s.threads j').isSome = true) : r = j ∧ r < 2 ^ 64 - 1 := by
  cases hs with
  | call _ _ _ _ h4 =>
    obtain ⟨h5, h6⟩ := (h4 h1).2 j (by rw [h2]; rfl) h3
    exact ⟨h5, h5 ▸ h6⟩

/-- What the host answered. -/
theorem step_answer (hs : SStep img.code os hw s (.call k nn args r []) s') : ∃ v, os.answer s.hist nn args v s.mapped
    r [] := by
  cases hs with
  | call _ _ _ _ _ _ _ _ _ h9 => exact ⟨_, h9⟩

theorem quiet_call (hn : tr[n]? = some (s, .call k nn args r [])) (ht : s.threads k = some t)
    (h : Quiet (img.ann t.rip)) : NoLock tr img n := by
  have h1 : tr.op img n = (img.ann t.rip).bind fun q => (some t).map fun t => q.read t := by
    rw [STrace.op, hn]
    show (s.threads k).bind _ = _
    rw [ht]
    cases h2 : img.ann t.rip with
    | none =>
      show Option.map _ (img.ann t.rip) = _
      rw [h2]
      rfl
    | some q =>
      show Option.map _ (img.ann t.rip) = _
      rw [h2]
      rfl
  exact fun l => ⟨fun r h2 => (h.no (h1.symm.trans h2)).1 l r rfl, fun h2 => (h.no (h1.symm.trans h2)).2 l rfl⟩

theorem plain_call (hn : tr[n]? = some (s, .call k nn args r []))
    (h : ∀ a len, img.io.reads nn args = some (a, len) ∨ img.io.fills nn args = some (a, len) →
      ∀ b, a ≤ b → b < a + len → B.own b = some k) : Plain tr img B n := by
  intro y hy
  rw [STrace.touches, hn] at hy
  change y ∈ _ ++ _ ++ [] at hy
  rw [List.append_nil] at hy
  rcases List.mem_append.mp hy with hy | hy <;> obtain ⟨⟨a, len⟩, h1, rfl⟩ := List.mem_map.mp hy
  · exact ⟨rfl, rfl, h a len (.inl (Option.mem_toList.mp h1))⟩
  · exact ⟨rfl, rfl, h a len (.inr (Option.mem_toList.mp h1))⟩

/-- What a call that maps nothing leaves of its thread. -/
theorem call_self (hm : os.maps (t.reg .rax) t.args r = none) :
    ∃ t', (callState os hw s k t r []).threads k = some t' ∧ t'.done = os.exits (t.reg .rax) ∧
      norm t' = { called os hw (norm t) r with done := os.exits (t.reg .rax) } ∧ (t.buf = [] → t'.buf = []) ∧
      ∀ b, t'.view (callState os hw s k t r []).mem b = t.view s.mem b := by
  refine ⟨_, if_pos rfl, rfl, rfl, fun h => ?_, fun b => ?_⟩
  · show (if _ then [] else t.buf ++ []) = []
    rw [h]
    split <;> rfl
  · rw [callState, hm]
    show (if _ then [] else t.buf ++ []).foldl (fun (m : Bytes) (p : Pending) => p.apply m)
      (if _ then (let d1 := drainAll k t.buf s.mem s.stale; drainAll k [] d1.1 d1.2) else (s.mem, s.stale)).1 b = _
    split
    · show (drainAll k t.buf s.mem s.stale).1 b = _
      rw [drainAll_fst]
      rfl
    · rw [List.append_nil]
      rfl

theorem went_call (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .call k nn args r [])) (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : os.spawn s.hist (σ.t.reg .rax) σ.t.args = none)
    (h3 : os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : Keeps os (σ.t.reg .rax) σ.t.args r)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own) (h5 : Quiet (img.ann σ.t.rip))
    (h6 : r < 2 ^ 64 → P k ⟨called os hw σ.t r, σ.own, σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.call k nn args r []) s' k := by
  obtain ⟨_, a0, _, hr⟩ := step_code hs
  cases ht.symm.trans a0
  obtain ⟨_, a1, a2, rfl, rfl, rfl, _⟩ := step_call hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  obtain ⟨t₁, c1, c2, c3, c4, c5⟩ := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) h3
  refine ⟨_, .run rfl nofun ⟨h1, h2, h3, h0⟩ (plain_call hn fun a len h => ?_) (quiet_call hn ht h5),
    fun t' ht' _ => ?_⟩
  · exact fun b e1 e2 => (hown b).mp (h4.within a len h b e1 e2)
  · cases c1.symm.trans ht'
    refine ⟨_, ?_, h6 hr⟩
    refine ⟨?_, hown, hval.trans (mask_congr fun b _ => (c5 b).symm), fun l => (hs'.stand l).mono,
      fun h => c4 (hs'.clean h), hs'.alone⟩
    rw [c3]
    exact congrArg (fun c => { called os hw (norm t) r with done := c }) (a2.trans h1.symm)

theorem went_exit (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .call k nn args r [])) (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = true) (h2 : ∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none)
    (h3 : ∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = none)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own) (h5 : Quiet (img.ann σ.t.rip)) (h6 : σ.clean)
    (h7 : ∀ l, σ.stand l = .out ∨ ∃ f, σ.stand l = .fresh f) :
    Went tr img os W P n B s (.call k nn args r []) s' k := by
  obtain ⟨_, a1, a2, rfl, rfl, rfl, _⟩ := step_call hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  obtain ⟨t₁, c1, c2, _⟩ := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) (h3 r)
  refine ⟨_, .finish rfl h1 (h2 _) (h3 r) (plain_call hn fun a len h => ?_) (quiet_call hn ht h5)
    ((bufOf_some ht).trans (hs'.clean h6)) (fun l e he => ?_) (.inl h0), fun t' ht' hd => ?_⟩
  · exact fun b e1 e2 => (hown b).mp (h4.within a len h b e1 e2)
  · have d1 := hstand l
    rcases h7 l with d2 | ⟨f, d2⟩ <;> rw [show st l = _ from d2] at d1
    · exact d1.2 e he
    · rw [d1.2.1] at he
      cases he
  · cases c1.symm.trans ht'
    cases (c2.trans h1).symm.trans hd

/-- Threads fill the numbers from below. -/
def Few (s : SState) : Prop := ∃ N, ∀ j, N ≤ j → s.threads j = none

theorem Few.goes (h : Few s) (hs : SStep img.code os hw s e s') (hc : Calm e) : Few s' := by
  obtain ⟨N, h⟩ := h
  refine ⟨N + 1, fun j hj => ?_⟩
  have h1 := h j (Nat.le_of_succ_le hj)
  refine Classical.byContradiction fun h2 => ?_
  obtain ⟨k, n, args, r, ps, rfl, _⟩ := calm_none hs hc h1 h2
  cases (show ps = [] from hc)
  exact (step_new hs h1 h2).2 N hj (h N (Nat.le_refl N))

/-- The first free number. -/
theorem Few.first (h : Few s) : ∃ j, s.threads j = none ∧ ∀ j' < j, (s.threads j').isSome = true := by
  obtain ⟨N, h⟩ := h
  have h1 := h N (Nat.le_refl N)
  clear h
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h2 : ∃ j < N, s.threads j = none
    · obtain ⟨j, h3, h4⟩ := h2
      exact ih j h3 h4
    · exact ⟨N, h1, fun j hj => Option.isSome_iff_ne_none.mpr fun h3 => h2 ⟨j, hj, h3⟩⟩

theorem handed_other {own : Nat → Option Nat} (hj : j ≠ k) :
    handed own Q (some j) b = some k ↔ ¬ Q b ∧ own b = some k := by
  by_cases h : Q b
  · rw [handed_in h]
    exact ⟨fun h1 => absurd (Option.some.inj h1) hj, fun h1 => absurd h h1.1⟩
  · rw [handed_out h]
    exact ⟨fun h1 => ⟨h, h1⟩, And.right⟩

theorem Stands.born {st : Stand} (h : Stands tr img n g k st) (hj : ∀ e ∈ g.line, e.1 ≠ j) :
    Stands tr img (n + 1) g j st.born := by
  cases st with
  | fresh f => exact h
  | _ => exact ⟨h.1, hj⟩

/-- The thread the call starts, at `entry` on the stack `sp`. -/
def newborn (os : Os) (t : Thread) (entry sp : Nat) : Thread :=
  ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
    os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, (entry, t.args.getD 2 0), false⟩

theorem went_spawn (hw' : World tr img W n B s) (ho : Ordered tr img W n B fun _ => none) (hf : Few s)
    (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .call k nn args r [])) (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : (os.spawn s.hist (σ.t.reg .rax) σ.t.args).isSome = true)
    (h3 : ∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = none)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own)
    (h5 : Quiet (img.ann σ.t.rip)) (h6 : ∀ b, Q b → σ.own b)
    (h7 : ∀ j, s.threads j = none → σ.deal.kids j = none)
    (h8 : ∀ r h entry sp, r < 2 ^ 64 - 1 → σ.deal.kids r = none →
      os.spawn h (σ.t.reg .rax) σ.t.args = some (entry, sp) →
      P k ⟨called os hw σ.t r, fun b => ¬ Q b ∧ σ.own b, mask (fun b => ¬ Q b ∧ σ.own b) σ.val,
        σ.stand, True, False, σ.deal.started r ⟨(entry, σ.t.args.getD 2 0), R⟩⟩)
    (h9 : ∀ j h entry sp, os.spawn h (σ.t.reg .rax) σ.t.args = some (entry, sp) →
      P j ⟨⟨entry, fun q => if q = .rsp then word sp
          else word (os.spawnRegs (σ.t.reg .rax) σ.t.args σ.t.reg σ.t.flags q),
        os.spawnFlags (σ.t.reg .rax) σ.t.args σ.t.reg σ.t.flags, [], false,
          (entry, σ.t.args.getD 2 0), false⟩,
        Q, mask Q σ.val, fun l => (σ.stand l).born, True, False, ⟨R, fun _ => none⟩⟩) :
    ∃ B' entry sp, Act tr img os W n B s (.call k nn args r []) s' B' ∧ s.threads r = none ∧
      s'.threads r = some (newborn os t entry sp) ∧ (∀ j, s.threads j = none → s'.threads j ≠ none → j = r) ∧
      (∃ σ', Sees tr img (n + 1) B' s' r (newborn os t entry sp) σ' ∧ P r σ' ∧ σ'.deal = ⟨R, fun _ => none⟩) ∧
      ∀ t', s'.threads k = some t' →
        ∃ σ', Sees tr img (n + 1) B' s' k t' σ' ∧ P k σ' ∧
          σ'.deal = σ.deal.started r ⟨(entry, σ.t.args.getD 2 0), R⟩ := by
  obtain ⟨_, a0, _, hr⟩ := step_code hs
  cases ht.symm.trans a0
  obtain ⟨j, d1, d2⟩ := hf.first
  have hkeep := hs
  obtain ⟨_, a1, a2, rfl, rfl, rfl, a3⟩ := step_call hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  obtain ⟨rfl, hr'⟩ : r = j ∧ _ := step_number hkeep h2 d1 d2
  have hbuf : t.buf = [] := a3 h2
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hstand : ∀ l, Stands tr img n (B.ring l) k (st l) := hs'.stand
  obtain ⟨t₁, c1, c2, c3, c4, c5⟩ := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) (h3 r)
  have hmem : ∀ b, (callState os hw s k t r []).mem b = t.view s.mem b := fun b => by
    rw [← c5 b, view_empty (c4 hbuf)]
  have hjk : r ≠ k := fun h => by
    subst h
    cases d1.symm.trans ht
  obtain ⟨⟨entry, sp⟩, d3⟩ := Option.isSome_iff_exists.mp h2
  have d4 : ∀ j', j' ≠ k → (callState os hw s k t r []).threads j' =
      if (s.threads j').isNone ∧ (∀ i, i < j' → (s.threads i).isSome) then some (newborn os t entry sp)
      else s.threads j' := by
    intro j' hj'
    refine (if_neg hj').trans ?_
    rw [show os.spawn s.hist (t.reg .rax) t.args = some (entry, sp) from d3]
    rfl
  have d5 := (d4 r hjk).trans (if_pos ⟨by rw [d1]; rfl, d2⟩)
  have hnone : ∀ b, B.own b ≠ some r := fun b h => by
    rcases ho.owner b r h with h | ⟨e, h⟩
    · obtain ⟨_, h, _⟩ := (hw'.runs r).mp h
      cases d1.symm.trans h
    · obtain ⟨⟨_, h, _⟩, _⟩ := hw'.over h
      cases d1.symm.trans h
  refine ⟨_, entry, sp, .start (t := r) Q rfl h1 (h3 r) (plain_call hn fun a len h => ?_) (quiet_call hn ht h5) d1
    (by rw [d5]; exact nofun) (fun b hb => (hown b).mp (h6 b hb)) (.inl h0), d1, d5, fun j' e1 e2 => ?_,
    ⟨_, ?_, h9 r _ entry sp d3, rfl⟩, fun t' ht' => ?_⟩
  · exact fun b e1 e2 => (hown b).mp (h4.within a len h b e1 e2)
  · have e3 := (step_new hkeep e1 e2).2
    rcases Nat.lt_trichotomy j' r with h | h | h
    · have e4 := d2 j' h
      rw [e1] at e4
      cases e4
    · exact h
    · exact absurd d1 (e3 r h)
  · refine ⟨rfl, fun b => ?_, ?_, fun l => (hstand l).born fun e he h => ?_, fun _ => rfl, False.elim⟩
    · exact (or_iff_left (hnone b)).symm.trans handed_some.symm
    · show mask Q val = mask Q (callState os hw s k t r []).mem
      rw [hval, mask_mask h6]
      exact mask_congr fun b _ => (hmem b).symm
    · have hsh : (B.ring l).shared = true := by
        have h3 := hstand l
        cases h2 : st l with
        | fresh f =>
          rw [h2] at h3
          change e ∈ (B.ring l).line at he
          rw [h3.2.1] at he
          cases he
        | _ =>
          rw [h2] at h3
          exact h3.1
      obtain ⟨_, h1, _⟩ := (hw'.runs e.1).mp ((ho.ring l hsh).live e he)
      rw [h] at h1
      cases d1.symm.trans h1
  · cases c1.symm.trans ht'
    refine ⟨_, ?_, h8 r _ entry sp hr' (h7 r d1) d3, rfl⟩
    refine ⟨?_, fun b => ?_, ?_, fun l => (hstand l).mono, fun _ => c4 hbuf, False.elim⟩
    · rw [c3]
      exact congrArg (fun c => { called os hw (norm t) r with done := c }) (a2.trans h1.symm)
    · exact (and_congr_right fun _ => hown b).trans (handed_other hjk).symm
    · show mask _ val = _
      rw [hval, mask_mask fun _ h => h.2]
      exact mask_congr fun b _ => (c5 b).symm

/-- The call that waits for the end of thread `j`, which has ended: the thread owns what that one left. -/
theorem went_join {c i : Nat} {g : GReg} {K : Kid} (hw' : World tr img W n B s)
    (ho : Ordered tr img W n B fun _ => none)
    (hs' : Sees tr img n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .call k nn args r [])) (hs : SStep img.code os hw s (.call k nn args r []) s')
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : ∀ h, os.spawn h (σ.t.reg .rax) σ.t.args = none)
    (h3 : ∀ r, os.maps (σ.t.reg .rax) σ.t.args r = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = none)
    (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own) (h5 : img.ann σ.t.rip = some (.join g) ∧ σ.t.reg g = c)
    (hj : B.done j = some i) (hu : s.threads j = some u)
    (hc : img.decl.ctxOf u.entry = some c) (hkj : k ≠ j)
    (hb : K.brings (fun b => B.own b = some j) (mask (fun b => B.own b = some j) s.mem))
    (h6 : ∀ r own val, r < 2 ^ 64 → (∀ b, σ.own b → val b = σ.val b) → (∀ b, own b → ¬ σ.own b) →
      K.brings own (mask own val) →
      P k ⟨called os hw σ.t r, fun b => own b ∨ σ.own b, mask (fun b => own b ∨ σ.own b) val, σ.stand, σ.clean,
        σ.alone, σ.deal.joined j⟩) :
    Act tr img os W n B s (.call k nn args r []) s'
      ⟨handed B.own (fun b => B.own b = some j) (some k), B.ring, pendAfter tr img n B, B.live, B.done⟩ ∧
    ∀ t', s'.threads k = some t' → ∃ σ', Sees tr img (n + 1)
      ⟨handed B.own (fun b => B.own b = some j) (some k), B.ring, pendAfter tr img n B, B.live, B.done⟩ s' k t' σ' ∧
      P k σ' ∧ σ'.deal = σ.deal.joined j := by
  obtain ⟨_, a0, _, hr⟩ := step_code hs
  cases ht.symm.trans a0
  obtain ⟨_, a1, a2, rfl, rfl, rfl, _⟩ := step_call hs
  cases ht.symm.trans a1
  obtain ⟨v, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  obtain ⟨t₁, c1, c2, c3, c4, c5⟩ := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) (h3 r)
  have hop : tr.op img n = some (.join c) := by
    rw [STrace.op, hn]
    show (s.threads k).bind _ = _
    rw [ht]
    show Option.map _ (img.ann t.rip) = _
    rw [show img.ann t.rip = _ from h5.1]
    rw [← h5.2]
    rfl
  have hk : tr.thread n = some k := by rw [STrace.thread, hn]; rfl
  have hview : ∀ b, B.own b = some j → t.view s.mem b = s.mem b := fun b h => by
    refine fold_apart fun p hp h7 => ?_
    have h8 := hw'.buffered ho (k := k) (by rw [bufOf_some ht]; exact hp) h7.1 h7.2
    exact hkj (Option.some.inj (h8.symm.trans h))
  refine ⟨.join rfl nofun ⟨h1, h2 _, h3 r, .inl h0⟩ (plain_call hn fun a len h b e1 e2 => (hown b).mp
      (h4.within a len h b e1 e2))
    hk hop hj hu hc, fun t' ht' => ?_⟩
  cases c1.symm.trans ht'
  refine ⟨_, ?_, h6 r (fun b => B.own b = some j) (t.view s.mem) hr (fun b h => ?_) (fun b h h7 => ?_) ?_, rfl⟩
  · refine ⟨?_, fun b => ?_, mask_congr fun b _ => (c5 b).symm, fun l => (hs'.stand l).mono,
      fun h => c4 (hs'.clean h), hs'.alone⟩
    · rw [c3]
      exact congrArg (fun c => { called os hw (norm t) r with done := c }) (a2.trans h1.symm)
    · exact (or_congr_right (hown b)).trans (handed_some (Q := fun b => B.own b = some j)).symm
  · show _ = val b
    rw [hval, mask_in h]
  · exact hkj (Option.some.inj (((hown b).mp h7).symm.trans h))
  · rwa [show mask (fun b => B.own b = some j) (t.view s.mem) = mask _ s.mem from mask_congr hview]

end Gabbro.Core.S.Ledger
