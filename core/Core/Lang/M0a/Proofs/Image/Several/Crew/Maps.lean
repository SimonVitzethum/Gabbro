module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Goes

/-
  The calls by which a thread gets memory (`went_map`) and gives it back (`went_unmap`), and the events that end a call
  without an answer (`went_away`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a.OnS (drainAll_fst)

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B : Book} {a b k len n nn r : Nat}
  {args : List Nat} {s s' : SState} {t u : Thread} {e : SEv} {P : Nat → Sight → Prop}
  {T : How → Nat → Sight → Prop} {σ : Sight}

/-- What the host hands out is apart from all that is mapped, but where the program names the place. -/
def Apart (os : Os) : Prop := ∀ hist n args view mapped r ps a len a' len', os.answer hist n args view mapped r ps →
  os.maps n args r = some (a, len) → (a', len') ∈ mapped → os.fixed n = true ∨ a + len ≤ a' ∨ a' + len' ≤ a

/-- What a call that maps the range leaves of its thread and of memory. -/
theorem call_fresh (hm : os.maps (t.reg .rax) t.args r = some (a, len)) :
    ∃ t', (callState os hw s k t r []).threads k = some t' ∧ t'.done = os.exits (t.reg .rax) ∧
      norm t' = { called os hw (norm t) r with done := os.exits (t.reg .rax) } ∧ t'.buf = [] ∧
      ∀ b, t'.view (callState os hw s k t r []).mem b =
        if a ≤ b ∧ b < a + len ∧ os.persistent b = false ∧ os.zeroesMaps = true then 0 else t.view s.mem b := by
  have h1 : ((os.maps (t.reg .rax) t.args r).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)) = true := by
    rw [hm]
    rfl
  have h2 : (if ((os.maps (t.reg .rax) t.args r).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)) = true
      then [] else t.buf ++ [] : List Pending) = [] := if_pos h1
  refine ⟨_, if_pos rfl, rfl, rfl, h2, fun b => ?_⟩
  have h3 : ∀ (u : Thread) m, u.buf = [] → u.view m b = m b := fun u m h => by rw [view_empty h]
  refine (h3 _ _ h2).trans ?_
  rw [callState, hm]
  show (if _ then 0 else (drainAll k [] (drainAll k t.buf s.mem s.stale).1 _).1 b) = _
  refine if_congr Iff.rfl rfl ?_
  show (drainAll k t.buf s.mem s.stale).1 b = _
  rw [drainAll_fst]
  rfl

/-- What a mapping call hands out is nobody's, no lock's, and comes after every earlier access of it. -/
theorem Land.fresh (h : Land tr img os W n B s) (hp : Plain tr img B n) (hn : tr[n]? = some (s, .call k nn args r []))
    (hs : SStep img.code os hw s (.call k nn args r []) s') (h1 : os.maps nn args r = some (a, len))
    (h2 : os.fixed nn = false) (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hdis : Apart os) (hlt : b < 2 ^ 64)
    (hb : a ≤ b ∧ b < a + len) :
    Idle tr img W n B b ∧ (∀ i < n + 1, Hits tr img i b → i = n ∨ SHb tr img i n) ∧
      ∀ j, ∀ x ∈ pendAfter tr img n B j, ¬ Hits tr img x b := by
  obtain ⟨v, h3⟩ := step_answer hs
  have h4 : Idle tr img W n B b := (h.idle b hlt).resolve_left fun ⟨q, h5, h6⟩ => by
    rcases hdis _ _ _ _ _ _ _ a len q.1 q.2 h3 h1 h5 with h7 | h7 | h7
    · cases h2.symm.trans h7
    · exact absurd (Nat.lt_of_lt_of_le hb.2 h7) (Nat.not_lt.mpr h6.1)
    · exact absurd (Nat.lt_of_lt_of_le h6.2 h7) (Nat.not_lt.mpr hb.1)
  refine ⟨h4, fun i hi h5 => ?_, fun j x hx h5 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · obtain ⟨_, _, h6, h7, h8⟩ | ⟨f, h6, h7, h8, u, k', nn', args', a', len', h9, h10, h11, h12⟩ := h4.hits i hi h5
      · exact .inr (crash_lt h8 (Nat.le_of_lt h6) h7)
      have h13 : SHb tr img f n := .sync ⟨h6, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨u, k', nn', args', [], (a', len'), s, k, nn, args, r, [], (a, len), h9, h10, hn, (hmap _ _ _).symm.trans h1,
          Nat.lt_of_le_of_lt h11 hb.2, Nat.lt_of_le_of_lt hb.1 h12, h8⟩))))))))⟩
      exact .inr (h7.elim (fun h7 => h7 ▸ h13) fun h7 => h7.trans h13)
    · exact .inl hi
  · rcases held_sub hx with h6 | ⟨rfl, _⟩
    · exact h4.pend j x h6 h5
    · exact hp.idle h4.own h5

/-- The thread is given memory that was nobody's. -/
theorem went_map (hl : Land tr img os W n B s) (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .call k nn args r [])) (hs : SStep img.code os hw s (.call k nn args r []) s')
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hdis : Apart os)
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : os.spawn s.hist (σ.t.reg .rax) σ.t.args = none)
    (h3 : os.maps (σ.t.reg .rax) σ.t.args r = some (a, len)) (hf : os.fixed (σ.t.reg .rax) = false)
    (hq : Whole (a, len)) (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own) (h5 : Quiet (img.ann σ.t.rip))
    (h6 : ∀ val, r < 2 ^ 64 → (∀ b, a ≤ b ∧ b < a + len → ¬ σ.own b) →
      (∀ q ∈ os.loaded, a + len ≤ q.1 ∨ q.1 + q.2 ≤ a) → (∀ b, σ.own b → val b = σ.val b) →
      (∀ b, a ≤ b ∧ b < a + len → os.persistent b = false → os.zeroesMaps = true → val b = 0) →
      P k ⟨called os hw σ.t r, fun b => (a ≤ b ∧ b < a + len) ∨ σ.own b,
        mask (fun b => (a ≤ b ∧ b < a + len) ∨ σ.own b) val, σ.stand, σ.clean, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.call k nn args r []) s' k := by
  obtain ⟨_, a0, _, hr⟩ := step_code hs
  cases ht.symm.trans a0
  have hs2 := hs
  obtain ⟨_, a1, a2, rfl, rfl, rfl, _⟩ := step_call hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  have hp : Plain tr img B n := plain_call hn fun a len h b e1 e2 => (hown b).mp (h4.within a len h b e1 e2)
  have hf := fun b (hb : a ≤ b ∧ b < a + len) => hl.fresh hp hn hs2 h3 hf hmap hdis
    (Nat.lt_of_lt_of_le hb.2 (hq.2.2.trans (Nat.pow_le_pow_right (Nat.succ_pos 1) (by decide)))) hb
  have hno : ∀ b, a ≤ b ∧ b < a + len → ¬ own b := fun b hb h => by
    cases (hf b hb).1.own.symm.trans ((hown b).mp h)
  obtain ⟨v, h7⟩ := step_answer hs2
  obtain ⟨t₁, c1, c2, c3, c4, c5⟩ := call_fresh (os := os) (hw := hw) (s := s) (k := k) (t := t) h3
  refine ⟨_, .gain rfl h1 h2 h3 hp (quiet_call hn ht h5) (fun b hb => (hf b hb).2)
    (fun l b h9 hb => (hf b hb).1.locks l h9) fun b hb => (hf b hb).1.own, fun t' ht' _ => ?_⟩
  cases c1.symm.trans ht'
  refine ⟨_, ?_, h6 (t₁.view (callState os hw s k t r []).mem) hr hno (fun q hq => ?_) (fun b hb => ?_) fun b hb h8 h9
      => ?_⟩
  · refine ⟨?_, fun b => (or_congr_right (hown b)).trans
      (handed_some (Q := fun b => a ≤ b ∧ b < a + len)).symm, rfl, fun l => (hs'.stand l).mono,
      fun _ => c4, hs'.alone⟩
    rw [c3]
    exact congrArg (fun c => { called os hw (norm t) r with done := c }) (a2.trans h1.symm)
  · rcases hdis _ _ _ _ _ _ _ a len q.1 q.2 h7 h3 (hl.loaded q hq) with h8 | h8
    · cases (show os.fixed (t.reg .rax) = false from ‹_›).symm.trans h8
    · exact h8
  · rw [c5, hval]
    exact (if_neg fun h8 => hno b ⟨h8.1, h8.2.1⟩ hb).trans (mask_in hb).symm
  · rw [c5]
    exact if_pos ⟨hb.1, hb.2, h8, h9⟩

/-- The thread has given memory back. -/
theorem went_unmap (hs' : Sees tr img W n B s k t σ) (ht : s.threads k = some t)
    (hn : tr[n]? = some (s, .call k nn args 0 [])) (hs : SStep img.code os hw s (.call k nn args 0 []) s')
    (h1 : os.exits (σ.t.reg .rax) = false) (h2 : os.spawn s.hist (σ.t.reg .rax) σ.t.args = none)
    (h3 : os.maps (σ.t.reg .rax) σ.t.args 0 = none) (h0 : os.unmaps (σ.t.reg .rax) σ.t.args = some (a, len))
    (hl : (a, len) ∉ os.loaded) (h4 : CallsIn img (σ.t.reg .rax) σ.t.args σ.own) (h5 : Quiet (img.ann σ.t.rip))
    (h6 : ∀ b, a ≤ b ∧ b < a + len → σ.own b ∧ ∀ l, ¬ W.keeps l b)
    (h7 : P k ⟨called os hw σ.t 0, fun b => ¬ (a ≤ b ∧ b < a + len) ∧ σ.own b,
      mask (fun b => ¬ (a ≤ b ∧ b < a + len) ∧ σ.own b) σ.val, σ.stand, σ.clean, σ.alone, σ.deal⟩) :
    Went tr img os W P n B s (.call k nn args 0 []) s' k := by
  obtain ⟨_, a1, a2, rfl, rfl, rfl, _⟩ := step_call hs
  cases ht.symm.trans a1
  obtain ⟨u, own, val, st, cl, al, de⟩ := σ
  cases hs'.self
  have hown : ∀ b, own b ↔ B.own b = some k := hs'.own
  have hval : val = mask own (t.view s.mem) := hs'.val
  obtain ⟨t₁, c1, c2, c3, c4, c5⟩ := call_self (os := os) (hw := hw) (s := s) (k := k) (t := t) h3
  refine ⟨_, .lose rfl h1 h2 h3 h0 hl (plain_call hn fun a len h b e1 e2 => (hown b).mp (h4.within a len h b e1 e2))
    (quiet_call hn ht h5) (fun b hb => (hown b).mp (h6 b hb).1) fun l b hb => (h6 b hb).2 l, fun t' ht' _ => ?_⟩
  cases c1.symm.trans ht'
  refine ⟨_, ?_, h7⟩
  refine ⟨?_, fun b => (and_congr_right fun _ => hown b).trans (handed_none (Q := fun b => a ≤ b ∧ b < a + len)).symm,
    ?_, fun l => (hs'.stand l).mono, fun h => c4 (hs'.clean h), hs'.alone⟩
  · rw [c3]
    exact congrArg (fun c => { called os hw (norm t) 0 with done := c }) (a2.trans h1.symm)
  · show mask _ val = _
    rw [hval, mask_mask fun _ h => h.2]
    exact mask_congr fun b _ => (c5 b).symm

/-- A look that finds no answer leaves the thread at a place of the text. -/
theorem Case.missed (h : Case img os hw W T k σ) (hc : img.code σ.t.rip = some .syscall)
    (hl : os.looks (σ.t.reg .rax) σ.t.args = true) :
    Quiet (img.ann σ.t.rip) ∧ T .miss k { σ with t := missed hw σ.t } := by
  cases h with
  | step h1 h2 | take h1 h2 =>
    cases hc.symm.trans h1
    exact absurd rfl h2.2.1
  | look h1 | enter h1 | leave h1 => cases hc.symm.trans h1
  | call _ _ _ _ _ _ h2 _ h1 => exact ⟨h2, h1 hl⟩
  | exit _ _ _ _ h1 | spawn _ _ _ _ _ h1 | join _ _ _ _ h1 | map _ _ _ _ h1 => cases h1.looks.symm.trans hl
  | unmap _ _ _ _ _ _ h1 => cases h1.symm.trans hl

/-- A signal that ends a wait leaves the thread at a place of the text. -/
theorem Case.woken (h : Case img os hw W T k σ) (hc : img.code σ.t.rip = some .syscall)
    (hb : os.blocks (σ.t.reg .rax) σ.t.args = true) (hs : os.signals = true) :
    Quiet (img.ann σ.t.rip) ∧ T .intr k { σ with t := woken hw σ.t } := by
  have no : ¬ (os.blocks (σ.t.reg .rax) σ.t.args = false ∨ os.signals = false) := fun h =>
    h.elim (fun h => by cases h.symm.trans hb) fun h => by cases h.symm.trans hs
  cases h with
  | step h1 h2 | take h1 h2 =>
    cases hc.symm.trans h1
    exact absurd rfl h2.2.1
  | look h1 | enter h1 | leave h1 => cases hc.symm.trans h1
  | call _ _ _ _ _ _ h2 _ _ h1 => exact ⟨h2, h1 hb hs⟩
  | exit _ _ _ _ h1 | spawn _ _ _ _ _ h1 | join _ _ _ _ h1 | map _ _ _ _ h1 => exact absurd h1.blocks no
  | unmap _ _ _ _ _ _ _ h1 => exact absurd h1 no

/-- An event that moves only the registers of its thread. -/
theorem went_away (hs' : Sees tr img W n B s k t σ) (hc : Calm e) (hd : ∀ k p, e ≠ .drain k p) (h1 : Free img os s e)
    (h2 : Plain tr img B n) (h3 : NoLock tr img n) (h4 : s'.mem = s.mem) (h5 : s'.threads k = some u)
    (h6 : u.buf = t.buf) (h7 : P k { σ with t := norm u }) : Went tr img os W P n B s e s' k := by
  refine ⟨_, .run hc hd h1 h2 h3, fun t' ht' _ => ?_⟩
  cases h5.symm.trans ht'
  refine ⟨_, ?_, h7⟩
  refine ⟨rfl, hs'.own, ?_, fun l => (hs'.stand l).mono, fun h => h6.trans (hs'.clean h), hs'.alone⟩
  rw [Thread.view, h4, h6]
  exact hs'.val

end Gabbro.Core.S.Ledger
