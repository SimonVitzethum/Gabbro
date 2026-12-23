module

public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Proofs.Shown
public import Core.Trusted.Proofs.Solo.Walk
public import Core.Trusted.Runs.Fair

/-
  What a look at the answers finds. On both machines a `take` has exactly one outcome in every case, and after an ask it
  shows nothing exactly while the question is open, which is where `Waiting` lets a context wait.
-/

@[expose] public section

namespace Gabbro.Core

namespace Ref

variable {hw : Hw} {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {r q : Reg} {o : Option Step}

/-- A take of A runs in every state and has one outcome. -/
theorem Exec.take_iff : Exec hw s c l d tl (.take r q) o l' ↔ o = none ∧ l' = { l with
    msg := upd l.msg r (shownAnswer s c (l.reg q)),
    msgLab := upd l.msgLab r (joinLabel (l.lab q) l.ctlLab),
    taken := upd l.taken r s.received.length,
    pc := l.pc + 1 } := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .take r q

/-- A context at a take of a question it asked waits exactly where the take shows nothing. -/
theorem waiting_at_take {code : Code} {device : Ctx → Bool} {u : CSys} (he : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some (.take r q)) (ha : (c, (u.ctl c).reg q) ∈ u.ref.askedBy) :
    Waiting code device u c ↔ shownAnswer u.ref c ((u.ctl c).reg q) = none := by
  rw [shown_none_of_asked ha]
  constructor
  · intro h
    cases h with
    | answer _ h1 h2 => cases hi.symm.trans h1; exact h2
    | lock _ h1 => cases hi.symm.trans h1
    | join _ h1 => cases hi.symm.trans h1
    | poll _ h1 => cases hi.symm.trans h1
    | pollAsked _ h1 => cases hi.symm.trans h1
    | preempt _ h1 => cases hi.symm.trans h1
  · exact .answer he hi

end Ref

namespace Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {f : Nat → Nat → Nat} {n c : Nat} {t v v' : TCtl} {r q : Reg} {e : Ev}

/-- Of the indices below a bound with a property, one is the last. -/
theorem exists_last {P : Nat → Prop} : ∀ {n : Nat}, (∃ k, k < n ∧ P k) →
    ∃ k, k < n ∧ P k ∧ ∀ i, i < n → P i → i ≤ k := by
  intro n
  induction n with
  | zero => rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro ⟨k, hk, hp⟩
    by_cases hn : P n
    · exact ⟨n, Nat.lt_succ_self n, hn, fun i hi _ => Nat.le_of_lt_succ hi⟩
    · have hl : ∀ i, i < n + 1 → P i → i < n := fun i hi h =>
        (Nat.lt_succ_iff_lt_or_eq.mp hi).resolve_right fun h' => hn (h' ▸ h)
      obtain ⟨m, h1, h2, h3⟩ := ih ⟨k, hl k hk hp, hp⟩
      exact ⟨m, Nat.lt_succ_of_lt h1, h2, fun i hi h => h3 i (hl i hi h) h⟩

/-- The answers a context got before one of its own events reach it there. -/
theorem Execution.WellFormed.heard (h : x.WellFormed) (he : x.event n = some e) (hc : e.ctx = c)
    (hf : e.ofHw = false) {j : Nat} {msg : Message} (hj : x.event j = some (.recv c msg)) (hl : j < n) : Hb x j n :=
  (h.poTotal j n _ _ (Nat.ne_of_lt hl) hj he hc.symm rfl hf).elim .po fun hp =>
    absurd (h.hbForward _ _ (.po hp)) (Nat.lt_asymm hl)

/-- The two rules of a look exclude each other, and each has one outcome. -/
theorem Silent.take_one (h : x.WellFormed) (h1 : Silent x f c n t (.take r q) v)
    (h2 : Silent x f c n t (.take r q) v') : v = v' := by
  cases h1 with
  | take _ _ j msg a1 a2 a3 a4 a5 a6 a7 =>
    cases h2 with
    | take _ _ j' msg' b1 b2 b3 b4 b5 b6 b7 =>
      have hj : j' = j := by
        rcases a5 j' msg' b1 b2 b3 b4 with h3 | h3
        · exact h3
        · rcases b5 j msg a1 a2 a3 a4 with h4 | h4
          · exact h4.symm
          · exact absurd (h.hbForward _ _ h4) (Nat.lt_asymm (h.hbForward _ _ h3))
      subst hj
      cases a1.symm.trans b1
      rfl
    | takeNone _ _ b1 _ => exact (b1.elim a6 fun h3 => a4 (h3 j msg a1 a2 a3)).elim
  | takeNone _ _ a1 a2 =>
    cases h2 with
    | take _ _ j msg b1 b2 b3 b4 b5 b6 b7 => exact (a1.elim b6 fun h3 => b4 (h3 j msg b1 b2 b3)).elim
    | takeNone => rfl

/-- The two rules of a look cover every case. -/
theorem Silent.take_some (h : x.WellFormed) (he : x.event n = some e) (hc : e.ctx = c) (hf : e.ofHw = false)
    (ha : AtTick x c n) : ∃ v, Silent x f c n t (.take r q) v := by
  by_cases ho : x.OpenAsk n c (t.reg q)
  · exact ⟨_, .takeNone r q (.inl ho) ha⟩
  by_cases hn : ∃ j, j < n ∧ ∃ msg, x.event j = some (.recv c msg) ∧ msg.qid = t.reg q ∧ ¬ x.CrashBetween j n
  · obtain ⟨j, h1, ⟨msg, h2, h3, h4⟩, h5⟩ := exists_last hn
    refine ⟨_, .take r q j msg h2 h3 (h.heard he hc hf h2 h1) h4 (fun j' msg' h6 h7 h8 h9 => ?_) ho ha⟩
    rcases Nat.lt_or_eq_of_le (h5 j' (h.hbForward _ _ h8) ⟨msg', h6, h7, h9⟩) with h11 | h11
    · exact .inr (h.heard h2 rfl rfl h6 h11)
    · exact .inl h11
  · exact ⟨_, .takeNone r q (.inr fun j msg h1 h2 h3 => Classical.byContradiction fun h4 =>
      hn ⟨j, h.hbForward _ _ h3, msg, h1, h2, h4⟩) ha⟩

/-- After an ask a look shows nothing exactly while the question is open. -/
theorem Silent.take_none_iff (h : x.WellFormed) (he : x.event n = some e) (hc : e.ctx = c) (hf : e.ofHw = false)
    (ha : ∃ i, i < n ∧ x.event i = some (.ask c (t.reg q)) ∧ ¬ x.CutBefore i n)
    (hs : Silent x f c n t (.take r q) v) : v.msg r = none ↔ x.OpenAsk n c (t.reg q) := by
  cases hs with
  | take _ _ j msg _ _ _ _ _ h6 _ =>
    refine iff_of_false (fun h7 => ?_) h6
    have h8 : (if r = r then some (j, msg) else t.msg r) = none := h7
    rw [if_pos rfl] at h8
    cases h8
  | takeNone _ _ h1 _ =>
    refine ⟨fun _ => h1.elim id fun h2 => Classical.byContradiction fun h3 => ?_, fun _ => if_pos rfl⟩
    obtain ⟨i, h4, h5, h6⟩ := ha
    obtain ⟨j, m, h7, h8, h9, h10⟩ := answered_of_closed h3 h4 h5 h6
    exact h10 ((h.cutBefore (h.lt_size he)).mpr (h2 j m h8 h9 (h.heard he hc hf h8 h7)))

end Axiomatic

end Gabbro.Core
