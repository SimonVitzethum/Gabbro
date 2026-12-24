module

public import Core.Trusted.Proofs.Satisfied.Raise.Text

/-
  The second part of the run: the timer takes the request, sees its deadline passed and raises its line.
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Two ticks asked for are a deadline of one. -/
theorem deadline_one {a b : Nat} (ha : a = 2) (hb : b = 1) : ArithOp.eval .sub a b % 2 ^ 64 = 1 := by
  subst ha hb
  have key : ∀ n, 1 < n → (2 + n - 1 % n) % n = 1 := fun n hn => by
    rw [Nat.mod_eq_of_lt hn, show 2 + n - 1 = 1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hn]
  exact key (2 ^ 64) (Nat.one_lt_two_pow (Nat.succ_ne_zero 63))

/-- A deadline of one is one. -/
theorem deadline_pos {a b : Nat} (ha : a = 2) (hb : b = 1) : ArithOp.eval .sub a b % 2 ^ 64 ≠ 0 := by
  rw [deadline_one ha hb]
  exact Nat.one_ne_zero

/-- A clock that counted a tick shows no zero. -/
theorem counted_pos {tl : List (Ctx × Nat)} {c : Ctx} (h : (c, 1) ∈ tl) : 1 ≤ countingClock 0 1 tl % 2 ^ 64 := by
  have h1 : 1 ≤ (tl.map Prod.snd).sum := by
    induction tl with
    | nil => cases h
    | cons a r ih =>
      show 1 ≤ a.2 + (r.map Prod.snd).sum
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)
  show 1 ≤ min (0 + (tl.map Prod.snd).sum / 1) (2 ^ 64 - 1) % 2 ^ 64
  have key : ∀ n m, 1 < n → 1 ≤ m → 1 ≤ min m (n - 1) % n := fun n m hn hm => by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [Nat.div_one, Nat.zero_add]
  exact key (2 ^ 64) _ (Nat.one_lt_two_pow (Nat.succ_ne_zero 63)) h1

/-- What the timer reads from its clock is no zero. -/
theorem clock_pos {a : Nat} {s : State} {tl : List (Ctx × Domain × Nat)}
    (ha : a = countingClock 0 1 (s.clockTicks (fun _ => true) 1) % 2 ^ 64) (ht : s.ticks = tl ++ [(1, 1, 1)])
    (hd : s.dom 1 = 1) : 1 ≤ a := by
  subst ha
  refine counted_pos (c := 1) (List.mem_map.mpr ⟨(1, 1, 1), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩)
  · rw [ht]
    exact List.mem_append_right _ List.mem_cons_self
  · rw [hd]
    rfl

/-- The clock has passed the deadline. -/
theorem deadline_past {a b : Nat} (hb : b = 1) (ha : 1 ≤ a) : ArithOp.eval .lt a b % 2 ^ 64 = 0 := by
  subst hb
  show (if a < 1 then 1 else 0) % 2 ^ 64 = 0
  rw [if_neg (Nat.not_lt.mpr ha), Nat.zero_mod]

/-- What the timer does until it has taken the request, in steps: it takes it at `e`. -/
@[expose] def takeRun (e : Event) : List Step :=
  beat 1 1 ++ (beat 1 1 ++ (beat 1 1 ++ (beat 1 1 true ++ (beat 1 1 true ++ (beat 1 1 ++
    ((.access 1 ⟨0, 0, true⟩ e none 1 :: beat 1 1) ++ (beat 1 1 ++ [])))))))

/-- What the timer does until it has read the clock, in steps: it reads `n`. -/
@[expose] def clockRun (n : Nat) : List Step := beat 1 1 ++ (beat 1 1 ++ ((.clockRead 1 n :: beat 1 1) ++ []))

/-- What the timer does until it has compared the clock with its deadline, in steps. -/
@[expose] def lookRun : List Step := beat 1 1 ++ (beat 1 1 ++ [])

/-- What the timer does then until it has raised its line, in steps: it raises it at `e`. -/
@[expose] def lineRun (e : Event) : List Step := beat 1 1 ++ ((.access 1 linePage e none 1 :: beat 1 1) ++ [])

/-- The state in which the timer has taken the request. -/
structure Taken (u : CSys) : Prop where
  runs : Runs u
  dom : u.ref.dom 1 = 1
  pc : (u.ctl 1).pc = 2 ^ 40 + 9
  regs : (u.ctl 1).reg 1 = 1 ∧ (u.ctl 1).reg 6 = 2 ∧ (u.ctl 1).reg 7 = 0
  cap : (u.ctl 1).cap 1 = linePage

/-- The state in which the timer has read the clock. -/
structure Read (u : CSys) : Prop where
  runs : Runs u
  dom : u.ref.dom 1 = 1
  pc : (u.ctl 1).pc = 2 ^ 40 + 13
  regs : (u.ctl 1).reg 1 = 1 ∧ (u.ctl 1).reg 2 = 1 ∧ (u.ctl 1).reg 7 = 0
  cap : (u.ctl 1).cap 1 = linePage
  clock : 1 ≤ (u.ctl 1).reg 3

/-- The state in which the timer has seen its deadline passed. -/
structure Due (u : CSys) : Prop where
  runs : Runs u
  dom : u.ref.dom 1 = 1
  pc : (u.ctl 1).pc = 2 ^ 40 + 15
  regs : (u.ctl 1).reg 1 = 1 ∧ (u.ctl 1).reg 7 = 0
  cap : (u.ctl 1).cap 1 = linePage

/-- **The timer takes the request.** -/
theorem timer_takes {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (blind : Bool) (lvl rev : Nat → Nat)
    {u : CSys} {e₀ : Event} (A : Asked e₀ u) :
    ∃ es v e, ReachesBy (CStep code decl (goodHw h blind lvl rev)) u es v ∧ emitted CEv.emit es = takeRun e ∧
      (e.ctx = 1 ∧ e.kind = .rmw ∧ e.loc = 0 ∧ e.order = .afterDevice ∧ e.part = {}) ∧
      Taken v ∧ v.ref.events = u.ref.events ++ [e] ∧ v.ctl 0 = u.ctl 0 ∧ v.ref.dom = u.ref.dom := by
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, hh, hw, ⟨-, hd⟩, -, ht, -⟩ := A
  obtain ⟨s, ctl, ua, tl⟩ := u
  have runs : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal decl u :=
    fun h1 h2 hf => Bool.false_ne_true (h2.symm.trans (hf 0 h1 D.program.1))
  have hs : s = { s with
      held := upd s.held 1 [⟨0, 0, true⟩, linePage], word := upd s.word 0 2, dom := upd s.dom 1 1 } := by
    rw [upd_at_same hh, upd_at_same hw, upd_at_same hd]
  -- The place of the timer's text is a name here, so that no checker counts up to it.
  have timer := D.timer
  have hc : ctl = upd ctl 1 { timerCtl with pc := 2 ^ 40 } := (upd_at_same ht).symm
  obtain ⟨B, hE⟩ : ∃ B, B = (2 : Nat) ^ 40 := ⟨_, rfl⟩
  have hB : 9 + B = 2 ^ 40 + 9 := by rw [hE, Nat.add_comm]
  rw [← hE] at timer hc
  clear hE
  rw [hs, hc]
  clear hh hw hd ht hs hc
  refine ⟨_, _, _,
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 0 (by omega)) (.const 0 0)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 1 (by omega)) (.const 1 1)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 2 (by omega)) (.const 7 0)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 3 (by omega)) (.pick 0 0)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 4 (by omega)) (.pick 1 1)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 5 (by omega)) (.const 2 0)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 6 (by omega))
      (.rmw .swap 6 0 0 0 .afterDevice 0 1 _ rfl)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 7 (by omega)) 
      (.branchTaken 6 (9 + B) (nofun : (2 : Nat) ≠ 0))) (.refl _),
    ?_, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨⟨⟨h0, h1⟩, h2, h3⟩, rfl, hB, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  iterate 8 refine emitted_step rfl ?_
  rfl

/-- **The timer reads the clock.** -/
theorem timer_reads {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (blind : Bool) (lvl rev : Nat → Nat)
    {u : CSys} (A : Taken u) :
    ∃ es v, ReachesBy (CStep code decl (goodHw h blind lvl rev)) u es v ∧ Read v ∧
      v.ref.events = u.ref.events ∧ v.ctl 0 = u.ctl 0 ∧ v.ref.dom = u.ref.dom ∧
      ∃ n, emitted CEv.emit es = clockRun n := by
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, hd, hp, ⟨hr1, hr6, hr7⟩, hk⟩ := A
  obtain ⟨s, ctl, ua, tl⟩ := u
  have runs : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal decl u :=
    fun h1 h2 hf => Bool.false_ne_true (h2.symm.trans (hf 0 h1 D.program.1))
  have hs : s = { s with dom := upd s.dom 1 1 } := by rw [upd_at_same hd]
  obtain ⟨l, hl⟩ : ∃ l, ctl 1 = l := ⟨_, rfl⟩
  have hc : ctl = upd ctl 1 { l with
      pc := 2 ^ 40 + 9, reg := upd (upd (upd l.reg 1 1) 6 2) 7 0, cap := upd l.cap 1 linePage } := by
    subst hl
    refine (upd_at_same ?_).symm
    show ctl 1 = _
    have hp' : (ctl 1).pc = 2 ^ 40 + 9 := hp
    rw [upd_at_same (f := (ctl 1).reg) hr1, upd_at_same (f := (ctl 1).reg) hr6, upd_at_same (f := (ctl 1).reg) hr7,
      upd_at_same (f := (ctl 1).cap) hk, ← hp']
  rw [hs, hc]
  clear hd hp hr1 hr6 hr7 hk hs hc hl
  refine ⟨_, _,
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (D.timer 9 (by omega)) (.arith .sub 2 6 1)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (D.timer 10 (by omega)) 
      (.branchTaken 2 (12 + 2 ^ 40) ?pos)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (D.timer 12 (by omega)) (.clock 3 _ rfl)) (.refl _),
    ⟨⟨⟨h0, h1⟩, h2, h3⟩, rfl, rfl, ⟨rfl, ?deadline, rfl⟩, rfl, clock_pos rfl rfl rfl⟩, rfl, rfl, rfl, ?steps⟩
  case deadline => exact deadline_one rfl rfl
  case pos => exact deadline_pos rfl rfl
  case steps => exact ⟨_, emitted_step rfl <| emitted_step rfl <| emitted_step rfl <| rfl⟩

/-- **The timer sees its deadline passed.** -/
theorem timer_looks {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (blind : Bool) (lvl rev : Nat → Nat)
    {u : CSys} (A : Read u) :
    ∃ es v, ReachesBy (CStep code decl (goodHw h blind lvl rev)) u es v ∧ emitted CEv.emit es = lookRun ∧ Due v ∧
      v.ref.events = u.ref.events ∧ v.ctl 0 = u.ctl 0 ∧ v.ref.dom = u.ref.dom := by
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, hd, hp, ⟨hr1, hr2, hr7⟩, hk, hck⟩ := A
  obtain ⟨s, ctl, ua, tl⟩ := u
  have runs : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal decl u :=
    fun h1 h2 hf => Bool.false_ne_true (h2.symm.trans (hf 0 h1 D.program.1))
  have hs : s = { s with dom := upd s.dom 1 1 } := by rw [upd_at_same hd]
  obtain ⟨l, hl⟩ : ∃ l, ctl 1 = l := ⟨_, rfl⟩
  have hc : ctl = upd ctl 1 { l with
      pc := 2 ^ 40 + 13, reg := upd (upd (upd l.reg 1 1) 2 1) 7 0, cap := upd l.cap 1 linePage } := by
    subst hl
    refine (upd_at_same ?_).symm
    show ctl 1 = _
    have hp' : (ctl 1).pc = 2 ^ 40 + 13 := hp
    rw [upd_at_same (f := (ctl 1).reg) hr1, upd_at_same (f := (ctl 1).reg) hr2, upd_at_same (f := (ctl 1).reg) hr7,
      upd_at_same (f := (ctl 1).cap) hk, ← hp']
  have hck' : 1 ≤ l.reg 3 := by
    subst hl
    exact hck
  have timer := D.timer
  obtain ⟨B, hE⟩ : ∃ B, B = (2 : Nat) ^ 40 := ⟨_, rfl⟩
  have hB : B + 13 + 1 + 1 = 2 ^ 40 + 15 := by rw [hE]
  rw [← hE] at timer hc
  clear hE
  rw [hs, hc]
  clear hck hd hp hr1 hr2 hr7 hk hs hc hl
  refine ⟨_, _,
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 13 (by omega)) (.arith .lt 4 3 2)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 14 (by omega)) 
      (.branchNext 4 (6 + B) ?past)) (.refl _),
    ?_, ⟨⟨⟨h0, h1⟩, h2, h3⟩, rfl, hB, ⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  case past => exact deadline_past rfl hck'
  iterate 2 refine emitted_step rfl ?_
  rfl

/-- **The timer raises its line behind all it did before.** -/
theorem timer_raises {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (blind : Bool) (lvl rev : Nat → Nat)
    {u : CSys} (A : Due u) :
    ∃ es v e, ReachesBy (CStep code decl (goodHw h blind lvl rev)) u es v ∧ emitted CEv.emit es = lineRun e ∧
      (e.ctx = 1 ∧ (e.kind = .write ∧ e.exch = none) ∧ e.loc = 512 ∧ e.order = .beforeDevice ∧ e.part = {} ∧
        e.value = 1) ∧
      Runs v ∧ v.ref.word 512 = 1 ∧ v.ref.events = u.ref.events ++ [e] ∧ v.ctl 0 = u.ctl 0 ∧ v.ref.dom = u.ref.dom := by
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, hd, hp, ⟨hr1, hr7⟩, hk⟩ := A
  obtain ⟨s, ctl, ua, tl⟩ := u
  have runs : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal decl u :=
    fun h1 h2 hf => Bool.false_ne_true (h2.symm.trans (hf 0 h1 D.program.1))
  have hs : s = { s with dom := upd s.dom 1 1 } := by rw [upd_at_same hd]
  obtain ⟨l, hl⟩ : ∃ l, ctl 1 = l := ⟨_, rfl⟩
  have hc : ctl = upd ctl 1 { l with
      pc := 2 ^ 40 + 15, reg := upd (upd l.reg 1 1) 7 0, cap := upd l.cap 1 linePage } := by
    subst hl
    refine (upd_at_same ?_).symm
    show ctl 1 = _
    have hp' : (ctl 1).pc = 2 ^ 40 + 15 := hp
    rw [upd_at_same (f := (ctl 1).reg) hr1, upd_at_same (f := (ctl 1).reg) hr7,
      upd_at_same (f := (ctl 1).cap) hk, ← hp']
  have timer := D.timer
  obtain ⟨B, hE⟩ : ∃ B, B = (2 : Nat) ^ 40 := ⟨_, rfl⟩
  rw [← hE] at timer hc
  clear hE
  rw [hs, hc]
  clear hd hp hr1 hr7 hk hs hc hl
  refine ⟨_, _, _,
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 15 (by omega)) (.const 2 0)) <|
    .cons _ (.act (c := 1) (runs h0 h1) D.program.2 h2 h3 (timer 16 (by omega))
      (.store 1 7 1 .beforeDevice 0 1 none)) (.refl _),
    ?_, ⟨rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩, ⟨⟨h0, h1⟩, h2, h3⟩, rfl, rfl, rfl, rfl⟩
  iterate 2 refine emitted_step rfl ?_
  rfl

end Gabbro.Core.Goal
