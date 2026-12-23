module

public import Core.Trusted.Proofs.Asked.Loop

/-
  The text that asks one question again and again (`askLoop`) on B: read along the events of a context, no ask of it
  finds an earlier one open, in any number of rounds and over crashes.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core Gabbro.Core.Ref

variable {x : Execution} {hw : Hw} {c n m i : Nat} {t t' : TCtl} {s s' : ThreadStage} {e : Ev} {evs : List (Nat × Ev)}

/-- Where a context of B stands in the text before event `n`. -/
def StageAt (x : Execution) (c n : Nat) : ThreadStage → Prop
  | .run t => LoopAt t.pc t.reg ((t.msg 0).isSome = true) (¬ x.OpenAsk n c 0)
  | .over .. => False

/-- Nothing but its own code moves context `c`: no fault of its registers, no undeclared write of them and no reset of
    it alone. -/
structure Execution.Unforced (x : Execution) (c : Nat) : Prop where
  reset : ∀ i, x.event i ≠ some (.resetDev c)
  glitch : ∀ i pc r v h, x.event i ≠ some (.glitch c pc r v h)
  glitchPc : ∀ i pc r v h npc, x.event i ≠ some (.glitchPc c pc r v h npc)
  undSet : ∀ i pc r v h npc, x.event i ≠ some (.undSet c pc r v h npc)

theorem StageAt.mono (hs : StageAt x c n s) (h : ¬ x.OpenAsk n c 0 → ¬ x.OpenAsk m c 0) : StageAt x c m s := by
  cases s with
  | run t => exact LoopAt.mono hs h
  | over => exact hs

theorem ThreadRan.loop (h1 : ThreadRan x askLoop hw c m t t') (h : StageAt x c m (.run t)) :
    StageAt x c m (.run t') := by
  have h : LoopAt t.pc t.reg ((t.msg 0).isSome = true) (¬ x.OpenAsk m c 0) := h
  obtain ⟨-, ins, u, dm, hi, hs, -, rfl⟩ := h1
  have h0 := h.number
  rcases askLoop_instr hi with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;>
    rw [hp] at h0 <;> cases hs
  · exact .one (congrArg Nat.succ hp) rfl (h.start (hp ▸ Nat.zero_le _))
  · have h0 := h0 (Nat.le_succ _)
    have h6 : ¬ x.OpenAsk m c (t.reg 0) := by assumption
    rw [h0] at h6
    exact .three (congrArg Nat.succ hp) h0 fun _ => h6
  · refine .three (congrArg Nat.succ hp) (h0 (Nat.le_succ _)) fun hf => ?_
    have hf : false = true := hf
    cases hf
  · exact .four (congrArg Nat.succ hp) (h0 (Nat.le_add_left _ _)) fun hf => h.look hp (flag_present hf)
  · rename_i hr
    exact .one rfl (h0 (Nat.le_add_left _ _)) (h.test hp hr)
  · exact .five (congrArg Nat.succ hp) (h0 (Nat.le_add_left _ _))
  · exact .two rfl (h0 (Nat.le_add_left _ _))

theorem restart_pc (h : RestartTCtlOk askLoop c t) : t.pc = 0 := h.elim (fun h => h.1) fun h => by rw [h]; rfl

theorem ThreadGo.loop (hw' : x.WellFormed) (hu : x.Unforced c) (he : x.event i = some e)
    (hg : ThreadGo x askLoop hw c i s e s') (h : StageAt x c i s) :
    StageAt x c (i + 1) s' ∧ ∀ q, e = .ask c q → ¬ x.OpenAsk i c q := by
  have keep : (∀ q, e ≠ .ask c q) → ¬ x.OpenAsk i c 0 → ¬ x.OpenAsk (i + 1) c 0 := fun ha hc =>
    closed_succ hw' hc fun h' => ha 0 (Option.some.inj (he.symm.trans h'))
  have fresh : x.event i = some .crash ∨ x.event i = some .crashWarm → ¬ x.OpenAsk (i + 1) c 0 := fun hd ho =>
    Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq ho (counts_restart hw' hd).1)
  cases hg with
  | answer _ m => exact ⟨h.mono (keep nofun), nofun⟩
  | crash _ t' h1 => exact ⟨.zero (restart_pc h1.1) (fresh (.inl he)), nofun⟩
  | crashWarm _ t' h1 => exact ⟨.zero (restart_pc h1.1) (fresh (.inr he)), nofun⟩
  | resetDev => exact (hu.reset _ he).elim
  | emit t u ins _ dm h1 hi h2 h3 =>
    have h : LoopAt t.pc t.reg ((t.msg 0).isSome = true) (¬ x.OpenAsk i c 0) := h
    have h0 := h.number
    rcases askLoop_instr hi with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ <;> cases h2
    rw [hp] at h0
    have h0 := h0 (Nat.le_refl _)
    refine ⟨.two (congrArg Nat.succ hp) h0, fun q hq => ?_⟩
    have hq : t.reg 0 = q := by injection hq
    rw [← hq, h0]
    exact h.start (hp ▸ Nat.le_refl _)
  | tick | touch | spec => exact ⟨h.mono (keep nofun), nofun⟩
  | stop _ _ _ h1 =>
    rcases askLoop_instr h1 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | glitch => exact (hu.glitch _ _ _ _ _ he).elim
  | glitchPc => exact (hu.glitchPc _ _ _ _ _ _ he).elim
  | undSet => exact (hu.undSet _ _ _ _ _ _ he).elim
  | overTick | overTouch => exact h.elim

theorem ThreadSteps.loop (h : x.WellFormed) (hu : x.Unforced c) (hs : ThreadSteps x askLoop hw c s evs) :
    ∀ {n}, Left x c n evs → StageAt x c n s → ∀ j q, n ≤ j → x.event j = some (.ask c q) → ¬ x.OpenAsk j c q := by
  have mine : ∀ {q}, Ev.Of c (.ask c q) := .inl ⟨rfl, rfl⟩
  induction hs with
  | done s =>
    intro n hl _ j q hj he
    cases hl.all j _ hj he mine
  | ran t t₁ evs h1 h2 _ ih =>
    intro n hl hst j q hj he
    obtain ⟨h3, h4, h5⟩ := hl.next h
    refine ih h4 (h1.loop (hst.mono fun hc => ?_)) j q (Nat.le_of_not_lt fun h6 => h5 j _ hj h6 he mine) he
    exact closed_upto h h3 (fun k h6 h7 h8 => h5 k _ h6 h7 h8 mine) hc
  | go s s' i e evs h1 _ ih =>
    intro n hl hst j q hj he
    obtain ⟨h2, h3, h4⟩ := hl.drop h (l := [])
    have late : ∀ {k q}, n ≤ k → x.event k = some (.ask c q) → k = i ∨ i + 1 ≤ k := fun h5 h6 => by
      rcases List.mem_cons.mp (hl.all _ _ h5 h6 mine) with h7 | h7
      · exact .inl (congrArg Prod.fst h7)
      · exact .inr (h4.is _ h7).1
    obtain ⟨h5, h6⟩ := h1.loop h hu h3 (hst.mono (closed_upto h h2 fun k h7 h8 h9 =>
      (late h7 h9).elim (Nat.ne_of_lt h8) fun h10 => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h8 (Nat.le_of_succ_le h10))))
    rcases late hj he with rfl | h7
    · exact h6 q (Option.some.inj (h3.symm.trans he))
    · exact ih h4 h5 j q h7 he

/-- In every execution of B a context that runs the text asks only when its question is closed. -/
theorem askLoop_askOnce (h : x.WellFormed) (hu : x.Unforced c) (he : x.EventsOf c evs)
    (ht : Thread x askLoop hw c t evs) (h0 : RestartTCtlOk askLoop c t) {j q : Nat}
    (ha : x.event j = some (.ask c q)) : x.askCount j c q ≤ x.recvCount j c q :=
  Nat.le_of_not_lt (ht.steps.loop h hu (he.left h) (.zero (restart_pc h0) (Nat.not_lt_zero _)) j q (Nat.zero_le _) ha)

end Gabbro.Core.Axiomatic
