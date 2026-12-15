module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed4.Prob292Prefix

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The loop thread over B for NV:292: the event pairs of `loopPairs` are exactly the
  tick and touch of the silent constant and jump instructions at addresses `1` and
  `2`, under hardware with constant duration `1`, constant touch `0` and timing
  cell `0`. A prefix execution is therefore well formed.
-/

theorem loopEv_even {b : Nat} (hb : b % 2 = 0) : loopEv b = .tick 0 1 false := by
  unfold loopEv
  rw [if_pos hb]

theorem loopEv_odd {b : Nat} (hb : ¬ b % 2 = 0) : loopEv b = .touch 0 0 0 := by
  unfold loopEv
  rw [if_neg hb]

theorem mod2_succ {b : Nat} (hb : b % 2 = 0) : ¬ (b + 1) % 2 = 0 := by
  have h1 : (b + 1) % 2 = 1 := by
    rw [Nat.add_mod, hb]
  rw [h1]
  exact Nat.one_ne_zero

theorem mod2_add_two {b : Nat} (hb : b % 2 = 0) : (b + 2) % 2 = 0 := by
  rw [Nat.add_mod, hb]

theorem mod4_two_of_zero {b : Nat} (hb : b % 4 = 0) : (b + 2) % 4 = 2 := by
  rw [Nat.add_mod, hb]

theorem mod4_zero_of_two {b : Nat} (hb : b % 4 = 2) : (b + 2) % 4 = 0 := by
  rw [Nat.add_mod, hb]

theorem loopEv_ctx (i : Nat) : (loopEv i).ctx = 0 := by
  unfold loopEv
  split <;> rfl

theorem loopEv_ofHw (i : Nat) : (loopEv i).ofHw = false := by
  unfold loopEv
  split <;> rfl

theorem prefixExec_size (n : Nat) : (prefixExec n).size = n := by
  simp only [prefixExec, Execution.ofList, loopEvs, List.length_map, List.length_range]

/-- One silent instruction, its tick, and then the continuation after the tick. -/
theorem threadInstrTick {x : Execution} {code : Code} {h : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat} {evs : List (Nat × Ev)}
    (hdur : h.dur = fun _ _ _ => 1)
    (hinstr : code.instr t.pc = some ins) (hreads : ins.readsArrival = false)
    (hsil : Silent x h.hash 0 b (t.atJoin code.joinAt) ins t')
    (hdom : x.DomainAt 0 b 0) (huarch : x.uarchAt b (h.timingCell 0) = 0)
    (htowed : t.owed = none)
    (hcont : Thread x code h 0
      { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, 0, true⟩ } evs) :
    Thread x code h 0 t ((b, .tick 0 1 false) :: evs) := by
  have hteq : Ev.tick 0 (h.dur ins 0 (t.view ins)) ins.readsArrival = .tick 0 1 false := by
    rw [hdur, hreads]
  refine Thread.silent 0 0 htowed hinstr hsil hdom ?_
  rw [← hteq]
  refine @Thread.tick x code h 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, 0, false⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, 0, false⟩ b evs rfl rfl huarch ?_
  exact hcont

/-- One silent instruction with its tick and touch, then a continuation whose
    control stands where the instruction left it, owing nothing. -/
theorem threadInstrPair {x : Execution} {code : Code} {h : Hw} {t t' : TCtl}
    {ins : Instr} {b : Nat} {evs : List (Nat × Ev)}
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0)
    (hinstr : code.instr t.pc = some ins) (hreads : ins.readsArrival = false)
    (hsil : Silent x h.hash 0 b (t.atJoin code.joinAt) ins t')
    (hdom : x.DomainAt 0 b 0) (huarch : x.uarchAt b (h.timingCell 0) = 0)
    (htowed : t.owed = none)
    (hcont : ∀ t2 : TCtl, t2.pc = t'.pc → t2.owed = none →
      Thread x code h 0 t2 evs) :
    Thread x code h 0 t ((b, .tick 0 1 false) :: (b + 1, .touch 0 0 0) :: evs) := by
  have hcell : h.timingCell 0 = 0 := by rw [htc]
  have hteq2 : Ev.touch 0 (h.timingCell 0)
      (h.touch (x.uarchAt (b + 1) (h.timingCell 0)) ins (t.touchOf t' ins)) =
      .touch 0 0 0 := by
    rw [htouch, hcell]
  refine threadInstrTick hdur hinstr hreads hsil hdom huarch htowed ?_
  rw [← hteq2]
  refine @Thread.touch x code h 0
    { t' with owed := some ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, 0, true⟩ }
    ⟨ins, t.view ins, t.touchOf t' ins, h.timingCell 0, 0, true⟩ (b + 1) evs rfl rfl ?_
  exact hcont _ rfl rfl

theorem suffixPairs_succ_succ (b n : Nat) :
    suffixPairs b (2 * (n + 1)) =
      (b, loopEv b) :: (b + 1, loopEv (b + 1)) :: suffixPairs (b + 2) (2 * n) := by
  have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := rfl
  show (List.range' b (2 * (n + 1))).map (fun i => (i, loopEv i)) = _
  rw [h1]
  rfl

theorem suffixPairs_one (b : Nat) :
    suffixPairs b 1 = (b, loopEv b) :: [] := rfl

/-- The loop thread over an even number of events from an even index. The
    control stands at the constant (indices `0` modulo `4`) or at the jump
    (indices `2` modulo `4`). -/
theorem threadLoopEven {code : Code} {h : Hw}
    (hconst : code.instr 1 = some (.const 0 7)) (hjump : code.instr 2 = some (.jump 1))
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) :
    ∀ (n b : Nat) (t : TCtl), b % 2 = 0 → t.owed = none →
      ((b % 4 = 0 ∧ t.pc = 1) ∨ (b % 4 = 2 ∧ t.pc = 2)) →
      Thread (prefixExec (b + 2 * n)) code h 0 t (suffixPairs b (2 * n)) := by
  intro n
  induction n with
  | zero =>
    intro b t _ _ _
    exact Thread.done t
  | succ n ih =>
    intro b t hb htowed hcond
    have hlen : b + 2 * (n + 1) = (b + 2) + 2 * n := by
      rw [show 2 * (n + 1) = 2 * n + 2 from rfl, ← Nat.add_assoc, Nat.add_right_comm]
    rw [hlen, suffixPairs_succ_succ, loopEv_even hb, loopEv_odd (mod2_succ hb)]
    have hc : h.timingCell 0 = 0 := by rw [htc]
    rcases hcond with ⟨hb4, htpc⟩ | ⟨hb4, htpc⟩
    · have hinstr : code.instr t.pc = some (.const 0 7) := by
        rw [htpc]
        exact hconst
      refine threadInstrPair hdur htouch htc hinstr rfl (Silent.const 0 7)
        (domainAtPrefix _ _) ?_ htowed ?_
      · rw [hc]
        exact prefixExec_uarch0 _ _ (Nat.le.intro ⟨2 + 2 * n, Nat.add_assoc b 2 (2 * n)⟩)
      · intro t2 hpc2 htowed2
        have hpc : (((t.atJoin code.joinAt).put 0 7 (t.atJoin code.joinAt).ctlLab).next).pc =
            t.pc + 1 := rfl
        have ht2pc : t2.pc = 2 := by
          rw [hpc2, hpc, htpc]
        exact ih (b + 2) t2 (mod2_add_two hb) htowed2 (Or.inr ⟨mod4_two_of_zero hb4, ht2pc⟩)
    · have hinstr : code.instr t.pc = some (.jump 1) := by
        rw [htpc]
        exact hjump
      refine threadInstrPair hdur htouch htc hinstr rfl (Silent.jump 1)
        (domainAtPrefix _ _) ?_ htowed ?_
      · rw [hc]
        exact prefixExec_uarch0 _ _ (Nat.le_trans
          (Nat.succ_le_succ (Nat.le_add_right b 1)) (Nat.le_add_right (b + 2) (2 * n)))
      · intro t2 hpc2 htowed2
        have ht2pc : t2.pc = 1 := by
          rw [hpc2]
        exact ih (b + 2) t2 (mod2_add_two hb) htowed2 (Or.inl ⟨mod4_zero_of_two hb4, ht2pc⟩)

/-- The loop thread over an odd number of events from an even index: the last
    instruction of the prefix is reached, ticks, and the thread stops there. -/
theorem threadLoopOdd {code : Code} {h : Hw}
    (hconst : code.instr 1 = some (.const 0 7)) (hjump : code.instr 2 = some (.jump 1))
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) :
    ∀ (n b : Nat) (t : TCtl), b % 2 = 0 → t.owed = none →
      ((b % 4 = 0 ∧ t.pc = 1) ∨ (b % 4 = 2 ∧ t.pc = 2)) →
      Thread (prefixExec (b + (2 * n + 1))) code h 0 t (suffixPairs b (2 * n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro b t hb htowed hcond
    have hc : h.timingCell 0 = 0 := by rw [htc]
    have h1 : (2 * 0 + 1) = 1 := rfl
    rw [h1, suffixPairs_one, loopEv_even hb]
    rcases hcond with ⟨hb4, htpc⟩ | ⟨hb4, htpc⟩
    · have hinstr : code.instr t.pc = some (.const 0 7) := by
        rw [htpc]
        exact hconst
      refine threadInstrTick hdur hinstr rfl (Silent.const 0 7)
        (domainAtPrefix _ _) ?_ htowed (Thread.done _)
      rw [hc]
      exact prefixExec_uarch0 _ _ (Nat.le_add_right b 1)
    · have hinstr : code.instr t.pc = some (.jump 1) := by
        rw [htpc]
        exact hjump
      refine threadInstrTick hdur hinstr rfl (Silent.jump 1)
        (domainAtPrefix _ _) ?_ htowed (Thread.done _)
      rw [hc]
      exact prefixExec_uarch0 _ _ (Nat.le_add_right b 1)
  | succ n ih =>
    intro b t hb htowed hcond
    have hlen : b + (2 * (n + 1) + 1) = (b + 2) + (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 from rfl, ← Nat.add_assoc,
        Nat.add_right_comm]
    have htail : suffixPairs b (2 * (n + 1) + 1) =
        (b, loopEv b) :: (b + 1, loopEv (b + 1)) :: suffixPairs (b + 2) (2 * n + 1) := by
      have h1 : 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 := rfl
      show (List.range' b (2 * (n + 1) + 1)).map (fun i => (i, loopEv i)) = _
      rw [h1]
      rfl
    rw [hlen, htail, loopEv_even hb, loopEv_odd (mod2_succ hb)]
    have hc : h.timingCell 0 = 0 := by rw [htc]
    rcases hcond with ⟨hb4, htpc⟩ | ⟨hb4, htpc⟩
    · have hinstr : code.instr t.pc = some (.const 0 7) := by
        rw [htpc]
        exact hconst
      refine threadInstrPair hdur htouch htc hinstr rfl (Silent.const 0 7)
        (domainAtPrefix _ _) ?_ htowed ?_
      · rw [hc]
        exact prefixExec_uarch0 _ _
          (Nat.le.intro ⟨2 + (2 * n + 1), Nat.add_assoc b 2 (2 * n + 1)⟩)
      · intro t2 hpc2 htowed2
        have hpc : (((t.atJoin code.joinAt).put 0 7 (t.atJoin code.joinAt).ctlLab).next).pc =
            t.pc + 1 := rfl
        have ht2pc : t2.pc = 2 := by
          rw [hpc2, hpc, htpc]
        exact ih (b + 2) t2 (mod2_add_two hb) htowed2 (Or.inr ⟨mod4_two_of_zero hb4, ht2pc⟩)
    · have hinstr : code.instr t.pc = some (.jump 1) := by
        rw [htpc]
        exact hjump
      refine threadInstrPair hdur htouch htc hinstr rfl (Silent.jump 1)
        (domainAtPrefix _ _) ?_ htowed ?_
      · rw [hc]
        exact prefixExec_uarch0 _ _ (Nat.le_trans
          (Nat.succ_le_succ (Nat.le_add_right b 1))
          (Nat.le_add_right (b + 2) (2 * n + 1)))
      · intro t2 hpc2 htowed2
        have ht2pc : t2.pc = 1 := by
          rw [hpc2]
        exact ih (b + 2) t2 (mod2_add_two hb) htowed2 (Or.inl ⟨mod4_zero_of_two hb4, ht2pc⟩)

/-- The loop thread of a whole prefix execution, of even or odd length. -/
theorem threadLoop {code : Code} {h : Hw}
    (hconst : code.instr 1 = some (.const 0 7)) (hjump : code.instr 2 = some (.jump 1))
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) (hentry : code.entry 0 = 1) (L : Nat) :
    Thread (prefixExec L) code h 0 (TCtl.init code 0) (loopPairs L) := by
  rcases Nat.even_or_odd L with hL | hL
  · obtain ⟨n, hn⟩ := hL
    have h2 : L = 2 * n := by
      rw [hn]
      exact (two_mul n).symm
    subst h2
    simpa only [Nat.zero_add, loopPairs] using
      threadLoopEven hconst hjump hdur htouch htc n 0 (TCtl.init code 0) rfl rfl
        (Or.inl ⟨rfl, hentry⟩)
  · obtain ⟨n, hn⟩ := hL
    subst hn
    simpa only [Nat.zero_add, loopPairs] using
      threadLoopOdd hconst hjump hdur htouch htc n 0 (TCtl.init code 0) rfl rfl
        (Or.inl ⟨rfl, hentry⟩)

/-- The index of a loop event lies below the length. -/
theorem prefixExec_event_lt {n i : Nat} {e : Ev} (hi : (prefixExec n).event i = some e) :
    i < n := by
  have h : i < (loopEvs n).length := (List.getElem_of_getElem? hi).1
  simpa only [loopEvs, List.length_map, List.length_range] using h

end Gabbro.Core.Goal.M1.RefNamed
