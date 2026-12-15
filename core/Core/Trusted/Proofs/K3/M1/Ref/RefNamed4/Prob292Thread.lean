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
  refine Thread.tick rfl rfl huarch ?_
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
  refine Thread.touch rfl rfl ?_
  exact hcont _ rfl rfl

theorem suffixPairs_succ_succ (b n : Nat) :
    suffixPairs b (2 * (n + 1)) =
      (b, loopEv b) :: (b + 1, loopEv (b + 1)) :: suffixPairs (b + 2) (2 * n) := by
  have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
  show (List.range' b (2 * (n + 1))).map (fun i => (i, loopEv i)) = _
  rw [h1]
  rfl

theorem suffixPairs_one (b : Nat) :
    suffixPairs b 1 = (b, loopEv b) :: [] := rfl

/-- The loop thread over an even number of events from an even index. -/
theorem threadLoopEven {code : Code} {h : Hw}
    (hconst : code.instr 1 = some (.const 0 7)) (hjump : code.instr 2 = some (.jump 1))
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) :
    ∀ (n b : Nat) (t : TCtl), b % 2 = 0 → t.owed = none → t.pc = 1 →
      Thread (prefixExec (b + 2 * n)) code h 0 t (suffixPairs b (2 * n)) := by
  intro n
  induction n with
  | zero =>
    intro b t _ _ _
    exact Thread.done t
  | succ n ih =>
    intro b t hb htowed htpc
    have hlen : b + 2 * (n + 1) = (b + 2) + 2 * n := by omega
    rw [hlen, suffixPairs_succ_succ, loopEv_even hb,
      loopEv_odd (show ¬ (b + 1) % 2 = 0 by omega)]
    have hc : h.timingCell 0 = 0 := by rw [htc]
    have hinstr : code.instr t.pc = some (.const 0 7) := by
      rw [htpc]
      exact hconst
    refine threadInstrPair hdur htouch htc hinstr rfl (Silent.const 0 7)
      (domainAtPrefix _ _) ?_ htowed ?_
    · rw [hc]
      exact prefixExec_uarch0 _ _ (by omega)
    · intro t2 hpc2 htowed2
      have ht2pc : t2.pc = 2 := by
        have hpc : (((t.atJoin code.joinAt).put 0 7 (t.atJoin code.joinAt).ctlLab).next).pc =
            t.pc + 1 := rfl
        rw [hpc2, hpc, htpc]
      have hinstr2 : code.instr t2.pc = some (.jump 1) := by
        rw [ht2pc]
        exact hjump
      refine threadInstrPair hdur htouch htc hinstr2 rfl (Silent.jump 1)
        (domainAtPrefix _ _) ?_ htowed2 ?_
      · rw [hc]
        exact prefixExec_uarch0 _ _ (by omega)
      · intro t3 hpc3 htowed3
        have ht3pc : t3.pc = 1 := by
          rw [hpc3]
          rfl
        exact ih (b + 2) t3 (by omega) htowed3 ht3pc

/-- The loop thread over an odd number of events from an even index: the last
    instruction of the prefix is reached, ticks, and the thread stops there. -/
theorem threadLoopOdd {code : Code} {h : Hw}
    (hconst : code.instr 1 = some (.const 0 7)) (hjump : code.instr 2 = some (.jump 1))
    (hdur : h.dur = fun _ _ _ => 1) (htouch : h.touch = fun _ _ _ => 0)
    (htc : h.timingCell = fun _ => 0) :
    ∀ (n b : Nat) (t : TCtl), b % 2 = 0 → t.owed = none → t.pc = 1 →
      Thread (prefixExec (b + (2 * n + 1))) code h 0 t (suffixPairs b (2 * n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro b t hb htowed htpc
    have hc : h.timingCell 0 = 0 := by rw [htc]
    have hinstr : code.instr t.pc = some (.const 0 7) := by
      rw [htpc]
      exact hconst
    have h1 : (2 * 0 + 1) = 1 := rfl
    rw [h1, suffixPairs_one, loopEv_even hb]
    refine threadInstrTick hdur hinstr rfl (Silent.const 0 7)
      (domainAtPrefix _ _) ?_ htowed (Thread.done _)
    rw [hc]
    exact prefixExec_uarch0 _ _ (by omega)
  | succ n ih =>
    intro b t hb htowed htpc
    have hlen : b + (2 * (n + 1) + 1) = (b + 2) + (2 * n + 1) := by omega
    have htail : suffixPairs b (2 * (n + 1) + 1) =
        (b, loopEv b) :: (b + 1, loopEv (b + 1)) :: suffixPairs (b + 2) (2 * n + 1) := by
      have h1 : 2 * (n + 1) + 1 = ((2 * n + 1) + 1) + 1 := by omega
      show (List.range' b (2 * (n + 1) + 1)).map (fun i => (i, loopEv i)) = _
      rw [h1]
      rfl
    rw [hlen, htail, loopEv_even hb, loopEv_odd (show ¬ (b + 1) % 2 = 0 by omega)]
    have hc : h.timingCell 0 = 0 := by rw [htc]
    have hinstr : code.instr t.pc = some (.const 0 7) := by
      rw [htpc]
      exact hconst
    refine threadInstrPair hdur htouch htc hinstr rfl (Silent.const 0 7)
      (domainAtPrefix _ _) ?_ htowed ?_
    · rw [hc]
      exact prefixExec_uarch0 _ _ (by omega)
    · intro t2 hpc2 htowed2
      have ht2pc : t2.pc = 2 := by
        have hpc : (((t.atJoin code.joinAt).put 0 7 (t.atJoin code.joinAt).ctlLab).next).pc =
            t.pc + 1 := rfl
        rw [hpc2, hpc, htpc]
      have hinstr2 : code.instr t2.pc = some (.jump 1) := by
        rw [ht2pc]
        exact hjump
      refine threadInstrPair hdur htouch htc hinstr2 rfl (Silent.jump 1)
        (domainAtPrefix _ _) ?_ htowed2 ?_
      · rw [hc]
        exact prefixExec_uarch0 _ _ (by omega)
      · intro t3 hpc3 htowed3
        have ht3pc : t3.pc = 1 := by
          rw [hpc3]
          rfl
        exact ih (b + 2) t3 (by omega) htowed3 ht3pc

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
    exact threadLoopEven hconst hjump hdur htouch htc n 0 (TCtl.init code 0) rfl rfl hentry
  · obtain ⟨n, hn⟩ := hL
    subst hn
    exact threadLoopOdd hconst hjump hdur htouch htc n 0 (TCtl.init code 0) rfl rfl hentry

/-- The index of a loop event lies below the length. -/
theorem prefixExec_event_lt {n i : Nat} {e : Ev} (hi : (prefixExec n).event i = some e) :
    i < n := by
  have h : i < (loopEvs n).length := (List.getElem_of_getElem? hi).1
  simpa only [loopEvs, List.length_map, List.length_range] using h

/-- A prefix execution is well formed. -/
theorem prefixExec_wellFormed (n : Nat) : (prefixExec n).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < n
    · simp only [prefixExec_event hi, Option.isSome_some, hi, prefixExec_size]
    · have hnone : (prefixExec n).event i = none := by
        have hle : (loopEvs n).length ≤ i := by
          simp only [loopEvs, List.length_map, List.length_range]
          exact Nat.le_of_not_lt hi
        exact List.getElem?_eq_none_iff.mpr hle
      simp only [hnone, Option.isSome_none, Bool.false_eq_true, hi, prefixExec_size,
        false_iff]
  · intro i j e1 e2 hpo he1 he2
    obtain ⟨-, a, b, ha, hb, hctx, -, -⟩ := hpo
    have h1 : e1 = a := Option.some_inj.mp (he1.symm.trans ha)
    have h2 : e2 = b := Option.some_inj.mp (he2.symm.trans hb)
    subst h1
    subst h2
    exact hctx
  · intro i hi
    exact Nat.lt_irrefl i hi.1
  · intro i j k hij hjk
    obtain ⟨h1, a, b, ha, hb, hab, haf, hbf⟩ := hij
    obtain ⟨h2, b', c, hb', hc, hbc, -, hcf⟩ := hjk
    have hbb : b = b' := Option.some_inj.mp (hb.symm.trans hb')
    subst hbb
    exact ⟨h1.trans h2, a, c, ha, hc, hab.trans hbc, haf, hcf⟩
  · intro i j e1 e2 hne he1 he2 hctx _ _
    have hin : i < n := prefixExec_event_lt he1
    have hjn : j < n := prefixExec_event_lt he2
    rw [prefixExec_event hin] at he1
    rw [prefixExec_event hjn] at he2
    have h1 : e1 = loopEv i := Option.some_inj.mp he1.symm
    have h2 : e2 = loopEv j := Option.some_inj.mp he2.symm
    subst h1
    subst h2
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact Or.inl ⟨h, loopEv i, loopEv j, by
        rw [prefixExec_event hin], by rw [prefixExec_event hjn], hctx,
        loopEv_ofHw i, loopEv_ofHw j⟩
    · exact absurd h hne
    · exact Or.inr ⟨h, loopEv j, loopEv i, by
        rw [prefixExec_event hjn], by rw [prefixExec_event hin], hctx.symm,
        loopEv_ofHw j, loopEv_ofHw i⟩
  · intro i j e1 e2 hpo he1 he2
    obtain ⟨-, a, b, ha, hb, -, haf, hbf⟩ := hpo
    have h1 : e1 = a := Option.some_inj.mp (he1.symm.trans ha)
    have h2 : e2 = b := Option.some_inj.mp (he2.symm.trans hb)
    subst h1
    subst h2
    exact ⟨haf, hbf⟩
  · intro i j hho
    obtain ⟨-, hdisj⟩ := hho
    rcases hdisj with h | h | h | h | h | h | h | h | h
    · obtain ⟨c, c', l, rank, hi, hj, -⟩ := h
      exact Or.inl ⟨c, c', l, rank, hi, hj⟩
    · obtain ⟨c, c', p, hi, hj⟩ := h
      exact Or.inr (Or.inl ⟨c, c', p, hi, hj⟩)
    · obtain ⟨c, d, hh, a, e, hi, hj, hctx⟩ := h
      exact Or.inr (Or.inr (Or.inl ⟨c, d, hh, a, e, hi, hj, hctx⟩))
    · obtain ⟨e, hi, hj⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, hi⟩, hj⟩)))
    · obtain ⟨c, d, hh, e, hi, hj, hctx⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, d, hh, e, hi, hj, hctx⟩))))
    · obtain ⟨c, hh, d, sz, a, c2, b, s, g, o, l, k, p, du, ly, hfree, -, -,
        halloc, -, -⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨⟨c, hh, d, hfree⟩, ⟨c2, b, s, g, o, l, k, p, du, ly, halloc⟩⟩)))))
    · obtain ⟨c, q, m, hi, hj, hqid⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨c, q, m, hi, hj, hqid⟩))))))
    · obtain ⟨hi, e, hj⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hi, ⟨e, hj⟩⟩)))))))
    · obtain ⟨c, c', l, hi, hj⟩ := h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨c, c', l, hi, hj⟩)))))))
  · intro k i hk
    exact (noLoop_crash hk).elim
  · intro k j hk
    exact (noLoop_crash hk).elim
  · intro i j h
    induction h with
    | po hpo => exact hpo.1
    | sw hsw =>
      rcases hsw with h | h | h | h | h
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlt⟩ := h
        exact hlt
      · exact h.1
      · obtain ⟨_, _, _, _, hlt, -, -, -, -⟩ := h
        exact hlt
      · obtain ⟨_, _, _, _, hlt⟩ := h
        exact hlt
      · obtain ⟨hlt, -⟩ := h
        exact hlt
    | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Gabbro.Core.Goal.M1.RefNamed
