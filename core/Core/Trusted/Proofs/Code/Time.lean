module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Proofs.Code.Faithful
public import Core.Trusted.Goal.Legs2
import Mathlib.Tactic.IntervalCases

/-
  Time isolation of the code machine, for every program. The duration of an instruction depends only on the
  state of its domain's timing cell, and only the instructions of that domain change that state; the elapsed
  time of a domain grows only by the ticks of its own instructions; and the clock of a time-partitioned domain
  shows exactly its elapsed time. So for a domain whose timing cell no other domain shares, nothing another
  domain or the outside does changes what the domain can observe of time. Where the hardware row shares a
  timing cell between domains, the other domain's instructions change the shared state and with it the
  durations: that is a timing channel the model shows, and the guarantee is not claimed.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Charging another domain leaves the elapsed time of `d` unchanged. -/
theorem charge_other (s : State) (c : Ctx) (dur d : Nat) (h : s.dom c ≠ d) :
    (s.charge c dur).elapsed d = s.elapsed d := by
  simp only [State.charge, upd]
  rw [if_neg (fun e => h e.symm)]

/-- Charging nothing leaves every elapsed time unchanged. -/
theorem charge_zero (s : State) (c : Ctx) (d : Nat) : (s.charge c 0).elapsed d = s.elapsed d := by
  simp only [State.charge, upd]
  split
  · rename_i hd
    rw [hd]
    rfl
  · rfl

/-- Every step an instruction of context `c` performs is a step of `c` and no crash. -/
theorem exec_ctx {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : r.ctx = c ∧ r ≠ .crash := by
  cases h <;> exact ⟨rfl, fun e => by cases e⟩

/-- No instruction step is a restore (row 27): the step a host restore takes is no step any
    instruction of the code performs. -/
theorem exec_ne_restore {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : ∀ snap : Snap, r ≠ .restore snap := by
  cases h <;> exact fun _ e => by cases e

/-- A step of a context of another domain leaves the elapsed time of `d` unchanged, unless it is
    a restore (row 27), which rewinds the clock with the rest of the state. -/
theorem apply_elapsed_other (s : State) (r : Step) (d : Nat) (hc : r ≠ .crash)
    (hr : ∀ snap : Snap, r ≠ .restore snap) (h : s.dom r.ctx ≠ d) :
    (r.apply s).elapsed d = s.elapsed d := by
  cases r with
  | tick c dur => exact charge_other _ c dur d h
  | spec c _ _ _ _ _ durSum => exact charge_other _ c durSum d h
  | crash => exact absurd rfl hc
  | restore snap => exact absurd rfl (hr snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [Step.apply, hf]
  | _ => rfl

/-- The clock of a time-partitioned domain shows its elapsed time. -/
theorem clock_isolated {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {r : Reg} {v : Nat} {l' : Ctl}
    (h : Exec hw s c l d tl (.clock r) (some (.clockRead c v)) l') (hiso : hw.isolated (s.dom c) = true) :
    v = s.elapsed (s.dom c) := by
  cases h with
  | clock _ _ hv => exact hv.1 hiso

/-- Time isolation: when the timing cell of domain `d` belongs to `d` alone and the outside does not share it,
    a step of a context of another domain that stays outside `d` (a context that switches into `d` charges
    the switch to `d`), a transient execution of such a context and every step of the
    outside leave both the elapsed time of `d` and the state of its timing cell unchanged. -/
theorem cstep_time_isolated {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv} {d : Nat}
    (h : CStep code decl hw u e t) (hpart : ∀ d', hw.timingCell d' = hw.timingCell d → d' = d)
    (hother : ∀ c r v dur cell w rd, e = some (.act c r v dur cell w rd) → u.ref.dom c ≠ d ∧ t.ref.dom c ≠ d)
    (hspec : ∀ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) → u.ref.dom c ≠ d)
    (hout : hw.outsideTouches (hw.timingCell d) = false) (hmem : hw.memPartitioned d = true)
    (hstable : hw.stableHw = true) (hres : hw.noRestore = true) :
    t.ref.elapsed d = u.ref.elapsed d ∧ t.uarch (hw.timingCell d) = u.uarch (hw.timingCell d) := by
  cases h with
  | @act c i r l _ _ _ _ _ hx =>
    obtain ⟨hd, hd'⟩ := hother c r _ _ _ _ _ rfl
    refine ⟨?_, ?_⟩
    · show ((applyOpt u.ref r).charge c _).elapsed d = _
      rw [charge_other (applyOpt u.ref r) c _ d hd']
      cases r with
      | none => rfl
      | some r' =>
        obtain ⟨hctx, hcr⟩ := exec_ctx hx
        exact apply_elapsed_other _ r' d hcr (exec_ne_restore hx) (by rw [hctx]; exact hd)
    · have hne : hw.timingCell d ≠ hw.timingCell (u.ref.dom c) := fun e => hd (hpart _ e.symm)
      simp only [upd]
      rw [if_neg hne]
  | @spec c _ _ _ ds _ _ _ _ _ _ =>
    have hd := hspec c _ _ _ _ _ _ rfl
    refine ⟨charge_other _ c ds d hd, ?_⟩
    have hne : hw.timingCell d ≠ hw.timingCell (u.ref.dom c) := fun e => hd (hpart _ e.symm)
    simp only [upd]
    rw [if_neg hne]
  | @noise cell w hn =>
    refine ⟨rfl, ?_⟩
    have hne : hw.timingCell d ≠ cell := fun e => by
      rcases hn with h1 | ⟨d', hd', hmem'⟩ | h2
      · rw [← e] at h1; rw [h1] at hout; cases hout
      · have : d' = d := hpart d' (hd'.trans e.symm)
        rw [this] at hmem'; rw [hmem] at hmem'; cases hmem'
      · rw [hstable] at h2; cases h2
    simp only [upd]
    rw [if_neg hne]
  | @env r _ ho _ =>
    refine ⟨?_, rfl⟩
    cases r with
    | drainDev l =>
      cases hf : u.ref.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [Step.apply, hf]
    | restore snap => exact ho.elim
    | _ => first | rfl | exact ho.elim
  | glitch _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | glitchPc _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | clockJump _ => exact ⟨rfl, rfl⟩
  | undSet _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | undRegRead => exact ⟨rfl, rfl⟩
  | physObsCF => exact ⟨rfl, rfl⟩
  | restore hno => rw [hres] at hno; cases hno

/-- One step's elapsed effect is its duration sum: only ticks and transient runs charge, by exactly their
    `Step.dur`, and a restore (excluded here) is the only step that could rewind. -/
theorem apply_elapsed_sum (s : State) (r' : Step) (d : Nat) (hc : r' ≠ .crash)
    (hr : ∀ snap : Snap, r' ≠ .restore snap) :
    (r'.apply s).elapsed d = s.elapsed d + (durOf d s [r']).sum := by
  cases r' with
  | tick c dur rd =>
    by_cases hd : s.dom c = d
    · simp only [Step.apply, State.charge, upd]
      rw [if_pos hd.symm]
      simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    · simp only [Step.apply, State.charge, upd]
      rw [if_neg (fun e => hd e.symm)]
      simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  | spec c _ _ _ _ _ ds =>
    by_cases hd : s.dom c = d
    · simp only [Step.apply, State.charge, upd]
      rw [if_pos hd.symm]
      simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    · simp only [Step.apply, State.charge, upd]
      rw [if_neg (fun e => hd e.symm)]
      simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  | crash => exact absurd rfl hc
  | restore snap => exact absurd rfl (hr snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) <;>
      simp only [Step.apply, hf, durOf, Step.dur, Step.ofHw, Step.ctx, reduceCtorEq, false_and, if_false,
        List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    all_goals try rw [if_neg (fun h => h)]
    all_goals simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
  | _ =>
    simp only [Step.apply, durOf, Step.dur, Step.ofHw, Step.ctx, reduceCtorEq, false_and, List.append_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    try split <;> simp only [Step.apply, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- Durations over an appended run split at the append point. -/
theorem durOf_append (d : Domain) (s : State) (l₁ l₂ : Run) :
    durOf d s (l₁ ++ l₂) = durOf d s l₁ ++ durOf d (s.after l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp only [State.after, List.foldl_nil, List.nil_append, durOf, List.append_nil]
  | cons a l₁ ih =>
    simp only [List.cons_append, durOf, State.after, List.foldl_cons]
    rw [ih, List.append_assoc]
    rfl

/-- The A clock prefix leg: every clock reading of a context of a declared-isolated domain equals the
    start's elapsed time of that domain plus the domain's own step durations strictly before the read.
    Only ticks and transient runs charge elapsed time (by exactly their `Step.dur`), a restore is the
    only step that could rewind it and is excluded by row 27, and a partitioned domain's clock shows
    its elapsed time (`clock_isolated`). -/
theorem clockPrefixA {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h)
    (hfaults : h.faults = false) (hcpu : h.cpuFaults = false) (hnoR : h.noRestore = true) :
    Gabbro.Core.Ref.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p)
      (fun sr => ∃ (ctl : Ctx → Ctl) (ua : Nat → Nat) (es : List (Option CEv)) (u : CSys),
        ReachesBy (Gabbro.Core.Goal.CodeModel.step M p h) ⟨sr.1, ctl, ua, []⟩ es u ∧ sr.2 = emitted CEv.emit es) := by
  obtain ⟨hcat0, -, -⟩ := hrows
  have hiso_hw : ∀ d, DeclLine.isolated d ∈ declLines p → h.isolated d = true := by
    intro d hd
    have hmem : 32 * d + 1 ∈ rowsOfText p := by
      have h1 : 32 * d + 1 ∈ (declLines p).flatMap (fun l => match l with
          | .row i => [i] | .constTime n => [32 * n + 6] | .isolated n => [32 * n + 1, 32 * n + 2, 14]
          | _ => []) :=
        List.mem_flatMap.mpr ⟨.isolated d, hd, List.mem_cons_self⟩
      exact List.mem_append_left _ h1
    have hcat := hcat0 _ hmem
    have hmod : (32 * d + 1) % 32 = 1 := by omega
    have hdiv : (32 * d + 1) / 32 = d := by omega
    simp only [catalogue, hmod, hdiv] at hcat
    exact hcat.1
  have hblock : ∀ {u t : CSys} {e : Option CEv}, CStep (M.code p) (M.decl p) h u e t →
      (∀ d, t.ref.elapsed d = u.ref.elapsed d + (durOf d u.ref (CEv.emit e)).sum) ∧
      t.ref = u.ref.after (CEv.emit e) ∧
      (∀ k c v, (CEv.emit e)[k]? = some (.clockRead c v) →
        DeclLine.isolated ((u.ref.after ((CEv.emit e).take k)).dom c) ∈ declLines p →
        v = u.ref.elapsed ((u.ref.after ((CEv.emit e).take k)).dom c) +
          (durOf ((u.ref.after ((CEv.emit e).take k)).dom c) u.ref ((CEv.emit e).take k)).sum) := by
    intro u t e hstep
    cases hstep with
    | @act c i r l _ _ _ _ _ hx =>
      have h1 : ∀ d, ((applyOpt u.ref r).charge c
            (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))).elapsed d =
          u.ref.elapsed d + (durOf d u.ref (CEv.emit (some (.act c r (visibleTo u.ref r)
            (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
            (h.timingCell (u.ref.dom c))
            (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l i))
            i.readsArrival)))).sum := by
        intro d
        cases r with
        | none =>
          simp only [CEv.emit, Option.toList_none, List.nil_append, applyOpt]
          by_cases hd : u.ref.dom c = d
          · simp only [Step.apply, State.charge, upd]
            rw [if_pos hd.symm]
            simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
          · simp only [Step.apply, State.charge, upd]
            rw [if_neg (fun e => hd e.symm)]
            simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        | some r' =>
          obtain ⟨hctx, hcr⟩ := exec_ctx hx
          have hr := exec_ne_restore hx
          have h2 := apply_elapsed_sum u.ref r' d hcr hr
          simp only [CEv.emit, Option.toList_some, applyOpt, List.append_assoc]
          rw [durOf_append]
          simp only [List.sum_append, State.after, List.foldl_cons, List.foldl_nil]
          have hdomtk : ((Step.tick c (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i)) i.readsArrival).apply (r'.apply u.ref)).dom c =
              (r'.apply u.ref).dom c := rfl
          by_cases hd : (r'.apply u.ref).dom c = d
          · have hch : ((r'.apply u.ref).charge c
                (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))).elapsed d =
                (r'.apply u.ref).elapsed d +
                (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i)) := by
              simp only [State.charge, upd]
              rw [if_pos hd.symm, hd]
            have htk : (durOf d (r'.apply u.ref)
                [.tick c (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
                  i.readsArrival, .touch c (h.timingCell (u.ref.dom c))
                  (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i
                    (touchOf (u.ctl c) l i))]).sum =
                (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i)) := by
              simp only [durOf, Step.dur, Step.ofHw, Step.ctx, hdomtk, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
            have hgoal : ((r'.apply u.ref).charge c
                (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))).elapsed d =
                u.ref.elapsed d + ((durOf d u.ref [r']).sum +
                  (durOf d (r'.apply u.ref)
                    [.tick c (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
                      i.readsArrival, .touch c (h.timingCell (u.ref.dom c))
                      (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i
                        (touchOf (u.ctl c) l i))]).sum) := by rw [hch, h2, htk, Nat.add_assoc]
            rw [hgoal, htk]
          · have hch : ((r'.apply u.ref).charge c
                (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))).elapsed d =
                (r'.apply u.ref).elapsed d := by
              simp only [State.charge, upd]
              rw [if_neg (fun e => hd e.symm)]
            have htk : (durOf d (r'.apply u.ref)
                [.tick c (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
                  i.readsArrival, .touch c (h.timingCell (u.ref.dom c))
                  (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i
                    (touchOf (u.ctl c) l i))]).sum = 0 := by
              simp only [durOf, Step.dur, Step.ofHw, Step.ctx, hdomtk, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
            have hgoal : ((r'.apply u.ref).charge c
                (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))).elapsed d =
                u.ref.elapsed d + ((durOf d u.ref [r']).sum +
                  (durOf d (r'.apply u.ref)
                    [.tick c (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
                      i.readsArrival, .touch c (h.timingCell (u.ref.dom c))
                      (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i
                        (touchOf (u.ctl c) l i))]).sum) := by omega
            rw [hgoal, htk]
      refine ⟨fun d => h1 d, ?_, ?_⟩
      · cases r
        · simp only [CEv.emit, Option.toList_none, List.nil_append, State.after,
            List.foldl_cons, List.foldl_nil, applyOpt, Step.apply]
        · simp only [CEv.emit, Option.toList_some, State.after, List.foldl_cons, List.foldl_nil,
            applyOpt]
          rfl
      · intro k c₁ v hread hiso
        have hklen : k < (CEv.emit (some (.act c r (visibleTo u.ref r)
            (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
            (h.timingCell (u.ref.dom c))
            (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l i))
            i.readsArrival))).length :=
          (List.getElem?_eq_some_iff.mp hread).1
        have hlen3 : (CEv.emit (some (.act c r (visibleTo u.ref r)
            (h.dur i (u.uarch (h.timingCell (u.ref.dom c))) (ctlView (u.ctl c) i))
            (h.timingCell (u.ref.dom c))
            (h.touch (u.uarch (h.timingCell (u.ref.dom c))) i (touchOf (u.ctl c) l i))
            i.readsArrival))).length ≤ 3 := by
          cases r <;> simp only [CEv.emit, Option.toList_none, Option.toList_some, List.nil_append,
            List.length_cons, List.length_nil, List.length_append] <;> omega
        have hk3 : k < 3 := lt_of_lt_of_le hklen hlen3
        interval_cases k
        · -- the effect step itself: only the clock instruction's step is a clockRead
          cases r with
          | none =>
            simp only [CEv.emit, Option.toList_none, List.nil_append, List.getElem?_cons_zero] at hread
            cases hread
          | some r' =>
            simp only [CEv.emit, Option.toList_some, List.cons_append, List.getElem?_append_left,
              List.getElem?_cons_zero, Option.some.injEq] at hread
            subst hread
            cases i with
            | clock r0 =>
              cases hx
              case clock r0 v0 hiv =>
                have hdom : h.isolated (u.ref.dom c) = true := hiso_hw _ hiso
                have hv := hiv.1 hdom
                simp only [List.take_zero, State.after, List.foldl_nil, durOf, List.sum_nil, Nat.add_zero]
                omega
            | _ => cases hx
        · cases r with
          | none =>
            simp only [CEv.emit, Option.toList_none, List.nil_append, List.getElem?_cons_succ,
              List.getElem?_cons_zero] at hread
            cases hread
          | some r' =>
            simp only [CEv.emit, Option.toList_some, List.getElem?_append_left,
              List.getElem?_cons_succ, List.getElem?_cons_zero] at hread
            cases hread
        · cases r with
          | none => simp only [CEv.emit, Option.toList_none, List.nil_append, List.length_cons, List.length_nil] at hklen; omega
          | some r' =>
            simp only [CEv.emit, Option.toList_some, List.getElem?_append_left,
              List.getElem?_cons_succ, List.getElem?_cons_zero] at hread
            cases hread
    | @spec c _ _ _ ds _ _ _ _ _ _ =>
      refine ⟨?_, ?_, ?_⟩
      · intro d
        by_cases hd : u.ref.dom c = d
        · simp only [CEv.emit, Step.apply, State.charge, upd]
          rw [if_pos hd.symm]
          simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
        · have hne : u.ref.dom c ≠ d := hd
          simp only [CEv.emit, Step.apply, State.charge, upd]
          rw [if_neg (fun e => hd e.symm)]
          simp only [Step.apply, State.charge, durOf, Step.dur, Step.ofHw, Step.ctx, hd, and_true, if_true, and_false, if_false, List.append_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
      · simp only [CEv.emit, State.after, List.foldl_cons, List.foldl_nil, Step.apply]
      · intro k c₁ v hread _
        have hklen : k < (CEv.emit (some (.spec c _ _ _ _ _ _))).length :=
          (List.getElem?_eq_some_iff.mp hread).1
        simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
        interval_cases k
        simp only [CEv.emit, List.getElem?_cons_zero] at hread
        cases hread
    | @env r _ ho _ =>
      refine ⟨?_, rfl, ?_⟩
      · intro d
        cases r with
        | drainDev l =>
          cases hf : u.ref.devPending.find? (fun p => p.2.2.loc = l) <;>
            simp only [CEv.emit, Step.apply, hf, durOf, Step.dur, Step.ofHw, Step.ctx,
              reduceCtorEq, false_and, if_false, List.append_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero]
        | tick _ _ _ => exact ho.elim
        | spec _ _ _ _ _ _ _ => exact ho.elim
        | restore snap => exact ho.elim
        | _ =>
          simp only [CEv.emit, Step.apply, durOf, Step.dur, Step.ofHw, Step.ctx, reduceCtorEq,
            false_and, List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          try split <;> simp only [Step.apply, List.sum_cons, List.sum_nil, Nat.add_zero]
      · intro k c₁ v hread _
        have hklen : k < (CEv.emit (some (.env r))).length :=
          (List.getElem?_eq_some_iff.mp hread).1
        simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
        have hk1 : k < 1 := by omega
        interval_cases k
        cases r with
        | clockRead _ _ => exact ho.elim
        | _ => simp only [CEv.emit, List.getElem?_cons_zero, Option.some.injEq,
            reduceCtorEq] at hread
    | @noise cell w hn =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.noise cell w) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen : k < (CEv.emit (some (.noise cell w))).length :=
        (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | @glitch c pc r v cap =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.glitch c (u.ctl c).pc pc r v) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen := (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | @glitchPc c pc r v cap npc =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.glitchPc c (u.ctl c).pc pc r v cap) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen := (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | @clockJump c dj =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.clockJump c dj) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen := (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | @undSet c pc r v cap npc =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.undReg c (u.ctl c).pc pc r v cap) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen := (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | @undRegRead c r v =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.undRegRead c r v) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen := (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | @physObsCF c pc nxt =>
      refine ⟨fun d => by simpa only [CEv.emit, Step.apply] using apply_elapsed_sum u.ref (Step.physObsCF c pc nxt) d (fun e => by cases e) (fun _ e => by cases e), rfl, ?_⟩
      intro k c₁ v hread _
      have hklen := (List.getElem?_eq_some_iff.mp hread).1
      simp only [CEv.emit, List.length_cons, List.length_nil] at hklen
      interval_cases k
      simp only [CEv.emit, List.getElem?_cons_zero] at hread
      cases hread
    | restore hno =>
      rw [hnoR] at hno
      cases hno
  intro sr hruns k c v hread hiso
  obtain ⟨s0, run⟩ := sr
  obtain ⟨ctl, ua, es, u, hreach, rfl⟩ := hruns
  have key : ∀ {u0 : CSys} {es : List (Option CEv)} {u : CSys},
      ReachesBy (Gabbro.Core.Goal.CodeModel.step M p h) u0 es u →
      (∀ d, (u0.ref.after (emitted CEv.emit es)).elapsed d =
        u0.ref.elapsed d + (durOf d u0.ref (emitted CEv.emit es)).sum) ∧
      (∀ k c v, (emitted CEv.emit es)[k]? = some (.clockRead c v) →
        DeclLine.isolated ((u0.ref.after ((emitted CEv.emit es).take k)).dom c) ∈ declLines p →
        v = u0.ref.elapsed ((u0.ref.after ((emitted CEv.emit es).take k)).dom c) +
          (durOf ((u0.ref.after ((emitted CEv.emit es).take k)).dom c) u0.ref
            ((emitted CEv.emit es).take k)).sum) := by
    intro u0 es u hreach
    induction hreach with
    | refl =>
      constructor
      · intro d
        simp only [emitted, List.flatMap_nil, State.after, List.foldl_nil, durOf, List.sum_nil,
          Nat.add_zero]
      · intro k c v hread _
        simp only [emitted, List.flatMap_nil, List.getElem?_nil, reduceCtorEq] at hread
    | @cons _ t _ e es hstep _ ih =>
      obtain ⟨ih1, ih2⟩ := ih
      obtain ⟨hblock1, hblock2, hblock3⟩ := hblock hstep
      constructor
      · intro d
        have h1 := hblock1 d
        have h2 := ih1 d
        have happ : u0.ref.after (emitted CEv.emit (e :: es)) =
            t.ref.after (emitted CEv.emit es) := by
          simp only [emitted, List.flatMap_cons, State.after, List.foldl_append]
          rw [hblock2]
        simp only [emitted, List.flatMap_cons] at h2 ⊢
        rw [show u0.ref.after (CEv.emit e ++ emitted CEv.emit _) =
            (u0.ref.after (CEv.emit e)).after (emitted CEv.emit es) from by
          simp only [State.after, List.foldl_append], durOf_append] at *
        simp only [List.sum_append] at *
        omega
      · intro k c₁ v hread hiso
        by_cases hk : k < (CEv.emit e).length
        · have htake : (emitted CEv.emit (e :: es)).take k = (CEv.emit e).take k := by
            have h0 : k - (CEv.emit e).length = 0 := by omega
            simp only [emitted, List.flatMap_cons, List.take_append, h0, List.take_zero,
              List.append_nil]
          have hread' : (CEv.emit e)[k]? = some (.clockRead c₁ v) := by
            simpa only [emitted, List.flatMap_cons, List.getElem?_append_left hk] using hread
          rw [htake] at hiso ⊢
          exact hblock3 hread' hiso
        · have htake : (emitted CEv.emit (e :: es)).take k =
              CEv.emit e ++ (emitted CEv.emit es).take (k - (CEv.emit e).length) := by
            simp only [emitted, List.flatMap_cons, List.take_append]
          have hread' : (emitted CEv.emit es)[k - (CEv.emit e).length]? =
              some (.clockRead c₁ v) := by
            have h := hread
            simp only [emitted, List.flatMap_cons] at h
            rwa [List.getElem?_append_right (by omega : (CEv.emit e).length ≤ k)] at h
          have hdom' : ((u0.ref.after ((emitted CEv.emit (e :: es)).take k)).dom c₁) =
              ((t.ref.after ((emitted CEv.emit es).take (k - (CEv.emit e).length))).dom c₁) := by
            rw [htake]
            simp only [State.after, List.foldl_append]
            rw [← hblock2]
            simp only [State.after, List.foldl_append]
          rw [hdom'] at hiso
          have hIH := ih2 (k - (CEv.emit e).length) c₁ v hread' hiso
          rw [htake, durOf_append] at *
          simp only [List.sum_append] at *
          have hdom2 : ((t.ref.after ((emitted CEv.emit es).take (k - (CEv.emit e).length))).dom c₁) =
              ((u0.ref.after ((emitted CEv.emit (e :: es)).take k)).dom c₁) := hdom'.symm
          rw [hdom'] at hIH
          have h1 := hblock1 ((u0.ref.after ((emitted CEv.emit (e :: es)).take k)).dom c₁)
          omega
  exact (key hreach).2 k c v hread hiso

end Gabbro.Core.Ref
