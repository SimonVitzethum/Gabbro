module

public import Core.Trusted.Code
public import Core.Trusted.Runs.CodeTransient
public import Core.Trusted.Proofs.Code.Faithful
public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Proofs.Code.IsolatedHw

/-
  The time of the code machine, for every program. A clock reads the steps since the last crash, in a
  time-partitioned domain only the steps of that domain. The duration of an instruction depends only on the
  state of its domain's timing cell, and only the instructions of that domain change that state. So for a
  domain whose timing cell no other domain shares, nothing another domain or the outside does changes what the
  domain can observe of time (`cstep_time_isolated`, `clockPrefixA`), and with row 28 readings go forward
  (`clockForwardA`). Where the hardware row shares a timing cell between domains, the other domain's
  instructions change the shared state and with it the durations: that is a timing channel the model shows, and
  the guarantee is not claimed.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every step an instruction of context `c` performs is a step of `c` and no crash. -/
theorem exec_ctx {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Step}
    {l' : Ctl} (h : Exec hw s c l d tl i (some r) l') : r.ctx = c ∧ r ≠ .crash := by
  cases h <;> exact ⟨rfl, fun e => by cases e⟩

/-- No instruction step is a restore (row 27): the step a host restore takes is no step any
    instruction of the code performs. -/
theorem exec_ne_restore {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Step} {l' : Ctl}
    (h : Exec hw s c l d tl i (some r) l') : ∀ snap : Snap, r ≠ .restore snap := by
  cases h <;> exact fun _ e => by cases e

/-- An instruction step leaves the steps clocks go by as they are; its own tick is a step after it. -/
theorem exec_ticks {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat} {tl : List (Ctx × Nat)}
    {i : Instr} {r : Option Step} {l' : Ctl} (h : Exec hw s c l d tl i r l') :
    (applyOpt s r).ticks = s.ticks ∧ (applyOpt s r).starts = s.starts := by
  cases h <;> exact ⟨rfl, rfl⟩

/-- The steps clocks go by after a step are those `ticksOf` lists. -/
theorem ticks_apply (s : State) (r : Step) : ticksOf s.ticks s [r] = (r.apply s).ticks := by
  cases r with
  | drainDev l => cases hf : s.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [ticksOf, Step.apply, hf]
  | _ => rfl

/-- The steps clocks go by after a run are those `ticksOf` lists. -/
theorem ticksOf_after (l : Run) (s : State) : ticksOf s.ticks s l = (s.after l).ticks := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih =>
    show ticksOf (ticksOf s.ticks s [r]) (r.apply s) l = ((r.apply s).after l).ticks
    rw [ticks_apply]
    exact ih _

/-- Only a crash begins a new start. -/
theorem starts_apply (s : State) (r : Step) (h1 : r ≠ .crash) (h2 : r ≠ .crashWarm) :
    (r.apply s).starts = s.starts := by
  cases r with
  | drainDev l => cases hf : s.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [Step.apply, hf]
  | crash => exact absurd rfl h1
  | crashWarm => exact absurd rfl h2
  | _ => rfl

/-- The number of the start after a run counts the crashes of the run, cold and warm ones. -/
theorem starts_after {p : Step → Bool} (hc : p .crash = true) (hw : p .crashWarm = true)
    (ho : ∀ r, r ≠ .crash → r ≠ .crashWarm → p r = false) (l : Run) (s : State) :
    (s.after l).starts = s.starts + l.countP p := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih =>
    show ((r.apply s).after l).starts = _
    rw [ih]
    by_cases h1 : r = .crash
    · subst h1
      rw [List.countP_cons_of_pos hc]
      show s.starts + 1 + _ = _
      omega
    · by_cases h2 : r = .crashWarm
      · subst h2
        rw [List.countP_cons_of_pos hw]
        show s.starts + 1 + _ = _
        omega
      · rw [starts_apply s r h1 h2, List.countP_cons_of_neg (by rw [ho r h1 h2]; exact Bool.false_ne_true)]

/-- Along a run without a crash the steps clocks go by only grow, in the same start. -/
theorem ticks_grow (l : Run) (s : State) (h : ∀ r ∈ l, r ≠ .crash ∧ r ≠ .crashWarm) :
    (∃ ext, (s.after l).ticks = s.ticks ++ ext) ∧ (s.after l).starts = s.starts := by
  induction l generalizing s with
  | nil => exact ⟨⟨[], (List.append_nil _).symm⟩, rfl⟩
  | cons r l ih =>
    obtain ⟨h1, h2⟩ := h r List.mem_cons_self
    obtain ⟨⟨ext, he⟩, hs⟩ := ih (r.apply s) fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    refine ⟨?_, hs.trans (starts_apply s r h1 h2)⟩
    have h3 : ∃ e1, (r.apply s).ticks = s.ticks ++ e1 := by
      cases r with
      | tick c d _ => exact ⟨_, rfl⟩
      | spec c _ _ _ _ _ d => exact ⟨_, rfl⟩
      | crash => exact absurd rfl h1
      | crashWarm => exact absurd rfl h2
      | drainDev l =>
        exact ⟨[], by cases hf : s.devPending.find? (fun p => p.2.2.loc = l) <;>
          simp only [Step.apply, hf, List.append_nil]⟩
      | _ => exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨e1, h4⟩ := h3
    exact ⟨e1 ++ ext, he.trans (by rw [h4, List.append_assoc])⟩

/-- The reference state after a step of the machine is the state after the steps the event emits. -/
theorem cstep_ref_after {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv}
    (h : CStep code decl hw u e t) : t.ref = u.ref.after (CEv.emit e) := by
  cases h with
  | @act c i r l => cases r <;> rfl
  | _ => rfl

/-- A clock reading is the step of a clock instruction, first of what its event emits, and shows what the hardware's
    clock reads in this start of the steps the context's clock goes by. -/
theorem cstep_clockRead {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv}
    (h : CStep code decl hw u e t) {k : Nat} {c : Ctx} {v : Nat} (hk : (CEv.emit e)[k]? = some (.clockRead c v)) :
    k = 0 ∧ v = hw.clock u.ref.starts (u.ref.clockTicks hw.isolated c) ∧ ∃ pc r, code.instr pc = some (.clock r) := by
  have hmem := List.mem_of_getElem? hk
  cases h with
  | @act c' i r l _ _ _ _ hi hx =>
    cases r with
    | none =>
      rcases List.mem_cons.mp hmem with h1 | h1
      · cases h1
      · cases List.mem_singleton.mp h1
    | some r' =>
      match k, hk with
      | 0, hk =>
        cases Option.some.inj hk
        cases hx with
        | clock r v hv => exact ⟨rfl, hv, _, r, hi⟩
      | 1, hk => cases hk
      | 2, hk => cases hk
  | @env r _ ho _ =>
    cases List.mem_singleton.mp hmem
    exact ho.elim
  | _ => cases List.mem_singleton.mp hmem

/-- Every clock reading in a run of the machine is what the hardware's clock shows in the start the run is in, of the
    steps the reading context's clock goes by, and the code holds a clock instruction. -/
theorem clockRead_at {code : Code} {decl : Decl} {hw : Hw} {u₀ u : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u₀ es u) : ∀ {k : Nat} {c : Ctx} {v : Nat},
    (emitted CEv.emit es)[k]? = some (.clockRead c v) →
    v = hw.clock (u₀.ref.after ((emitted CEv.emit es).take k)).starts
        ((u₀.ref.after ((emitted CEv.emit es).take k)).clockTicks hw.isolated c) ∧
      ∃ pc r, code.instr pc = some (.clock r) := by
  induction h with
  | refl => intro k c v hk; cases hk
  | @cons s t _ e es hst _ ih =>
    intro k c v hk
    have hcons : emitted CEv.emit (e :: es) = CEv.emit e ++ emitted CEv.emit es := List.flatMap_cons
    rw [hcons] at hk ⊢
    by_cases hlt : k < (CEv.emit e).length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨rfl, h1⟩ := cstep_clockRead hst hk
      exact h1
    · have hle : (CEv.emit e).length ≤ k := Nat.le_of_not_lt hlt
      rw [List.getElem?_append_right hle] at hk
      have h1 : s.ref.after ((CEv.emit e ++ emitted CEv.emit es).take k) =
          t.ref.after ((emitted CEv.emit es).take (k - (CEv.emit e).length)) := by
        rw [List.take_append, List.take_of_length_le hle, cstep_ref_after hst]
        exact List.foldl_append
      rw [h1]
      exact ih hk

/-- Row 28: more steps in the same start never lower a reading. -/
theorem clock_mono {h : Hw} (hr : (catalogue 28).holds h) (s : Nat) (tl ext : List (Nat × Nat)) :
    h.clock s tl ≤ h.clock s (tl ++ ext) := by
  obtain ⟨n, _, h1⟩ := hr
  exact Nat.le_trans (Nat.le_min.mpr ⟨Nat.le_add_right _ _, Nat.le_sub_one_of_lt ((h1 s).2.1 tl)⟩) ((h1 s).2.2 tl ext)

/-- Two contexts whose domains keep no time of their own, or the same one, go by the same steps. -/
theorem clockTicks_grow {s s' : State} {isolated : Domain → Bool} {c c' : Ctx} {ext : List (Ctx × Domain × Nat)}
    (hs : s'.ticks = s.ticks ++ ext)
    (hd : isolated (s.dom c) = false ∧ isolated (s'.dom c') = false ∨ s.dom c = s'.dom c') :
    ∃ e, s'.clockTicks isolated c' = s.clockTicks isolated c ++ e := by
  have hp : (fun p : Ctx × Domain × Nat => !isolated (s'.dom c') || p.2.1 == s'.dom c') =
      fun p => !isolated (s.dom c) || p.2.1 == s.dom c := by
    rcases hd with ⟨h1, h2⟩ | h1
    · rw [h1, h2]
      rfl
    · rw [h1]
  refine ⟨(ext.filter fun p => !isolated (s.dom c) || p.2.1 == s.dom c).map fun p => (p.1, p.2.2), ?_⟩
  unfold State.clockTicks
  rw [hs, hp, List.filter_append, List.map_append]

/-- The clock prefix leg over A: a clock reading of a context of a declared-isolated domain is the hardware's reading,
    in the start the run is in, of that domain's own steps since the last crash strictly before the read. -/
theorem clockPrefixA {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw}
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    Gabbro.Core.Ref.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock
      (fun sr => ∃ (ctl : Ctx → Ctl) (ua : Nat → Nat) (es : List (Option CEv)) (u : CSys),
        ReachesBy (Gabbro.Core.Goal.CodeModel.step M p h) ⟨sr.1, ctl, ua, []⟩ es u ∧ sr.2 = emitted CEv.emit es) := by
  rintro ⟨s, _⟩ ⟨ctl, ua, es, u, hreach, rfl⟩ k c v hk hiso
  have h1 : h.isolated ((s.after ((emitted CEv.emit es).take k)).dom c) = true := isolated_hw_of_rowsHold hrows _ hiso
  have h2 := (clockRead_at hreach hk).1
  unfold State.clockTicks at h2
  simp only [h1, Bool.not_true, Bool.false_or] at h2
  show v = h.clock _ (((ticksOf s.ticks s _).filter _).map _)
  rw [ticksOf_after]
  refine h2.trans (congrArg (fun n => h.clock n _) ?_)
  refine starts_after rfl rfl (fun r g1 g2 => ?_) _ _
  cases r with
  | crash => exact absurd rfl g1
  | crashWarm => exact absurd rfl g2
  | _ => rfl

/-- Readings go forward over A: with row 28 for a text that reads the clock, every reading is below `2 ^ 64`, and a
    later one of the same start is no smaller, in the common time and in a domain's own. -/
theorem clockForwardA {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw}
    (hclk : (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p)
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) :
    Gabbro.Core.Ref.ClockForward h.isolated
      (fun sr => ∃ (ctl : Ctx → Ctl) (ua : Nat → Nat) (es : List (Option CEv)) (u : CSys),
        ReachesBy (Gabbro.Core.Goal.CodeModel.step M p h) ⟨sr.1, ctl, ua, []⟩ es u ∧ sr.2 = emitted CEv.emit es) := by
  rintro ⟨s, _⟩ ⟨ctl, ua, es, u, hreach, rfl⟩ k c v hk
  obtain ⟨hv, hcl⟩ := clockRead_at hreach hk
  have h28 := hrows.1 28 (hclk hcl)
  refine ⟨?_, fun k' c' v' hlt hk' hno hd => ?_⟩
  · obtain ⟨n, _, h1⟩ := h28
    rw [hv]
    exact (h1 _).2.1 _
  · obtain ⟨hv', -⟩ := clockRead_at hreach hk'
    generalize emitted CEv.emit es = l at *
    have hsplit : l.take k' = l.take k ++ (l.take k').drop k := by
      conv_lhs => rw [← List.take_append_drop k (l.take k')]
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    have hafter : s.after (l.take k') = (s.after (l.take k)).after ((l.take k').drop k) := by
      conv_lhs => rw [hsplit]
      exact List.foldl_append
    obtain ⟨⟨ext, he⟩, hst⟩ := ticks_grow ((l.take k').drop k) (s.after (l.take k)) fun r hr => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
      rw [List.getElem?_drop, List.getElem?_take] at hj
      split at hj
      · rename_i hjk
        cases j with
        | zero =>
          rw [Nat.add_zero] at hj
          cases hj.symm.trans hk
          exact ⟨nofun, nofun⟩
        | succ j =>
          obtain ⟨g1, g2⟩ := hno (k + (j + 1)) (by omega) hjk
          exact ⟨fun e => g1 (hj.trans (congrArg some e)), fun e => g2 (hj.trans (congrArg some e))⟩
      · cases hj
    rw [← hafter] at he hst
    obtain ⟨e, h1⟩ := clockTicks_grow he hd
    rw [hv, hv', hst, h1]
    exact clock_mono h28 _ _ _

/-- Time isolation: when the timing cell of domain `d` belongs to `d` alone and the outside does not share it,
    a step of a context of another domain that stays outside `d` (a context that switches into `d` charges
    the switch to `d`), a transient execution of such a context and every step of the
    outside but a crash, which begins a new start, leave both the steps the clock of `d` goes by and the state of its
    timing cell unchanged. -/
theorem cstep_time_isolated {code : Code} {decl : Decl} {hw : Hw} {u t : CSys} {e : Option CEv} {d : Nat}
    (h : CStep code decl hw u e t) (hpart : ∀ d', hw.timingCell d' = hw.timingCell d → d' = d)
    (hother : ∀ c r v dur cell w rd, e = some (.act c r v dur cell w rd) → u.ref.dom c ≠ d ∧ t.ref.dom c ≠ d)
    (hspec : ∀ c pc n cell w sc ds, e = some (.spec c pc n cell w sc ds) → u.ref.dom c ≠ d)
    (hcrash : e ≠ some (.env .crash) ∧ e ≠ some (.env .crashWarm))
    (hout : hw.outsideTouches (hw.timingCell d) = false) (hmem : hw.memPartitioned d = true)
    (hcore : hw.corePartitioned d = true)
    (hstable : hw.stableHw = true) (hres : hw.noRestore = true) :
    (t.ref.ticks.filter fun p => p.2.1 == d) = (u.ref.ticks.filter fun p => p.2.1 == d) ∧
      t.uarch (hw.timingCell d) = u.uarch (hw.timingCell d) := by
  have hadd : ∀ (tl : List (Ctx × Domain × Nat)) (c : Ctx) (d' ds : Nat), d' ≠ d →
      ((tl ++ [(c, d', ds)]).filter fun p => p.2.1 == d) = tl.filter fun p => p.2.1 == d := by
    intro tl c d' ds hne
    have h1 : ([(c, d', ds)].filter fun p => p.2.1 == d) = [] :=
      List.filter_cons_of_neg (by rw [beq_eq_false_iff_ne.mpr hne]; exact Bool.false_ne_true)
    rw [List.filter_append, h1, List.append_nil]
  cases h with
  | @act c i r l _ _ _ _ _ hx =>
    obtain ⟨hd, hd'⟩ := hother c _ _ _ _ _ _ rfl
    refine ⟨?_, ?_⟩
    · show (((applyOpt u.ref r).ticks ++ [(c, (applyOpt u.ref r).dom c, _)]).filter _) = _
      rw [(exec_ticks hx).1]
      exact hadd _ _ _ _ hd'
    · have hne : hw.timingCell d ≠ hw.timingCell (u.ref.dom c) := fun e => hd (hpart _ e.symm)
      simp only [upd]
      rw [if_neg hne]
  | @spec c _ _ _ ds _ _ _ _ _ _ =>
    have hd := hspec c _ _ _ _ _ _ rfl
    refine ⟨hadd _ _ _ _ hd, ?_⟩
    have hne : hw.timingCell d ≠ hw.timingCell (u.ref.dom c) := fun e => hd (hpart _ e.symm)
    simp only [upd]
    rw [if_neg hne]
  | @noise cell w hn =>
    refine ⟨rfl, ?_⟩
    have hne : hw.timingCell d ≠ cell := fun e => by
      rcases hn with h1 | ⟨d', hd', hmem'⟩ | ⟨d', hd', hcore'⟩ | h2
      · rw [← e] at h1; rw [h1] at hout; cases hout
      · have : d' = d := hpart d' (hd'.trans e.symm)
        rw [this] at hmem'; rw [hmem] at hmem'; cases hmem'
      · have : d' = d := hpart d' (hd'.trans e.symm)
        rw [this] at hcore'; rw [hcore] at hcore'; cases hcore'
      · rw [hstable] at h2; cases h2
    simp only [upd]
    rw [if_neg hne]
  | @env r _ ho _ =>
    refine ⟨?_, rfl⟩
    cases r with
    | drainDev l =>
      cases hf : u.ref.devPending.find? (fun p => p.2.2.loc = l) <;> simp only [Step.apply, hf]
    | restore snap => exact ho.elim
    | crash => exact absurd rfl hcrash.1
    | crashWarm => exact absurd rfl hcrash.2
    | _ => first | rfl | exact ho.elim
  | restore hno => rw [hres] at hno; cases hno
  | _ => exact ⟨rfl, rfl⟩

end Gabbro.Core.Ref
