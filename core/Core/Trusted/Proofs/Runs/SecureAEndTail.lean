module

public import Core.Trusted.Proofs.Runs.SecureAEndEnabled

/- Answers after the end of machine A: from a final state (every started context of the program ended)
the only steps are answers arriving, since acting, transient, noise and fault steps need a non-final
run, a crash the hardware does not have, and every other outside step a party the declarations do not
have; these answers replay from another final state with the same started contexts (payload zeroed,
which the level-`0` observations cannot see), and the observations of a run are unchanged by them. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- From a final state, the only step is an answer arriving; it leaves the started contexts, the
controls, the timing cells and the timeline unchanged and the state final. -/
theorem final_step_recv {u v : CSys} {e : Option CEv} (hfin : CodeFinal declIso u)
    (hpend : u.ref.devPending = [])
    (hstep : CStep aEndCode declIso hwEnd u e v) :
    ∃ c m, e = some (.env (.recv c m)) ∧ u.ref.started c = true ∧ m.label = 1 ∧
      CodeFinal declIso v ∧ v.ref.started = u.ref.started ∧ v.uarch = u.uarch ∧
      v.timeline = u.timeline ∧ v.ctl = u.ctl ∧ v.ref.devPending = [] := by
  cases hstep with
  | act _ hout hstart hend _ _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
  | @env r ctl' ho hnd =>
      cases r <;> simp only [OutsideStep, hwEnd, hwIso, aHw, hwZero, declIso, aDecl, ↓reduceCtorEq, false_and] at ho
      refine ⟨_, _, rfl, ho.1, ho.2.1, ?_, rfl, rfl, rfl, hnd.2 ⟨(fun h => by cases h), (fun h => by cases h)⟩, ?_⟩
      · intro c' hstart' hout'
        exact hfin c' hstart' hout'
      · exact hpend
      · simp_all only [hwEnd, hwIso, aHw, hwZero, ↓reduceCtorEq, false_and, false_or, or_false]
      · simp_all only [hwEnd, hwIso, aHw, hwZero, ↓reduceCtorEq, false_and, false_or, or_false]
      · simp_all only [hwEnd, hwIso, aHw, hwZero, ↓reduceCtorEq, false_and, false_or, or_false]
      · obtain ⟨-, c, via, ev, hm, -⟩ := ho
        rw [hpend] at hm
        cases hm
      · exact absurd ho.1 (by simp only [false_or, not_false_eq_true])
      · exact ho.elim False.elim (fun h => False.elim h.2)
      · obtain ⟨-, hm, -⟩ := ho
        rw [hpend] at hm
        cases hm
  | spec _ hout hstart hend _ _ _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
  | noise hfin' =>
      simp only [hwEnd, hwIso, aHw, hwZero, ↓reduceCtorEq, false_and, false_or, or_false] at hfin'
      rcases hfin' with ⟨d, -, hd⟩ | ⟨d, -, hd⟩ <;> cases hd
  | glitch _ _ hout hstart hend =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
  | glitchPc _ _ hout hstart hend _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
  | undSet _ _ hout hstart hend _ _ =>
      have hend' := hfin _ hstart hout
      rw [hend] at hend'
      cases hend'
  | undRegRead hno _ _ => simp only [hwEnd, hwIso, ↓reduceCtorEq] at hno
  | physObsCF hno _ _ => simp only [hwEnd, hwIso, ↓reduceCtorEq] at hno
  | restore hno => simp only [hwEnd, hwIso, ↓reduceCtorEq] at hno
  | clockJump hlt =>
      rename_i c0 d0
      exact absurd hlt (by
        show ¬ ((List.map Prod.snd (u.wallTimeline ++ [(c0, d0)])).sum <
          (List.map Prod.snd u.wallTimeline).sum + d0)
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)

/-- No context can act in a final state. -/
theorem final_notEnabled {u : CSys} (hfin : CodeFinal declIso u) (c : Ctx) :
    ¬ Enabled aEndCode declIso hwEnd u c := by
  rintro ⟨r, v, d, cell, w, _rd, t, hstep⟩
  cases hstep with
  | act _ hout hstart hend _ _ =>
      have hend' := hfin c hstart hout
      rw [hend] at hend'
      cases hend'

/-- Every step of a suffix from a final state is an answer arriving, and every state of the suffix is
final with the start's started contexts, controls, timing cells and timeline. -/
theorem trace_final_classify : ∀ {u : CSys} {suf : List (Option CEv × CSys)},
    Trace (CStep aEndCode declIso hwEnd) u suf → CodeFinal declIso u →
    u.ref.devPending = [] →
    ∀ p ∈ suf, ∃ c m, p.1 = some (.env (.recv c m)) ∧ m.label = 1 ∧
      CodeFinal declIso p.2 ∧ p.2.timeline = u.timeline ∧ p.2.uarch = u.uarch ∧
      p.2.ctl = u.ctl ∧ p.2.ref.started = u.ref.started ∧ p.2.ref.devPending = [] := by
  intro u suf htr
  induction htr with
  | nil =>
      intro _ _ p hp
      exact absurd hp List.not_mem_nil
  | cons hstep htr ih =>
      intro hwfin hpendw p hp
      obtain ⟨c, m, rfl, -, hlabel, hfinw, hstartw, huarchw, htlw, hctlw, hpendv⟩ :=
        final_step_recv hwfin hpendw hstep
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨c, m, rfl, hlabel, hfinw, htlw, huarchw, hctlw, hstartw, hpendv⟩
      · obtain ⟨c', m', h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih hfinw hpendv p hp
        exact ⟨c', m', h1, h2, h3, h4.trans htlw, h5.trans huarchw, h6.trans hctlw,
          h7.trans hstartw, h8⟩

/-- Answers after the end replay from another final state with the same started contexts, their
payloads zeroed; every replayed state is final with the target's started contexts, controls, timing
cells and timeline. -/
theorem trace_final_replay : ∀ {u : CSys} {suf : List (Option CEv × CSys)},
    Trace (CStep aEndCode declIso hwEnd) u suf → CodeFinal declIso u →
    u.ref.devPending = [] →
    ∀ {v : CSys}, CodeFinal declIso v → v.ref.started = u.ref.started →
      v.ref.devPending = [] →
      ∃ suf', Trace (CStep aEndCode declIso hwEnd) v suf' ∧
        (∀ p ∈ suf', ∃ c m, p.1 = some (.env (.recv c m)) ∧ m.label = 1 ∧ m.payload = 0 ∧
          CodeFinal declIso p.2 ∧ p.2.timeline = v.timeline ∧ p.2.uarch = v.uarch ∧
          p.2.ctl = v.ctl ∧ p.2.ref.started = v.ref.started ∧ p.2.ref.devPending = []) ∧
        suf'.length = suf.length := by
  intro u suf htr
  induction htr with
  | nil =>
      intro _ _ v _ _ _
      exact ⟨[], Trace.nil v, fun p hp => absurd hp List.not_mem_nil, rfl⟩
  | cons hstep htr ih =>
      intro hu hpendu v hv hstart hvpend
      obtain ⟨c, m, rfl, hstartc, hlabel, hfinw, hstartw, -, -, -, hpendw⟩ :=
        final_step_recv hu hpendu hstep
      have hstepv : CStep aEndCode declIso hwEnd v
          (some (.env (.recv c ⟨m.qid, m.label, 0⟩)))
          ⟨(Step.recv c ⟨m.qid, m.label, 0⟩).apply v.ref, v.ctl, v.uarch, v.timeline⟩ :=
        CStep.env 
          ⟨(congrFun hstart c).trans hstartc, hlabel,
            Nat.pow_pos (show (0 : Nat) < 2 by decide), fun hr _ => (hr rfl).elim⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩
      obtain ⟨-, -, -, -, -, hfinw₂, hstartw₂, huarchw₂, htlw₂, hctlw₂, hpendw₂⟩ :=
        final_step_recv hv hvpend hstepv
      obtain ⟨suf'', htr'', hprop'', hlen''⟩ :=
        ih hfinw hpendw hfinw₂ (hstartw₂.trans (hstart.trans hstartw.symm)) hpendw₂
      refine ⟨_ :: suf'', Trace.cons hstepv htr'', ?_,
        by simp only [List.length_cons, hlen'']⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨c, ⟨m.qid, m.label, 0⟩, rfl, hlabel, rfl, hfinw₂, htlw₂, huarchw₂, hctlw₂,
          hstartw₂, hpendw₂⟩
      · obtain ⟨c', m', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hprop'' p hp
        exact ⟨c', m', h1, h2, h3, h4, h5.trans htlw₂, h6.trans huarchw₂, h7.trans hctlw₂,
          h8.trans hstartw₂, h9⟩

/-- A trace and a suffix from its last state are one trace. -/
theorem trace_append_last {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u : Sys} :
    ∀ {tr suf : List (Option Ev × Sys)}, Trace step u tr →
      Trace step ((tr.getLast?.map Prod.snd).getD u) suf → Trace step u (tr ++ suf) := by
  intro tr suf
  induction tr generalizing u with
  | nil =>
      intro _ hs
      exact hs
  | cons hd tl ih =>
      intro htr hs
      have hlast : (((hd :: tl).getLast?.map Prod.snd).getD u) =
          ((tl.getLast?.map Prod.snd).getD hd.2) := by
        cases tl with
        | nil => rfl
        | cons y tl => rfl
      rw [hlast] at hs
      cases htr with
      | cons hstep htr =>
          exact Trace.cons hstep (ih htr hs)

open Classical in
/-- Appending an entry whose value is the last entry's value changes no change list. -/
theorem changesOf_append_single {α : Type} {y : α × Nat} :
    ∀ {l : List (α × Nat)}, (l.getLast?.map Prod.fst) = some y.1 →
      changesOf (l ++ [y]) = changesOf l := by
  intro l
  induction l with
  | nil =>
      intro h
      simp only [List.getLast?_nil, Option.map_none, reduceCtorEq] at h
  | cons a l ih =>
      intro h
      cases l with
      | nil =>
          have hay : a.1 = y.1 := by
            simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h
            exact h
          show changesOf [a, y] = changesOf [a]
          rw [changesOf_cons_step]
          show (if a.1 = y.1 then a :: [] else a :: y :: []) = [a]
          rw [if_pos hay]
      | cons b l =>
          have h' : ((b :: l).getLast?.map Prod.fst) = some y.1 := h
          calc changesOf ((a :: b :: l) ++ [y])
              = match changesOf ((b :: l) ++ [y]) with
                | [] => [a]
                | x :: rest => if a.1 = x.1 then a :: rest else a :: x :: rest :=
                changesOf_cons_step a _
            _ = match changesOf (b :: l) with
                | [] => [a]
                | x :: rest => if a.1 = x.1 then a :: rest else a :: x :: rest := by
                rw [ih h']
            _ = changesOf (a :: b :: l) := (changesOf_cons_step a (b :: l)).symm

/-- Appending entries whose values are the last entry's value changes no change list. -/
theorem changesOf_append_const {α : Type} {f : α} (l' : List (α × Nat)) :
    ∀ {l : List (α × Nat)}, (l.getLast?.map Prod.fst) = some f →
      (∀ x ∈ l', x.1 = f) → changesOf (l ++ l') = changesOf l := by
  induction l' with
  | nil =>
      intro l _ _
      simp only [List.append_nil]
  | cons y l' ih =>
      intro l hl hy
      have hy1 : y.1 = f := hy y (List.mem_cons_self)
      have htail : ∀ x ∈ l', x.1 = f := fun x hx => hy x (List.mem_cons_of_mem y hx)
      have hl' : ((l ++ [y]).getLast?.map Prod.fst) = some f := by
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, hy1]
      rw [show l ++ y :: l' = (l ++ [y]) ++ l' from (List.append_assoc l [y] l').symm,
        ih hl' htail,
        changesOf_append_single (y := y) (hl.trans (congrArg some hy1.symm))]

/-- The shared timing cells of `hwEnd` are never shared: the view is constantly `none`. -/
theorem sharedView_hwEnd (u : CSys) : sharedView hwEnd u = fun _ => none := rfl

/-- Answers after the end change no shared timing cell: the shared view of the extended run is the
prefix's one constant change. -/
theorem sharedSeen_append_recv {p : Option CEv × CSys} {rest suf : List (Option CEv × CSys)}
    {t : Nat} (hp : hwEnd.wall p.2.wallTimeline = t) :
    sharedSeen hwEnd ((p :: rest) ++ suf) = [(fun _ => none, t)] := by
  have hconst : ∀ x ∈ (sharedView hwEnd p.2, hwEnd.wall p.2.wallTimeline) ::
      (rest.map (fun q => (sharedView hwEnd q.2, hwEnd.wall q.2.wallTimeline)) ++
        suf.map (fun q => (sharedView hwEnd q.2, hwEnd.wall q.2.wallTimeline))),
      x.1 = (fun _ => none) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact sharedView_hwEnd p.2
    · rw [List.mem_append] at hx
      rcases hx with hx | hx
      · rw [List.mem_map] at hx
        obtain ⟨q, -, rfl⟩ := hx
        exact sharedView_hwEnd q.2
      · rw [List.mem_map] at hx
        obtain ⟨q, -, rfl⟩ := hx
        exact sharedView_hwEnd q.2
  unfold sharedSeen
  rw [List.map_append]
  show changesOf ((sharedView hwEnd p.2, hwEnd.wall p.2.wallTimeline) ::
    (rest.map (fun q => (sharedView hwEnd q.2, hwEnd.wall q.2.wallTimeline)) ++
      suf.map (fun q => (sharedView hwEnd q.2, hwEnd.wall q.2.wallTimeline)))) = _
  exact (changesOf_const_head _ _ hconst).trans
    (congrArg (fun s => [(fun _ => none, s)]) hp)

/-- Answers after the end are no noise: the transient starts and register faults of the extended run
are the prefix's. -/
theorem noiseOf_append_recv {tr suf : List (Option CEv × CSys)}
    (h : ∀ p ∈ suf, ∃ c m, p.1 = some (.env (.recv c m))) :
    noiseOf (tr ++ suf) = noiseOf tr := by
  revert h
  induction suf generalizing tr with
  | nil =>
      intro _
      simp only [List.append_nil]
  | cons p suf ih =>
      intro h
      obtain ⟨c, m, hp1⟩ := h p List.mem_cons_self
      have hmem : ∀ q ∈ suf, ∃ c m, q.1 = some (.env (.recv c m)) :=
        fun q hq => h q (List.mem_cons_of_mem p hq)
      have hstep : noiseOf (tr ++ [p]) = noiseOf tr := by
        unfold noiseOf
        rw [List.filterMap_append]
        simp only [List.filterMap_cons, hp1, reduceCtorEq, List.filterMap_nil, List.append_nil]
      rw [show tr ++ p :: suf = (tr ++ [p]) ++ suf from (List.append_assoc tr [p] suf).symm,
        ih hmem, hstep]

/-- The last entry of a mapped list is the mapped last entry. -/
theorem getLast?_map_local {α β : Type} (f : α → β) (l : List α) :
    (l.map f).getLast? = l.getLast?.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b l => exact ih

/-- One answer after the end changes no enabled change: the seen list gains the final entry, which
is the prefix's last change again. -/
theorem enabledChanges_append_single {tr : List (Option CEv × CSys)} {p : Option CEv × CSys}
    {u : CSys} (hlast : lastState aU0 tr = u) (hfinu : CodeFinal declIso u)
    (hu : obsTimeA declIso hwEnd 0 u = 102)
    (hentryp : (fun c => Enabled aEndCode declIso hwEnd p.2 c) = (fun _ => False))
    (htimep : obsTimeA declIso hwEnd 0 p.2 = 102) :
    enabledChanges aEndCode declIso hwEnd aU0 0 (tr ++ [p]) =
      enabledChanges aEndCode declIso hwEnd aU0 0 tr := by
  have huentry : (fun c => Enabled aEndCode declIso hwEnd u c) = (fun _ => False) :=
    funext fun c => propext ⟨fun h => absurd h (final_notEnabled hfinu c), fun h => h.elim⟩
  have hlastentry : (enabledSeen aEndCode declIso hwEnd aU0 0 tr).getLast? =
      some ((fun c => Enabled aEndCode declIso hwEnd u c), obsTimeA declIso hwEnd 0 u) := by
    unfold enabledSeen
    rw [getLast?_map_local,
      show (List.range (tr.length + 1)).getLast? = some tr.length from by
        rw [List.range_succ]
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or]]
    simp only [Option.map_some]
    rw [List.take_of_length_le (Nat.le_refl _), hlast]
  have hsplit : enabledSeen aEndCode declIso hwEnd aU0 0 (tr ++ [p]) =
      enabledSeen aEndCode declIso hwEnd aU0 0 tr ++
        [((fun c => Enabled aEndCode declIso hwEnd p.2 c), obsTimeA declIso hwEnd 0 p.2)] := by
    unfold enabledSeen
    have hlen : (tr ++ [p]).length + 1 = (tr.length + 1) + 1 := by
      rw [List.length_append, List.length_singleton]
    rw [hlen, List.range_succ, List.map_append]
    congr 1
    · apply List.map_congr_left
      intro j hj
      rw [List.mem_range] at hj
      rw [List.take_append_of_le_length (by omega)]
    · simp only [List.map_singleton]
      have hlastp : lastState aU0 ((tr ++ [p]).take (tr.length + 1)) = p.2 := by
        rw [List.take_of_length_le (by
          rw [List.length_append, List.length_singleton])]
        unfold lastState
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      rw [hlastp]
  unfold enabledChanges
  rw [hsplit]
  exact changesOf_append_single (by
    rw [hlastentry]
    simp only [Option.map_some]
    congr 1
    exact huentry.trans hentryp.symm)

/-- Answers after the end change no enabled change: every suffix state is final at the prefix's
observer time. -/
theorem enabledChanges_append_final : ∀ {u : CSys} {tr suf : List (Option CEv × CSys)},
    obsTimeA declIso hwEnd 0 u = 102 → CodeFinal declIso u → lastState aU0 tr = u →
    (∀ p ∈ suf, CodeFinal declIso p.2 ∧ p.2.timeline = u.timeline) →
    enabledChanges aEndCode declIso hwEnd aU0 0 (tr ++ suf) =
      enabledChanges aEndCode declIso hwEnd aU0 0 tr := by
  intro u tr suf
  induction suf generalizing u tr with
  | nil =>
      intro _ _ _ _
      simp only [List.append_nil]
  | cons p suf ih =>
      intro hu hfinu hlast hdis
      have hp := hdis p (List.mem_cons_self)
      have hlastp : lastState aU0 (tr ++ [p]) = p.2 := by
        unfold lastState
        simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
          Option.map_some, Option.getD_some]
      have hentryp : (fun c => Enabled aEndCode declIso hwEnd p.2 c) = (fun _ => False) :=
        funext fun c => propext ⟨fun h => absurd h (final_notEnabled hp.1 c), fun h => h.elim⟩
      have htimep : obsTimeA declIso hwEnd 0 p.2 = 102 := by
        have h1 : obsTimeA declIso hwEnd 0 p.2 = obsTimeA declIso hwEnd 0 u := by
          unfold obsTimeA CSys.wallTimeline
          rw [hp.2]
        rw [h1, hu]
      have hdis' : ∀ q ∈ suf, CodeFinal declIso q.2 ∧ q.2.timeline = p.2.timeline :=
        fun q hq => ⟨(hdis q (List.mem_cons_of_mem p hq)).1,
          by rw [(hdis q (List.mem_cons_of_mem p hq)).2, hp.2]⟩
      rw [show tr ++ p :: suf = (tr ++ [p]) ++ suf from (List.append_assoc tr [p] suf).symm,
        ih htimep hp.1 hlastp hdis',
        enabledChanges_append_single hlast hfinu hu hentryp htimep]

/-- Satisfiable: an answer arrives after every started context has ended. -/
theorem final_recv_erfuellbar :
    ∃ (u v : CSys) (c : Ctx) (m : Msg),
      CodeFinal declIso u ∧ CStep aEndCode declIso hwEnd u (some (.env (.recv c m))) v := by
  have hfin : CodeFinal declIso aEndS := by
    intro c hstart _
    cases c with
    | zero => rfl
    | succ n => cases hstart
  exact ⟨aEndS, ⟨(Step.recv 0 ⟨0, 1, 0⟩).apply aEndS.ref, aEndS.ctl, aEndS.uarch,
      aEndS.timeline⟩, 0, ⟨0, 1, 0⟩, hfin,
    CStep.env 
      ⟨rfl, rfl, Nat.pow_pos (show (0 : Nat) < 2 by decide), fun hr _ => (hr rfl).elim⟩ ⟨(fun h => nomatch h), fun _ => rfl⟩⟩

end Gabbro.Core.Ref
