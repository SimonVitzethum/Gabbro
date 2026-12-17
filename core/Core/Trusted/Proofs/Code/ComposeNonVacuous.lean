module

public import Core.Trusted.Runs.Compose
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The composition leg is not degenerate: dual sessions on a link can be declared, a message against the
  session breaks the session walk, and programs without links keep the leg.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations that speak the one-message session on channel `0`, answered on question `0`, as `side`. -/
def sessionDecl (side : Bool) : Decl :=
  { probDecl [] with session := fun ch => if ch = 0 then some (0, side, [(0, false, 0, 1)]) else none }

/-- The premises of the composition leg hold jointly with a link: two programs declare dual sessions. -/
theorem dualSessions_erfuellbar :
    DualSessions (fun k => sessionDecl (k == 1)) 2 [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] := by
  refine ⟨fun l hl => ?_, fun k x y hx hy _ => ?_, fun l hl ts hts t ht t' ht' _ _ _ => ?_,
    ?_, fun l hl => ?_⟩
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨by decide, by decide, by decide, rfl, rfl, _, rfl, rfl⟩
  · by_cases hk0 : k = 0
    · subst hk0
      have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
      rw [ho] at hx hy
      rw [List.mem_singleton] at hx hy
      rw [hx, hy]
    · by_cases hk1 : k = 1
      · subst hk1
        have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
        rw [ho] at hx hy
        rw [List.mem_singleton] at hx hy
        rw [hx, hy]
      · have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k = [] := by
          have h0 : (0 : Nat) ≠ k := fun h => hk0 h.symm
          have h1 : (1 : Nat) ≠ k := fun h => hk1 h.symm
          unfold Wiring.out
          simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
            List.append_nil]
        rw [ho] at hx
        cases hx
  · rw [List.mem_singleton] at hl
    subst hl
    have hts' : ts = [(0, false, 0, 1)] := by
      change some (0, false, [(0, false, 0, 1)]) = some (0, false, ts) at hts
      injection hts with hts
      cases hts
      rfl
    subst hts'
    rw [List.mem_singleton] at ht ht'
    rw [ht, ht']
  · intro k₁ k₂ x y hx hy hp _ _
    have hout : ∀ k (w : Wire), w ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k →
        (k = 0 ∧ w = ⟨0, 1, 0, 0⟩) ∨ (k = 1 ∧ w = ⟨0, 0, 0, 0⟩) := by
      intro k w hw
      by_cases hk0 : k = 0
      · subst hk0
        have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
        rw [ho, List.mem_singleton] at hw
        exact Or.inl ⟨rfl, hw⟩
      · by_cases hk1 : k = 1
        · subst hk1
          have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
          rw [ho, List.mem_singleton] at hw
          exact Or.inr ⟨rfl, hw⟩
        · have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k = [] := by
            have h0 : (0 : Nat) ≠ k := fun h => hk0 h.symm
            have h1 : (1 : Nat) ≠ k := fun h => hk1 h.symm
            unfold Wiring.out
            simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
              List.append_nil]
          rw [ho] at hw
          cases hw
    rcases hout k₁ x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hout k₂ y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨rfl, rfl⟩
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨by decide, by decide⟩

/-- A wire feeds its question only at its own `dst`: the other context of the same program is not fed. -/
theorem feeds_dst_refutable : ¬ Wiring.Feeds [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 1 1 0 := by
  rintro ⟨x, hx, -, hdst, -⟩
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  rw [ho, List.mem_singleton] at hx
  subst hx
  change (0 : Nat) = 1 at hdst
  cases hdst

/-- Satisfiable: a context waits on the question a wire feeds to it (`dst` itself), with nothing new to take. -/
theorem waitsOn_erfuellbar : ∃ (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c : Ctx),
    WaitsOn w code k k' u c := by
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], { instr := fun _ => some (.take 0 0), entry := fun _ => 0 }, 1, 0,
    { ref := { State.empty (fun _ => 0) with started := fun _ => true },
      ctl := fun _ => Ctl.init { instr := fun _ => some (.take 0 0), entry := fun _ => 0 } 0,
      uarch := fun _ => 0, timeline := [] }, 0, ?_⟩
  exact ⟨0, 0, rfl, rfl, rfl, Or.inl rfl, ⟨0, 1, 0, 0⟩, by rw [ho]; exact List.mem_cons_self, rfl, rfl, rfl⟩

/-- A message the session does not allow breaks the walk: side `true` may not speak first. -/
theorem walksSession_refutable : walksSession [(0, false, 0, 1)] 0 [(true, 0)] = false := rfl

/-- Programs without links keep the composition leg. -/
theorem systemKept_unlinked (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat)
    (u₀ : Nat → CSys) : SystemKept codes decls hws n [] u₀ := by
  intro state label _ _
  refine ⟨fun t k j c m _ hd => ?_, fun l hl => (nomatch hl), fun _ _ _ hex => ?_,
    fun _ m _ _ _ _ _ g hg hwait => ?_⟩
  · revert hd
    unfold deliver
    split
    · intro hd; cases hd
    · intro hd; cases hd
  · obtain ⟨t₀, g, hg, -, h⟩ := hex
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    rcases h p hp with ⟨p', -, hstuck⟩ | ⟨p', hstuck, -⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hfeed⟩ := hstuck.2 t₀ (Nat.le_refl _)
      obtain ⟨x, hx, _⟩ := hfeed
      cases hx
    · obtain ⟨_, _, _, _, _, _, _, _, hfeed⟩ := hstuck.2 t₀ (Nat.le_refl _)
      obtain ⟨x, hx, _⟩ := hfeed
      cases hx
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨_, _, _, _, _, _, _, _, _, hfeed⟩ := hwait p hp
    obtain ⟨x, hx, _⟩ := hfeed
    cases hx

/-- Satisfiable: a context that has not ended waits on the question a wire feeds to it (`WaitsOn` with its
    not-ended conjunct, as `Waiting` has). -/
theorem waitsOn_notEnded_erfuellbar : ∃ (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c : Ctx),
    WaitsOn w code k k' u c ∧ u.ref.ended c = false := by
  obtain ⟨w, code, k, k', u, c, hw⟩ := waitsOn_erfuellbar
  have hw2 := hw
  obtain ⟨m, q, -, hend, -⟩ := hw2
  exact ⟨w, code, k, k', u, c, hw, hend⟩

/-- The counterexample of the review, fulfilled under the fixed form: a context that has ended at a `take`
    of a fed question, with nothing new to take, satisfies every old condition of waiting but does not wait
    (`WaitsOn` now requires it has not ended), so no group owes a synchronising step of a dead context. -/
theorem waitsOn_deadNotWaits_erfuellbar : ∃ (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c : Ctx),
    u.ref.started c = true ∧ u.ref.ended c = true ∧
      (∃ m q, code.instr (u.ctl c).pc = some (.take m q) ∧
        (newestReceived u.ref c ((u.ctl c).reg q) = none ∨ (u.ctl c).msg m = newestReceived u.ref c ((u.ctl c).reg q)) ∧
        w.Feeds k' k c ((u.ctl c).reg q)) ∧ ¬ WaitsOn w code k k' u c := by
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], { instr := fun _ => some (.take 0 0), entry := fun _ => 0 }, 1, 0,
    { ref := { State.empty (fun _ => 0) with started := fun _ => true, ended := fun _ => true },
      ctl := fun _ => Ctl.init { instr := fun _ => some (.take 0 0), entry := fun _ => 0 } 0,
      uarch := fun _ => 0, timeline := [] }, 0, rfl, rfl, ⟨0, 0, rfl, Or.inl rfl,
      ⟨0, 1, 0, 0⟩, by rw [ho]; exact List.mem_cons_self, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨m, q, -, hend, -⟩
  exact absurd hend (by decide)

/-- The links respect labels when dual sessions are declared: the dual-session witness above also flows. -/
theorem dualSessions_linksFlow_erfuellbar :
    DualSessions (fun k => sessionDecl (k == 1)) 2 [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] :=
  dualSessions_erfuellbar

/-- Code whose first instruction loads and whose second either waits at a take (the device case)
    or waits for a lock. -/
def pollAskCode (lockDev : Bool) : Code :=
  { instr := fun pc => if pc = 0 then some (.load 0 0 0 .na 0 1) else if pc = 1 then
      (if lockDev then some (.lock 0 0) else some (.take 0 0)) else none, entry := fun c => c }

/-- A reference state in which the device (context `1`) has asked question `7` twice and received one answer
    (a second, cyclic question outstanding), both contexts hold the shared cell's handles and context `0`
    starts at the load. -/
def pollAskRef : State :=
  { State.empty (fun _ => 0) with
    cells := fun loc => if loc = 0 then some ⟨1, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩ else none,
    held := fun _ => [⟨0, 0, false⟩, ⟨0, 0, true⟩],
    received := [(1, ⟨7, 0, 0⟩)], askedBy := [(1, 7), (1, 7)], started := fun _ => true }

/-- The system state of `pollAskRef` under `code`: the device (context `1`) stands at its take
    with the question register holding `7` and the one answer already taken into register `0`. -/
def pollAskState (code : Code) : CSys :=
  { ref := pollAskRef,
    ctl := fun c => if c = 1 then { Ctl.init code c with reg := fun _ => 7, taken := fun _ => 1 }
      else Ctl.init code c, uarch := fun _ => 0, timeline := [] }

/-- Satisfiable: a poller waits on a device that itself waits at a take of a second question
    outstanding (more asks than answers, the one answer taken), in its second round of the question. -/
theorem waiting_pollAsked_erfuellbar :
    ∃ (code : Code) (u : CSys), Waiting code (fun c => c == 1) u 0 := by
  refine ⟨pollAskCode false, pollAskState (pollAskCode false), ?_⟩
  refine Waiting.pollAsked (d := 1) (tm := 0) (tq := 0) (cap := ⟨0, 0, true⟩) rfl rfl
    (by intro h; cases h) rfl
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) rfl rfl rfl
    ⟨⟨1, 0, 0, 0, .data, 0, .live, fun _ => none, false⟩, rfl, rfl, rfl,
      by show (0 : Nat) < 1; omega⟩ rfl rfl rfl List.mem_cons_self (show (1 : Nat) < 2 by omega) ?_
  intro k msg hk _
  have hk' : ([(1, ⟨7, 0, 0⟩)] : List (Ctx × Msg))[k]? = some (1, msg) := hk
  cases k with
  | zero => exact Nat.zero_lt_one
  | succ k =>
    rw [List.getElem?_cons_succ, List.getElem?_nil] at hk'
    cases hk'

/-- Code whose only instruction joins the context in register `0`. -/
def joinCode : Code :=
  { instr := fun pc => if pc = 0 then some (.join 0) else none, entry := fun c => c }

/-- A state whose context `0` stands at a join of context `1`, which has not ended. -/
def joinState : CSys :=
  { ref := { State.empty (fun _ => 0) with started := fun _ => true },
    ctl := fun c => if c = 0 then { Ctl.init joinCode 0 with reg := fun _ => 1 } else Ctl.init joinCode c,
    uarch := fun _ => 0, timeline := [] }

/-- Satisfiable: a context blocked at a join of an unended context has taken fewer than `n` steps and is
    counted by `StepsWithoutEnd` through its blockade, not through its step count. -/
theorem stepsWithoutEnd_blocked_erfuellbar :
    ∃ (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (c : Ctx) (n : Nat) (h : List Choice),
      StepsWithoutEnd code decl hw u₀ c n h ∧ ¬ ProgressEnabled code decl hw (lastState u₀ h) c ∧
        actsCount c h < n ∧ code.instr ((lastState u₀ h).ctl c).pc = some (.join 0) ∧
        (lastState u₀ h).ref.ended 1 = false := by
  have hblocked : ¬ ProgressEnabled joinCode (probDecl []) plainHw joinState 0 := by
    intro hprog
    simp only [ProgressEnabled] at hprog
    obtain ⟨es, u', st, v, d, cell, w, _rd, t, -, -, hstep, hsync, -⟩ := hprog
    cases hstep with
    | act _ _ _ _ hi hexec =>
      by_cases hpc : (u'.ctl 0).pc = 0
      · have h0 : joinCode.instr (u'.ctl 0).pc = some (.join 0) := by
          simp only [joinCode, hpc, if_true]
        rw [h0] at hi
        cases hi
        cases hexec with
        | join r _ =>
          simp only [Step.synchronizes] at hsync
          cases hsync
      · have h0 : joinCode.instr (u'.ctl 0).pc = none := by
          simp only [joinCode, hpc, if_false]
        rw [h0] at hi
        cases hi
  exact ⟨joinCode, probDecl [], plainHw, joinState, 0, 3, [],
    ⟨Or.inr (Or.inr hblocked), fun ch hch => absurd hch List.not_mem_nil⟩, hblocked,
    by show (0 : Nat) < 3; omega, rfl, rfl⟩

/-- A stop step of a started, unended, non-outside context at a `stop` instruction, with the state it
    leaves: the context ended, the others and the starts unchanged, every control but this one's as it was,
    this one's with the branches joining at its stop address closed. -/
theorem actStopStep (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (c : Ctx)
    (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : code.instr (u.ctl c).pc = some .stop) :
    ∃ (t : CSys) (v : Bool × Nat × Nat × Nat),
      CStep code decl hw u (some (.act c (some (.endCtx c)) v.1 v.2.1 v.2.2.1 v.2.2.2 false)) t ∧
        t.ref.ended = upd u.ref.ended c true ∧ t.ref.started = u.ref.started ∧
        t.ctl = upd u.ctl c ((u.ctl c).atJoin code) := by
  refine ⟨_, ⟨_, _, _, _⟩, CStep.act hfin hout hstart hend hinstr Exec.stop, rfl, rfl, rfl⟩

/-- A join step of a started, unended, non-outside context whose join target has ended, with the state
    it leaves: this context at its next instruction, the ended and started fields unchanged. -/
theorem actJoinStep (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (c : Ctx) (r : Reg)
    (hfin : ¬ CodeFinal decl u) (hout : decl.outside c = false)
    (hstart : u.ref.started c = true) (hend : u.ref.ended c = false)
    (hinstr : code.instr (u.ctl c).pc = some (.join r))
    (hended : u.ref.ended ((u.ctl c).reg r) = true) :
    ∃ (t : CSys) (v : Bool × Nat × Nat × Nat),
      CStep code decl hw u (some (.act c (some (.join c ((u.ctl c).reg r))) v.1 v.2.1 v.2.2.1 v.2.2.2 false)) t ∧
        t.ctl = upd u.ctl c (((u.ctl c).atJoin code).next) ∧ t.ref.ended = u.ref.ended ∧
        t.ref.started = u.ref.started := by
  refine ⟨_, ⟨_, _, _, _⟩, CStep.act hfin hout hstart hend hinstr (Exec.join r hended), rfl, rfl, rfl⟩

/-- Code whose contexts join the context in register `0` at address `0` and stop at address `1`. -/
def joinWorkerCode : Code :=
  { instr := fun pc => if pc = 0 then some (.join 0) else if pc = 1 then some .stop else none,
    entry := fun c => c }

/-- A state whose context `0` stands at a join of context `1` (in every register), whose context `1`
    stands at a stop; neither has ended. -/
def joinWorkerState : CSys :=
  { ref := { State.empty (fun _ => 0) with started := fun _ => true },
    ctl := fun c => if c = 0 then { Ctl.init joinWorkerCode 0 with reg := fun _ => 1 }
      else Ctl.init joinWorkerCode c,
    uarch := fun _ => 0, timeline := [] }

/-- Satisfiable: a main waiting at a join of a worker that can end is not deadlocked: the continuation
    in which the worker stops, the main joins and stops reaches a synchronising step of the main, so
    with fewer than `n` acts it is not counted by `StepsWithoutEnd`. -/
theorem stepsWithoutEnd_joinNotBlocked_erfuellbar :
    ∃ (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (c : Ctx) (n : Nat) (h : List Choice),
      ¬ StepsWithoutEnd code decl hw u₀ c n h ∧
        ProgressEnabled code decl hw (lastState u₀ h) c ∧ actsCount c h < n ∧
        code.instr ((lastState u₀ h).ctl c).pc = some (.join 0) ∧
        (lastState u₀ h).ref.ended 1 = false := by
  have hfin0 : ¬ CodeFinal (probDecl []) joinWorkerState := by
    intro hfin
    have h0 := hfin 0 rfl rfl
    change (false : Bool) = true at h0
    exact Bool.false_ne_true h0
  obtain ⟨u1, v1, hstep1, hended1, hstarted1, hctl1⟩ :=
    actStopStep joinWorkerCode (probDecl []) plainHw joinWorkerState 1 hfin0 rfl rfl rfl rfl
  have he0 : u1.ref.ended 0 = false := by rw [hended1]; rfl
  have hs0 : u1.ref.started 0 = true := by rw [hstarted1]; rfl
  have hfin1 : ¬ CodeFinal (probDecl []) u1 := by
    intro hfin
    have h0 := hfin 0 hs0 rfl
    rw [he0] at h0
    exact Bool.false_ne_true h0
  have hinstr0 : joinWorkerCode.instr (u1.ctl 0).pc = some (.join 0) := by rw [hctl1]; rfl
  have hendedJ : u1.ref.ended ((u1.ctl 0).reg 0) = true := by rw [hended1, hctl1]; rfl
  obtain ⟨u2, v2, hstep2, hctl2, hended2, hstarted2⟩ :=
    actJoinStep joinWorkerCode (probDecl []) plainHw u1 0 0 hfin1 rfl hs0 he0 hinstr0 hendedJ
  have he02 : u2.ref.ended 0 = false := by rw [hended2]; exact he0
  have hs02 : u2.ref.started 0 = true := by rw [hstarted2]; exact hs0
  have hfin2 : ¬ CodeFinal (probDecl []) u2 := by
    intro hfin
    have h0 := hfin 0 hs02 rfl
    rw [he02] at h0
    exact Bool.false_ne_true h0
  have hinstr2 : joinWorkerCode.instr (u2.ctl 0).pc = some .stop := by rw [hctl2, hctl1]; rfl
  obtain ⟨u3, v3, hstep3, -, -, -⟩ :=
    actStopStep joinWorkerCode (probDecl []) plainHw u2 0 hfin2 rfl hs02 he02 hinstr2
  have hprog : ProgressEnabled joinWorkerCode (probDecl []) plainHw joinWorkerState 0 := by
    refine ⟨[some (.act 1 (some (.endCtx 1)) v1.1 v1.2.1 v1.2.2.1 v1.2.2.2 false),
      some (.act 0 (some (.join 0 ((u1.ctl 0).reg 0))) v2.1 v2.2.1 v2.2.2.1 v2.2.2.2 false)], u2,
      .endCtx 0, v3.1, v3.2.1, v3.2.2.1, v3.2.2.2, false, u3,
      ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl _)), ?_, hstep3, rfl, True.intro⟩
    intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨fun h => ?_, fun l v h => ?_, fun c' pc r v' cap h => ?_⟩
      all_goals cases Option.some.inj h
    · refine ⟨fun h => ?_, fun l v h => ?_, fun c' pc r v' cap h => ?_⟩
      all_goals cases Option.some.inj h
  have hnot : ¬ StepsWithoutEnd joinWorkerCode (probDecl []) plainHw joinWorkerState 0 3 [] := by
    rintro ⟨hdisj, -⟩
    rcases hdisj with h | h | h
    · simp only [actsCount, List.filter_nil, List.length_nil] at h
      omega
    · obtain ⟨ch, hch, -⟩ := h
      cases hch
    · exact h hprog
  exact ⟨joinWorkerCode, probDecl [], plainHw, joinWorkerState, 0, 3, [], hnot, hprog,
    by show (0 : Nat) < 3; omega, rfl, rfl⟩

/-- Satisfiable: after crashes of both ends with no delivery between the later crash and the stretch, the
    session walks from its start state (the restarted messages are the session's first three steps). -/
theorem systemKept_bothCrash_erfuellbar :
    ∃ (label : Nat → Nat → Option CEv) (t0 : Nat),
      (t0 = 0 ∨ ∃ sa sb, sa < t0 ∧ sb < t0 ∧ label sa 0 = some (.env .crash) ∧
        label sb 1 = some (.env .crash) ∧ ∀ s, Nat.max sa sb ≤ s → s < t0 →
          linkStep ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ (label s) = []) ∧
      walksSession [(0, false, 0, 1), (1, true, 0, 2), (2, false, 1, 3)] 0
        [(false, 0), (true, 0), (false, 1)] = true := by
  refine ⟨fun t k => if t = 0 ∧ k = 0 then some (.env .crash)
    else if t = 1 ∧ k = 1 then some (.env .crash) else none, 2,
    Or.inr ⟨0, 1, by decide, by decide, rfl, rfl, ?_⟩, rfl⟩
  intro s hs1 hs2
  have hs1' : 1 ≤ s := hs1
  have hs : s = 1 := by omega
  subst hs
  rfl

/-- The counterexample of the review, fulfilled under the fixed form: the peer alone crashes, the survivor
    sends the session's third message (no transition of it from the start state), the old premise (a crash
    of one end) held at the stretch after that crash, and the new premise (crashes of both ends) does not,
    so the session conjunct is fulfilled vacuously for that stretch. -/
theorem systemKept_oneCrash_erfuellbar :
    ∃ (label : Nat → Nat → Option CEv),
      (3 = 0 ∨ label (3 - 1) 0 = some (.env .crash) ∨ label (3 - 1) 1 = some (.env .crash)) ∧
      ¬ (3 = 0 ∨ ∃ sa sb, sa < 3 ∧ sb < 3 ∧ label sa 0 = some (.env .crash) ∧
        label sb 1 = some (.env .crash) ∧ ∀ s, Nat.max sa sb ≤ s → s < 3 →
          linkStep ⟨0, 1, 0, 0, 0, 0, 0, 0⟩ (label s) = []) ∧
      walksSession [(0, false, 0, 1), (1, true, 0, 2), (2, false, 1, 3)] 0 [(false, 1)] = false := by
  refine ⟨fun t k => if t = 2 ∧ k = 1 then some (.env .crash) else none,
    Or.inr (Or.inr rfl), ?_, rfl⟩
  rintro (h | ⟨sa, -, -, -, hsa, -, -⟩)
  · exact absurd h (by decide)
  · change (if sa = 2 ∧ (0 : Nat) = 1 then some (CEv.env .crash) else none) =
      some (CEv.env .crash) at hsa
    rw [if_neg (fun hc => absurd hc.2 (by decide))] at hsa
    cases hsa

/-- Satisfiable: a crash at the very start is `Broken` once, and every later step lies after the last
    `Broken`, so the liveness conjuncts speak from the stretch after it (the canonical `t0 = 1`). -/
theorem systemKept_afterBroken_erfuellbar :
    ∃ (w : Wiring) (n : Nat) (state : Nat → (Nat → CSys) × Buffer)
      (label : Nat → Nat → Option CEv) (t0 m : Nat),
      Broken w n state label 0 ∧ t0 ≤ m ∧ (∀ s, t0 ≤ s → s < m → ¬ Broken w n state label s) ∧
      (∀ s, s < m → Broken w n state label s → s < t0) ∧
      (t0 = 0 ∨ Broken w n state label (t0 - 1)) ∧
      (∀ s, t0 ≤ s → ¬ Broken w n state label s) := by
  have hnb : ∀ s, 1 ≤ s →
      ¬ Broken [] 1 (fun _ => (fun _ => (⟨{ State.empty (fun _ => 0) with started := fun _ => true }, fun c => Ctl.init { instr := fun _ => none, entry := fun _ => 0 } c, fun _ => 0, []⟩ : CSys), []))
        (fun t k => if t = 0 ∧ k = 0 then some (.env .crash) else none) s := by
    intro s hs hb
    obtain ⟨k, hk, hor⟩ := hb
    have hk0 : k = 0 := by omega
    subst hk0
    rcases hor with hor | ⟨j, c, m, hmem, -, -⟩
    · change (if s = 0 ∧ (0 : Nat) = 0 then some (CEv.env .crash) else none) =
        some (CEv.env .crash) at hor
      rw [if_neg (fun hc => absurd hc.1 (by omega))] at hor
      cases hor
    · cases hmem
  refine ⟨[], 1, fun _ => (fun _ => (⟨{ State.empty (fun _ => 0) with started := fun _ => true }, fun c => Ctl.init { instr := fun _ => none, entry := fun _ => 0 } c, fun _ => 0, []⟩ : CSys), []),
    fun t k => if t = 0 ∧ k = 0 then some (.env .crash) else none, 1, 2,
    ⟨0, by decide, Or.inl rfl⟩, by decide, fun s hs1 _ => hnb s hs1, ?_,
    Or.inr ⟨0, by decide, Or.inl rfl⟩, fun s hs1 => hnb s hs1⟩
  intro s hs hb
  have hs01 : s = 0 ∨ s = 1 := by omega
  rcases hs01 with rfl | rfl
  · decide
  · exact absurd hb (hnb 1 (Nat.le_refl 1))

/-- Satisfiable: an outside answer on a fed question at a context the wire does not name is an outside
    step of the composite (authenticity is context-exact), while the same answer at the wire's own context
    is excluded. -/
theorem notLinkedRecv_dst_erfuellbar :
    ∃ (w : Wiring) (k : Nat) (c : Ctx) (m : Msg),
      NotLinkedRecv w k (some (.env (.recv c m))) ∧ c ≠ 0 ∧
      ¬ NotLinkedRecv w k (some (.env (.recv 0 m))) := by
  have hout : ∀ kk (y : Wire), y ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] kk →
      (kk = 0 ∧ y = ⟨0, 1, 0, 0⟩) ∨ (kk = 1 ∧ y = ⟨0, 0, 0, 0⟩) := by
    intro kk y hy
    by_cases hk0 : kk = 0
    · subst hk0
      have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
      rw [ho, List.mem_singleton] at hy
      exact Or.inl ⟨rfl, hy⟩
    · by_cases hk1 : kk = 1
      · subst hk1
        have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
        rw [ho, List.mem_singleton] at hy
        exact Or.inr ⟨rfl, hy⟩
      · have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] kk = [] := by
          have h0 : (0 : Nat) ≠ kk := fun h => hk0 h.symm
          have h1 : (1 : Nat) ≠ kk := fun h => hk1 h.symm
          unfold Wiring.out
          simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
            List.append_nil]
        rw [ho] at hy
        cases hy
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], 1, 1, ⟨0, 0, 0⟩, ?_, by decide, ?_⟩
  · intro c' m' he k' x hx _ hdst _
    cases he
    have hdst0 : x.dst = 0 := by
      rcases hout k' x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
    exact absurd (hdst0.symm.trans hdst) (by decide)
  · intro h
    have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
    exact h 0 ⟨0, 0, 0⟩ rfl 0 ⟨0, 1, 0, 0⟩ (by rw [ho]; exact List.mem_cons_self) rfl rfl rfl

/-- Code whose only instruction sends in register `0` on channel `0`. -/
def sendCode : Code :=
  { instr := fun pc => if pc = 0 then some (.send 0 0 0 0 false none) else none, entry := fun _ => 0 }

/-- A start state of `sendCode` with context `0` running and none ended. -/
def sendState : CSys :=
  { ref := { State.empty (fun _ => 0) with started := fun _ => true },
    ctl := fun c => Ctl.init sendCode c, uarch := fun _ => 0, timeline := [] }

/-- Satisfiable: a send on a linked channel is put into the buffer by `SysStep.sendIns`, addressed to a
    receiving context that has not ended and deliverable from there. -/
theorem sysStep_sendLive_erfuellbar :
    ∃ (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat) (w : Wiring)
      (u : (Nat → CSys) × Buffer) (e : Nat → Option CEv) (v : (Nat → CSys) × Buffer),
      SysStep codes decls hws n w u e v ∧ ∃ k j c, k < n ∧ j < n ∧ (u.1 j).ref.ended c = false ∧
        (deliver (w.out k) (e k)).isSome := by
  have hfin : ∀ (u : CSys), u = sendState → ¬ CodeFinal (probDecl []) u := by
    intro u hu hfin
    subst hu
    exact Bool.false_ne_true (hfin 0 rfl rfl)
  have hsender := CStep.act (code := sendCode) (decl := probDecl []) (hw := plainHw)
    (u := sendState) (c := 0) (i := .send 0 0 0 0 false none) (hfin sendState rfl) rfl rfl rfl rfl
    (Exec.send 0 0 0 0 false none)
  have hrecv := CStep.env (code := sendCode) (decl := probDecl []) (hw := plainHw)
    (u := sendState) (r := .recv 0 ⟨0, 0, 0⟩) (Or.inl (hfin sendState rfl))
    (show OutsideStep (probDecl []) plainHw plainHw.confined plainHw.faults plainHw.crashes
      sendState.ref (.recv 0 ⟨0, 0, 0⟩) from ⟨rfl, rfl, Nat.pow_pos (show (0 : Nat) < 2 by decide)⟩)
  exact ⟨fun _ => sendCode, fun _ => probDecl [], fun _ => plainHw, 2,
    [⟨0, 1, 0, 0, 0, 0, 0, 0⟩], (fun _ => sendState, []), _, _,
    SysStep.sendIns (k := 0) (j := 1) (c := 0) (m := ⟨0, 0, 0⟩) (show (0 : Nat) < 2 by decide) hsender rfl,
    0, 1, 0, by decide, by decide, rfl, rfl⟩


/-- Code: send question `0`, set register `0` to `1`, send again (now question `1`). -/
def swapCode : Code :=
  { instr := fun pc => if pc = 0 then some (.send 0 1 0 0 false none)
      else if pc = 1 then some (.const 0 1)
      else if pc = 2 then some (.send 0 1 0 0 false none) else none, entry := fun _ => 0 }

/-- A start state of `swapCode` with context `0` running and none ended. -/
def swapState : CSys :=
  { ref := { State.empty (fun _ => 0) with started := fun _ => true },
    ctl := fun c => Ctl.init swapCode c, uarch := fun _ => 0, timeline := [] }

/-- Without the `authenticLink` row the wire may deliver linked messages out of order: given the
    two sends (questions `0`, then `1`, payloads `0`, then `1`) and the peer's two receives in the
    swapped order, the buffer run realising them is a system run whose delivered sequence does not
    walk the session the sends were made in. -/
theorem swapWire_refutable {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw}
    {u0 : Nat → CSys} (hauth : ∀ k, (hws k).authenticLink = false)
    (hchain : ∃ v1 v2 v3 v4 d0 c0 w0 d1 c1 w1 d2 c2 w2 d3 c3 w3,
      CStep (codes 0) (decls 0) (hws 0) (u0 0)
        (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d0 c0 w0 false)) v1 ∧
      CStep (codes 0) (decls 0) (hws 0) v1
        (some (.act 0 none false d1 c1 w1 true)) v2 ∧
      CStep (codes 0) (decls 0) (hws 0) v2
        (some (.act 0 none false d2 c2 w2 true)) v3 ∧
      CStep (codes 0) (decls 0) (hws 0) v3
        (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d3 c3 w3 false)) v4)
    (hrecv : ∃ r1 r2, CStep (codes 1) (decls 1) (hws 1) (u0 1)
        (some (.env (.recv 0 ⟨0, 0, 1⟩))) r1 ∧
      CStep (codes 1) (decls 1) (hws 1) r1
        (some (.env (.recv 0 ⟨0, 0, 0⟩))) r2 ∧ r1.ref.ended 0 = false)
    (hend0 : (u0 1).ref.ended 0 = false)
    (hqlab : (decls 1).qlabel 0 = 0) :
    ∃ (state : Nat → (Nat → CSys) × Buffer) (label : Nat → Nat → Option CEv),
      (∀ t, SysStep codes decls hws 2 [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] (state t) (label t)
        (state (t + 1))) ∧
      label 4 1 = some (.env (.recv 0 ⟨0, 0, 1⟩)) ∧
      label 5 1 = some (.env (.recv 0 ⟨0, 0, 0⟩)) ∧
      walksSession [(0, false, 0, 1), (1, false, 1, 0)] 0 [(false, 1), (false, 0)] = false := by
  obtain ⟨v1, v2, v3, v4, d0, c0, w0, d1, c1, w1, d2, c2, w2, d3, c3, w3,
    hv1, hv2, hv3, hv4⟩ := hchain
  obtain ⟨r1, r2, hr1, hr2, hr1en⟩ := hrecv
  refine ⟨fun t => if t = 0 then (u0, [])
      else if t = 1 then (upd u0 0 v1, [(1, 0, ⟨0, 0, 0⟩)])
      else if t = 2 then (upd (upd u0 0 v1) 0 v2, [(1, 0, ⟨0, 0, 0⟩)])
      else if t = 3 then (upd (upd (upd u0 0 v1) 0 v2) 0 v3, [(1, 0, ⟨0, 0, 0⟩)])
      else if t = 4 then (upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4,
        [(1, 0, ⟨0, 0, 0⟩), (1, 0, ⟨0, 0, 1⟩)])
      else if t = 5 then (upd (upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4) 1 r1,
        [(1, 0, ⟨0, 0, 0⟩)])
      else (upd (upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4) 1 r2, []),
    fun t => if t = 0 then only 0 (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d0 c0 w0 false))
      else if t = 1 then only 0 (some (.act 0 none false d1 c1 w1 true))
      else if t = 2 then only 0 (some (.act 0 none false d2 c2 w2 true))
      else if t = 3 then only 0 (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d3 c3 w3 false))
      else if t = 4 then only 1 (some (.env (.recv 0 ⟨0, 0, 1⟩)))
      else if t = 5 then only 1 (some (.env (.recv 0 ⟨0, 0, 0⟩)))
      else fun _ => none,
    ?_, rfl, rfl, rfl⟩
  intro t
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ 6 ≤ t) with
    rfl | rfl | rfl | rfl | rfl | rfl | ht6
  · simp only []
    refine SysStep.sendIns (by decide) hv1 ?_
    exact rfl
  · simp only []
    refine SysStep.solo (by decide) hv2 ?_ ?_
    · rfl
    · intro h
      exact (Bool.false_ne_true ((hauth 0).symm.trans h)).elim
  · simp only []
    refine SysStep.solo (by decide) hv3 ?_ ?_
    · rfl
    · intro h
      exact (Bool.false_ne_true ((hauth 0).symm.trans h)).elim
  · simp only []
    refine SysStep.sendIns (by decide) hv4 ?_
    exact rfl
  · simp only [show ¬ ((4 : Nat) = 0) by decide, show ¬ ((4 : Nat) = 1) by decide,
      show ¬ ((4 : Nat) = 2) by decide, show ¬ ((4 : Nat) = 3) by decide,
      show ¬ ((4 + 1 : Nat) = 0) by decide, show ¬ ((4 + 1 : Nat) = 1) by decide,
      show ¬ ((4 + 1 : Nat) = 2) by decide, show ¬ ((4 + 1 : Nat) = 3) by decide,
      show ¬ ((4 + 1 : Nat) = 4) by decide, ↓reduceIte]
    refine SysStep.deliverBuf (codes := fun k => if k = 0 then swapCode else sendCode)
      (decls := fun _ => probDecl []) (hws := fun _ => plainHw) (n := 2)
      (w := [⟨0, 1, 0, 0, 0, 0, 0, 0⟩]) (u := upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4)
      (buf := [(1, 0, ⟨0, 0, 0⟩), (1, 0, ⟨0, 0, 1⟩)]) (buf' := [(1, 0, ⟨0, 0, 0⟩)])
      (j := 1) (c := 0) (m := ⟨0, 0, 1⟩) (show (1 : Nat) < 2 by decide)
      (List.mem_cons_of_mem _ (List.mem_singleton_self _)) rfl ?_ ?_ ?_
    · intro h
      exact (Bool.false_ne_true ((hauth 1).symm.trans h)).elim
    · exact hend0
    · rw [hqlab] at hr1 ⊢
      exact hr1
  · simp only [show ¬ ((5 : Nat) = 0) by decide, show ¬ ((5 : Nat) = 1) by decide,
      show ¬ ((5 : Nat) = 2) by decide, show ¬ ((5 : Nat) = 3) by decide,
      show ¬ ((5 : Nat) = 4) by decide, show ¬ ((5 + 1 : Nat) = 0) by decide,
      show ¬ ((5 + 1 : Nat) = 1) by decide, show ¬ ((5 + 1 : Nat) = 2) by decide,
      show ¬ ((5 + 1 : Nat) = 3) by decide, show ¬ ((5 + 1 : Nat) = 4) by decide,
      show ¬ ((5 + 1 : Nat) = 5) by decide, ↓reduceIte]
    refine SysStep.deliverBuf (codes := fun k => if k = 0 then swapCode else sendCode)
      (decls := fun _ => probDecl []) (hws := fun _ => plainHw) (n := 2)
      (w := [⟨0, 1, 0, 0, 0, 0, 0, 0⟩]) (u := upd (upd (upd (upd u0 0 v1) 0 v2) 0 v3) 0 v4) 1 r1)
      (buf := [(1, 0, ⟨0, 0, 0⟩)]) (buf' := [])
      (j := 1) (c := 0) (m := ⟨0, 0, 0⟩) (show (1 : Nat) < 2 by decide)
      (List.mem_singleton_self _) rfl ?_ hr1en ?_
    · intro h
      exact (Bool.false_ne_true ((hauth 1).symm.trans h)).elim
    · rw [hqlab] at hr2 ⊢
      exact hr2
  · simp only [show ¬ ((t : Nat) = 0) by omega, show ¬ ((t : Nat) = 1) by omega,
      show ¬ ((t : Nat) = 2) by omega, show ¬ ((t : Nat) = 3) by omega,
      show ¬ ((t : Nat) = 4) by omega, show ¬ ((t : Nat) = 5) by omega,
      show ¬ ((t + 1 : Nat) = 0) by omega, show ¬ ((t + 1 : Nat) = 1) by omega,
      show ¬ ((t + 1 : Nat) = 2) by omega, show ¬ ((t + 1 : Nat) = 3) by omega,
      show ¬ ((t + 1 : Nat) = 4) by omega, show ¬ ((t + 1 : Nat) = 5) by omega, ↓reduceIte]
    exact SysStep.wait

end Gabbro.Core.Ref
