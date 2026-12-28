module

public import Core.Trusted.Proofs.AB.Several.Beside.Grow

/-
  A run of A goes beside an execution of B event by event (`Standing.next`), to its end (`Several.serial`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {g : Ctx → Option (TCtl × Nat)} {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution}
  {k₀ n c : Nat} {R : Root}
  {u : CSys} {run : Run} {ix : List Nat} {L : List Ev} {e : Ev}

/-- The contexts that act have been started. -/
theorem Standing.started (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hc : decl.outside e.ctx = false) :
    u.ref.started e.ctx = true := by
  by_cases h : e.ctx = 0
  · rw [h]; exact H.even.main
  · obtain ⟨s, c₀, d, h1, h2, h3⟩ := S.begun n e he hh h hc
    refine H.even.started s c₀ _ d (Nat.le_of_not_lt fun h4 => ?_) h1 h2
    rcases H.base.cut S.wf he H.le h4 with h5 | ⟨e', h5, h6⟩
    · exact h3 h5
    · cases h2.symm.trans h5
      cases h6

/-- An instruction whose event is `e` (or its tick, where it has no event) is one step of A. -/
theorem Standing.act (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hcx : e.ctx = c)
    (hc : decl.outside c = false) (h0 : u.ref.ended c = false)
    {ins : Instr} {r : Option Step} {l' : Ctl} (hi : code.instr (u.ctl c).pc = some ins)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c)
      ins r l')
    (hr : (r = none ∧ e.idle = true ∧ ¬ e.isAnswer) ∨ ∃ st, r = some st ∧ Does st e ∧ StepFits u.ref st e)
    (hl : ∀ st, r = some st → ¬ Lending st e)
    (ht : x.Ordered (n + 1) → (∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc) → ∀ c',
      threadOf c' (r.toList.map (readStep u.ref L)) ++ threadOf c' [.tick c 0 ins.readsArrival] = threadOf c' [e])
    (ha : x.Ordered (n + 1) → (∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc) → ∀ (u' : CSys) (run' : Run),
      u'.ctl c = l' → u'.ref.ended c = (applyOpt u.ref r).ended c →
      run.countP (·.paceOf c) + 2 ≤ run'.countP (·.paceOf c) → Along x code hw g k₀ (n + 1) u' run' c) :
    ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Worked code decl hw c u u' ∧
      Goes n run run' ix' u.ref e := by
  have hst : u.ref.started c = true := hcx ▸ H.started S he hh (by rw [hcx]; exact hc)
  obtain ⟨u', L', p, q, hp, hq, h1, h2, h3, h4, hR, h5, h6, h7, h8⟩ := H.reached.act H.root hc hst h0 hi hx
  have hps : ∀ st ∈ [p, q], st.Paces ∧ st.ctx = c ∧ st.ofHw = false := fun st h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hp, h1, h3⟩
    · cases List.mem_singleton.mp h
      exact ⟨hq, h2, h4⟩
  obtain ⟨ix', hF, hF'⟩ := H.toFooting.grow S he hh hR h6 (by rw [hcx]; exact hps) hr (fun st h h' => absurd h' (hl st
      h))
    (.inl (by rw [hcx]; exact hc))
  have hO := hF.ordered
  have hne : e ≠ .crash := fun h => by rw [h] at hh; cases hh
  have hC : ∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc := by
    rintro h ev a d rfl
    rcases hr with ⟨-, h8, -⟩ | ⟨st, rfl, h8, -⟩
    · cases h8
    · cases h8 with
      | @access c₀ via ev₀ _ au d₀ _ _ g1 g2 g3 g4 g5 g6 =>
        rw [g4]
        cases g2.symm.trans hcx
        exact H.toFooting.settled S (fun st h => ⟨(hps st h).1, (hps st h).2.1⟩) hR h6 hc
          (g5.symm.trans (S.own _ _ _ _ _ he (by rw [g2]; exact hc)))
          (g6.symm.trans (S.plain _ _ he).2.2.2.1) g1
  have hend : u'.ref.ended = (applyOpt u.ref r).ended := by
    rw [h6]
    exact (paces_keep [p, q] _ fun st h => (hps st h).1).2.2.2
  refine ⟨u', _, _, L', ⟨hF, fun c' hc' => ?_, fun c' hc' => ?_⟩, h8, fun hi' => ?_⟩
  · rw [h7, H.same c' hc', x.eventsTo_succ he, threadOf_append, ht hO hC]
  · by_cases h : c' = c
    · subst h
      refine ha hO hC u' _ (by rw [h5]; exact if_pos rfl) (congrFun hend _) ?_
      rw [List.countP_append, List.countP_append, List.countP_cons_of_pos (hp.of h1),
        List.countP_cons_of_pos (hq.of h2)]
      exact Nat.add_le_add_left (Nat.le_add_left _ _) _
    · refine (H.along c' hc').pass S.wf he (fun ho => h (((S.plain _ _ he).of hne |>.mp ho).1.symm.trans hcx)) ?_ ?_ _
      · rw [h5]; exact if_neg h
      · rw [hend]
        rcases hr with ⟨rfl, -⟩ | ⟨st', rfl, h10, -⟩
        · rfl
        · exact h10.ended _ fun shp h11 => h (by rw [← hcx, h11]; rfl)
  · rcases hr with ⟨-, h, -⟩ | ⟨st, rfl, h⟩
    · rw [hi'] at h; cases h
    · exact ⟨st, [p, q], rfl, hF' st rfl, h⟩

/-- An event of another context is in no thread of `c`. -/
theorem threadOf_other (h : ¬ e.Of c) : threadOf c [e] = [] := by
  refine threadOf_nil (.inl ?_)
  cases h1 : e.inThread c with
  | false => rfl
  | true => exact absurd ((Ev.inThread_iff.mp h1).2.elim (fun h => .inr (.inl h)) (·.elim (fun h => .inr (.inr h))
      .inl)) h

/-- What an outside party does is one step of A, or none where it only flushes its translations. -/
theorem Standing.env (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hc : decl.outside e.ctx = true) :
    ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Comes code decl hw u u' ∧
      Goes n run run' ix' u.ref e := by
  have hP := S.plain _ _ he
  have other : ∀ c, decl.outside c = false → e.ctx ≠ c := fun c h h1 => by rw [h1, h] at hc; cases hc
  have none : ∀ c, decl.outside c = false → ¬ e.Of c := fun c h h1 =>
    other c h ((hP.of fun h => by rw [h] at hh; cases hh).mp h1).1
  cases hi : e.idle with
  | true =>
    exact ⟨u, run, ix, L, H.idle S he hi (fun c h => threadOf_other (none c h)) fun c h h1 => absurd h (none c h1),
      .inl rfl, fun h => by rw [hi] at h; cases h⟩
  | false =>
    obtain ⟨st, h1, h2, h3, h4⟩ := H.beyond.answer S.plain S.wf S.rt H.base H.le H.even H.neat he H.revoked
      (S.pages _ hc).1 S.pool (H.reached.word H.root (fun _ _ => H.track.tracked) (H.reached.fits H.root S.safe))
          hc hi (S.foreign _ _ he hh hc hi)
    obtain ⟨u', hR, h5, h6, hC⟩ := H.reached.env H.root h4 h1
    obtain ⟨ix', hF, hF'⟩ := H.toFooting.grow S he hh (r := some st) (ps := []) hR h6 none_mem (.inr ⟨st, rfl, h2, h3⟩)
      (fun _ _ _ => hc) (.inr fun st' h => by cases h; exact ⟨h4, h1⟩)
    refine ⟨u', _, _, _, ⟨hF, fun c hc' => ?_, fun c hc' => ?_⟩, hC, fun _ => ⟨st, [], rfl, hF' _ rfl, h2, h3⟩⟩
    · have h7 : threadOf c [readStep u.ref L st] = [] := by
        refine threadOf_other fun h => other c hc' (h2.ctx.1.symm.trans ?_)
        cases st with
        | access => exact h1.2.2.2.1.symm.trans (h.elim And.left (·.elim nofun nofun))
        | alloc | share => exact h.elim And.left (·.elim nofun nofun)
        | recv => cases h2; cases hi
        | _ => exact h4.elim
      rw [threadOf_append, h7, H.same c hc', x.eventsTo_succ he, threadOf_append, threadOf_other (none c hc')]
    · refine (H.along c hc').pass S.wf he (none c hc') (by rw [h5]) ?_ _
      rw [h6]
      exact h2.ended _ fun shp h => other c hc' (by rw [h]; rfl)

/-- No event of a context is a crash. -/
theorem Several.calm (S : Several code decl hw dom x) (he : x.event n = some e) (hh : e.ofHw = false) (k : Nat)
    (h1 : n ≤ k)
    (h2 : k < n + 1) : x.log[k]? ≠ some .crash := by
  rw [x.log_get S.wf, Nat.le_antisymm (Nat.le_of_lt_succ h2) h1, he]
  rintro ⟨⟩
  cases hh

/-- An answer reaches a context of the program. -/
theorem Standing.hear (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    {m : Message}
    (he : x.event n = some (.recv c m)) (hc : decl.outside c = false) (hm : n < x.goal (g c)) :
    ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Comes code decl hw u u' ∧
      Goes n run run' ix' u.ref (.recv c m) := by
  obtain ⟨g1, g2, g3⟩ := S.heeds _ _ _ he hc
  obtain ⟨u', hR, h5, h6, hC⟩ := H.reached.env H.root (st := .recv c ⟨m.qid, m.label, m.payload⟩) trivial
    ⟨H.started S he rfl hc, g1, g2, fun h => absurd g3 h⟩
  obtain ⟨ix', hF, -⟩ := H.toFooting.grow S he rfl (r := some _) (ps := []) hR h6 none_mem
    (.inr ⟨_, rfl, .recv c ⟨m.qid, m.label, m.payload⟩, trivial⟩)
    (by rintro _ ⟨⟩ ⟨_, _, _, _, _, h, -⟩; cases h) (.inl hc)
  refine ⟨u', _, _, _, ⟨hF, fun c' hc' => ?_, fun c' hc' => ?_⟩, hC, nofun⟩
  · rw [threadOf_append, H.same c' hc', x.eventsTo_succ he, threadOf_append]
    exact congrArg (threadOf c' (x.eventsTo n) ++ threadOf c' [·]) (show Ev.recv c _ = Ev.recv c m from rfl)
  · by_cases h : c' = c
    · subst h
      obtain ⟨s, as, evs, h1, h2, h3, h4, h7⟩ := H.along _ hc (Nat.le_of_lt hm)
      obtain ⟨rest, rfl, hl⟩ := h1.head hm he (.inl ⟨rfl, rfl⟩)
      refine fun _ => ⟨s, as ++ [(n, .recv c' m)], rest, hl, fun p hp => ?_, ?_, ?_,
        h7.pass (not_toils he rfl nofun) _⟩
      · rcases List.mem_append.mp hp with hp | hp
        · exact h2 p hp
        · cases List.mem_singleton.mp hp
          exact ⟨he, m, rfl⟩
      · rw [List.append_assoc]
        exact h3
      · exact h4.pass S.wf (fun h => by cases he.symm.trans h) (by rw [h5]) (by rw [h6]; rfl)
    · exact (H.along c' hc').pass S.wf he (fun ho => h (((S.plain _ _ he).of nofun |>.mp ho).1.symm)) (by rw [h5])
        (by rw [h6]; rfl) _

/-- The event is the tick of an instruction without an event of its own. -/
theorem Standing.ran (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hna : ¬ e.isAnswer) (hcx : e.ctx = c)
    (hc : decl.outside c = false) {t t₁ v : TCtl} {ins : Instr} {p : Pending} {s' : ThreadStage}
    {rest : List (Nat × Ev)} (hA : Abeam x n u c (.run t)) (hQ : Paced x c k₀ n run (.run t))
    (h5 : code.instr t.pc = some ins)
    (h6 : Silent x hw.hash c n (t.atJoin code.joinAt) ins v) (h7 : t₁ = { v with owed := some p })
    (h9 : p.ticked = false) (h10 : p.ins = ins) (h3 : ThreadGo x code hw c n (.run t₁) e s')
    (h4 : Walks x code hw c ((g c).map Prod.fst) s' rest) (hl' : Until x c (n + 1) (x.goal (g c)) rest) :
    ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Worked code decl hw c u u' ∧
      Goes n run run' ix' u.ref e := by
  have hP := S.plain _ _ he
  have hi := S.threaded _ _ h5
  have C := hA.2.1.atJoin code
  have h8 : t₁.owed = some p := by rw [h7]
  obtain ⟨l', g1, g2⟩ := alike_silent (s := u.ref) S.wf he hcx hh (H.answered c hc) C hi
    H.even.shape (H.hands.held c hc) h6
  cases h3 with
  | answer => exact (hna ⟨_, _, rfl⟩).elim
  | crash => cases hh
  | crashWarm | resetDev | glitch | glitchPc | undSet => exact hP.elim
  | emit _ _ _ _ _ h | spec _ _ _ _ _ _ _ h | stop _ _ h => rw [h8] at h; cases h
  | touch _ q h h' => rw [h8] at h; cases h; rw [h9] at h'; cases h'
  | tick _ q h h' =>
    rw [h8] at h
    cases h
    refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h5) (g1 _ _) (.inl ⟨rfl, rfl, hna⟩)
      (fun _ h => (by cases h)) (fun _ _ c => ?_) fun _ _ u' run' h11 h12 h13 _ =>
          ⟨_, [], rest, hl', none_mem, h4, ⟨h12.trans hA.1, ?_, ?_⟩, hQ.act h13⟩
    · exact threadOf_untimed (by rw [h10]; rfl)
    · rw [h11, h7]
      exact (g2.mono (Nat.le_succ n) (S.calm he hh)).owed_irrel _
    · intro q h h'
      cases h
      cases h'

/-- An instruction with an event of its own. -/
theorem Standing.emits (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hcx : e.ctx = c) (hc : decl.outside c = false) {t t' : TCtl}
    {ins : Instr} {dur : Instr → Nat} {o : Option Pending} {rest : List (Nat × Ev)} (hA : Abeam x n u c (.run t))
    (hQ : Paced x c k₀ n run (.run t)) (h4 : code.instr t.pc = some ins)
    (h5 : Emits x hw dur c n (t.atJoin code.joinAt) ins e t')
    (ho : ∀ p, o = some p → p.ins = ins) (h2 : Walks x code hw c ((g c).map Prod.fst) (.run { t' with owed := o }) rest)
    (hl' : Until x c (n + 1) (x.goal (g c)) rest) :
    ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Worked code decl hw c u u' ∧
      Goes n run run' ix' u.ref e := by
  have C := hA.2.1.atJoin code
  have hi := S.threaded _ _ h4
  have hq := hi.quiet (fun k i => ⟨fun h => (by subst h; cases h5), fun h => (by subst h; cases h5)⟩)
  obtain ⟨st, l', g1, g2, g3, g4, g5⟩ := alike_emits S.plain S.wf S.rt S.zero S.pool H.even H.neat he C hi h5
    (fun m r h => H.even.locks.turn S.wf S.rt H.up (fun _ hi => H.base.cut S.wf he H.le hi) (by rw [he, h]))
    (fun m h => H.even.locks.idle S.wf S.rt H.up (by rw [he, h]))
    (fun c' h => by
      obtain ⟨i, shp, h7 | ⟨_, _, _, h7⟩, h8, h9⟩ := S.rt.joinEnded n _ c' (by rw [he, h])
      · refine H.even.ended i c' shp (Nat.le_of_not_lt fun h10 => ?_) h8 h7
        rcases H.base.cut S.wf he H.le h10 with ⟨k, h11, h12, h13⟩ | ⟨e', h11, h12⟩
        · exact h11.elim (h9 k (S.wf.hbForward _ _ h12) (S.wf.hbForward _ _ h13)).1
            (h9 k (S.wf.hbForward _ _ h12) (S.wf.hbForward _ _ h13)).2
        · cases h7.symm.trans h11
          cases h12
      · exact (S.plain _ _ h7).elim)
    (fun o h => (H.neat.owner S.plain S.wf h).trans (H.even.dom c).1.symm) (u.cost hw c ins)
        (u.ref.clockTicks hw.isolated c)
  -- the race freedom of A orders the writes of the word before the load
  have back : x.Ordered (n + 1) → (∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc) →
      e.Returns fun m _ w => w = u.ref.word m := by
    intro hO hC h ev a d h7 h8
    subst h7
    have h9 := S.own _ _ _ _ _ he (by rw [show ev.ctx = c from hcx]; exact hc)
    exact H.even.words.read S.rt S.wf S.plain hO S.dur he h9
      (hC _ _ _ _ rfl) h8 (g4 _ _ _ _ rfl h8)
  refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h4) g1 (.inr ⟨_, rfl, g2, g3⟩)
    (by rintro _ ⟨⟩ ⟨_, _, _, _, _, rfl, rfl⟩; cases g1; cases h5)
    (fun hO hC c => (threadOf_quiet hq _ _ _).trans (threadOf_untimed ((g5 (back hO hC)).2 L)))
    fun hO hC u' run' h7 h8 h9 _ => ⟨_, [], rest, hl', none_mem, h2, ⟨?_, ?_, ?_⟩, hQ.act h9⟩
  · rw [h8]
    refine (g2.ended _ fun shp h => ?_).trans hA.1
    subst h
    cases h5
  · rw [h7]
    exact ((g5 (back hO hC)).1.mono (Nat.le_succ n) (S.calm he hh)).owed_irrel _
  · intro p h _
    rw [ho p h]
    exact hq

/-- One event of a context or an outside party. -/
theorem Standing.next (S : Several code decl hw dom x) (H : Standing code decl hw dom x g k₀ n R u run ix L)
    (hm : ∀ c, n < x.goal (g c)) (he : x.event n = some e) (hh : e.ofHw = false) :
    ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Comes code decl hw u u' ∧
      Goes n run run' ix' u.ref e := by
  have hP := S.plain _ _ he
  have hne : e ≠ .crash := fun h => by rw [h] at hh; cases hh
  cases hc : decl.outside e.ctx with
  | true => exact H.env S he hh hc
  | false =>
    obtain ⟨c, hcx⟩ : ∃ c, e.ctx = c := ⟨_, rfl⟩
    rw [hcx] at hc
    by_cases hna : e.isAnswer
    · obtain ⟨c', m, rfl⟩ := hna
      cases hcx
      exact H.hear S he hc (hm _)
    obtain ⟨s, as, evs, hl, has, hs, hA, hQ⟩ := H.along _ hc (Nat.le_of_lt (hm c))
    obtain ⟨rest, rfl, hl'⟩ := hl.head (hm c) he (.inl ⟨hcx, hh⟩)
    -- an event that is only time, which leaves the control as it is
    have rest_ : ∀ s', Walks x code hw c ((g c).map Prod.fst) s' rest → Abeam x n u c s' → Paced x c k₀ (n + 1) run s' →
        e.idle = true → (∀ c, threadOf c [e] = []) →
          ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Comes code decl hw u u' ∧
            Goes n run run' ix' u.ref e :=
      fun s' h1 h2 hP' h3 h4 => ⟨u, run, ix, L, H.idle S he h3 (fun c _ => h4 c) fun c' h _ => by
        cases hcx.symm.trans ((hP.of hne).mp h).1
        exact fun _ => ⟨s', [], rest, hl', none_mem, h1, h2.pass S.wf (fun h => hne (Option.some.inj (he.symm.trans h)))
            rfl rfl, hP'⟩, .inl rfl, fun h => by rw [h3] at h; cases h⟩
    have worked : (∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧
        Worked code decl hw c u u' ∧ Goes n run run' ix' u.ref e) →
          ∃ u' run' ix' L', Standing code decl hw dom x g k₀ (n + 1) R u' run' ix' L' ∧ Comes code decl hw u u' ∧
            Goes n run run' ix' u.ref e := fun ⟨_, _, _, _, h1, h2, h3⟩ => ⟨_, _, _, _, h1, h2.comes, h3⟩
    rcases hs.strip hna (fun p hp => ⟨c, (has p hp).2⟩) with
      ⟨s', h1, h2⟩ | ⟨t, t₁, a₁, a₂, s', rfl, h1, h2, h3, h4⟩
    · cases h1.go hne with
      | answer => exact (hna ⟨_, _, rfl⟩).elim
      | crash => cases hh
      | crashWarm | resetDev | glitch | glitchPc | undSet => exact hP.elim
      | tick t p h3 h4 =>
        have hq := hA.2.2 p h3 h4
        exact rest_ _ h2 ⟨hA.1, hA.2.1.owed_irrel _, fun q h h' => by cases h; cases h'⟩
          (hQ.paid (by rw [h3, dueEvents, dueEvents, h4]; exact Nat.le_refl 2)) rfl fun c =>
          threadOf_nil (.inr (by rw [hq]; rfl))
      | touch t p h3 h4 =>
        exact rest_ _ h2 ⟨hA.1, hA.2.1.owed_irrel _, fun _ h => (by cases h)⟩
          (hQ.paid (by rw [h3, dueEvents, dueEvents, h4]; exact Nat.le_refl 1)) rfl fun c => threadOf_nil (.inl rfl)
      | spec =>
        exact rest_ _ h2 hA (List.append_nil run ▸ hQ.pass (not_toils he rfl nofun) []) rfl
          fun c => threadOf_nil (.inl rfl)
      | overTick => exact rest_ _ h2 trivial trivial rfl fun c => threadOf_nil (.inr rfl)
      | overTouch => exact rest_ _ h2 trivial trivial rfl fun c => threadOf_nil (.inl rfl)
      | stop t dm h3 h4 h5 =>
        have C := hA.2.1.atJoin code
        refine worked (H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h4) .stop (.inr ⟨_, rfl, ?_, trivial⟩)
          (by rintro _ ⟨⟩ ⟨_, _, _, _, _, h, -⟩; cases h) (fun _ _ c => ?_) fun _ _ u' _ _ _ _ _ => ⟨_, [], rest, hl',
              none_mem, h2, trivial, trivial⟩)
        · rw [C.ctlLab]; exact .endCtx _ _
        · rw [threadOf_quiet rfl, C.ctlLab]; rfl
      | emit t t' ins _ dm h3 h4 h5 h6 =>
        exact worked (H.emits S he hh hcx hc hA hQ h4 h5 (fun p h => by cases h; rfl) h2 hl')
    · obtain ⟨-, ins, v, dm, h5, h6, -, h7⟩ := h2
      refine worked (H.ran S he hh hna hcx hc hA hQ h5 ?_ h7 rfl rfl (h3.go hne) h4 hl')
      -- an instruction that reads what arrived runs with no answer before its tick
      cases a₂ with
      | nil => exact h6
      | cons p a₂ =>
        refine h6.move (fun h => ?_) n
        obtain ⟨h8, m, h9⟩ := has p (by rw [h1]; exact List.mem_append_right _ List.mem_cons_self)
        exact h m (h8.trans (congrArg some h9))

/-- A runs beside the execution from its last start on, and its first start is the given one. -/
theorem Several.beside (S : Several code decl hw dom x) {R₀ : Root}
    (hs : Standing code decl hw dom x g 0 0 R₀ R₀.sys [] [] []) :
    ∀ n, n ≤ x.size → (∀ c, n ≤ x.goal (g c)) → ∃ k R u run ix L,
      Standing code decl hw dom x g k n R u run ix L ∧ R.ctl = R₀.ctl
  | 0, _, _ => ⟨_, _, _, _, _, _, hs, rfl⟩
  | n + 1, h, hm => by
    obtain ⟨k, R, u, run, ix, L, H, hR⟩ := S.beside hs n (Nat.le_of_succ_le h) fun c => Nat.le_of_succ_le (hm c)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((S.wf.domain n).mpr h)
    rcases S.doing _ _ he with ⟨h1, h2⟩ | rfl | hh
    · have h3 : ∀ c, ¬ e.Of c := by
        rintro c (⟨-, h⟩ | rfl | rfl)
        · rw [h2] at h; cases h
        all_goals cases h1
      exact ⟨k, R, u, run, ix, L, H.idle S he h1 (fun c _ => threadOf_other (h3 c)) (fun c h => absurd h (h3 c)), hR⟩
    · obtain ⟨R', H', h1⟩ := H.crash S hm he
      exact ⟨_, R', _, _, _, _, H', h1.trans hR⟩
    · obtain ⟨_, _, _, _, H', -⟩ := H.next S hm he hh
      exact ⟨k, R, _, _, _, _, H', hR⟩

end Gabbro.Core.Axiomatic
