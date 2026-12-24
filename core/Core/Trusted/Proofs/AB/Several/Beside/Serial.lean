module

public import Core.Trusted.Proofs.AB.Several.Beside.Grow

/-
  A run of A goes beside an execution of B event by event (`Standing.next`), to its end (`Several.serial`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {x : Execution} {n c : Nat} {u : CSys}
  {run : Run} {ix : List Nat} {L : List Ev} {e : Ev}

/-- The contexts that act have been started. -/
theorem Standing.started (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hc : decl.outside e.ctx = false) :
    u.ref.started e.ctx = true := by
  by_cases h : e.ctx = 0
  · rw [h]; exact H.even.main
  · obtain ⟨s, c₀, d, h1, h2⟩ := S.begun n e he hh h hc
    exact H.even.started s c₀ _ d h1 h2

/-- An instruction whose event is `e` (or its tick, where it has no event) is one step of A. -/
theorem Standing.act (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hcx : e.ctx = c)
    (hc : decl.outside c = false) (h0 : u.ref.ended c = false)
    {ins : Instr} {r : Option Step} {l' : Ctl} (hi : code.instr (u.ctl c).pc = some ins)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c)
      ins r l')
    (hr : (r = none ∧ e.idle = true) ∨ ∃ st, r = some st ∧ Does st e ∧ StepFits u.ref st e)
    (hl : ∀ st, r = some st → ¬ Lending st e)
    (ht : x.Ordered (n + 1) → (∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc) → ∀ c',
      threadOf c' (r.toList.map (readStep u.ref L)) ++ threadOf c' [.tick c 0 ins.readsArrival] = threadOf c' [e])
    (ha : x.Ordered (n + 1) → (∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc) → ∀ u' : CSys, u'.ctl c = l' →
      u'.ref.ended c = (applyOpt u.ref r).ended c → Along x code hw (n + 1) u' c) :
    ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' := by
  have hst : u.ref.started c = true := hcx ▸ H.started S he hh (by rw [hcx]; exact hc)
  obtain ⟨u', L', p, q, hp, hq, h1, h2, h3, h4, hR, h5, h6, h7⟩ := H.reached.act hc hst h0 hi hx
  have hps : ∀ st ∈ [p, q], st.Paces ∧ st.ctx = c ∧ st.ofHw = false := fun st h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hp, h1, h3⟩
    · cases List.mem_singleton.mp h
      exact ⟨hq, h2, h4⟩
  obtain ⟨hO, ix', hF⟩ := H.toFooting.grow S he hh hR h6 (by rw [hcx]; exact hps) hr (fun st h h' => absurd h' (hl st
      h))
    (.inl (by rw [hcx]; exact hc))
  have hC : ∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc := by
    rintro h ev a d rfl
    rcases hr with ⟨-, h8⟩ | ⟨st, rfl, h8, -⟩
    · cases h8
    · cases h8 with
      | @access c₀ via ev₀ _ au d₀ _ _ _ g1 g2 g3 g4 g5 g6 =>
        rw [g4]
        cases g2.symm.trans hcx
        exact H.toFooting.calm S (fun st h => ⟨(hps st h).1, (hps st h).2.1⟩) hR h6 hc
          (g5.symm.trans (S.own _ _ _ _ _ he (by rw [g2]; exact hc)))
          (g6.symm.trans (S.plain _ _ he).2.2.2.1) g1
  have hend : u'.ref.ended = (applyOpt u.ref r).ended := by
    rw [h6]
    exact (paces_keep [p, q] _ fun st h => (hps st h).1).2.2.2
  refine ⟨u', _, _, L', hF, fun c' hc' => ?_, fun c' hc' => ?_⟩
  · rw [h7, H.same c' hc', x.eventsTo_succ he, threadOf_append, ht hO hC]
  · by_cases h : c' = c
    · subst h
      exact ha hO hC u' (by rw [h5]; exact if_pos rfl) (congrFun hend _)
    · refine (H.along c' hc').pass S.wf he (fun ho => h (((S.plain _ _ he).of.mp ho).1.symm.trans hcx)) ?_ ?_
      · rw [h5]; exact if_neg h
      · rw [hend]
        rcases hr with ⟨rfl, -⟩ | ⟨st', rfl, h10, -⟩
        · rfl
        · exact h10.ended _ fun shp h11 => h (by rw [← hcx, h11]; rfl)

/-- An event of another context is in no thread of `c`. -/
theorem threadOf_other (h : ¬ e.Of c) : threadOf c [e] = [] := by
  refine threadOf_nil (.inl ?_)
  cases h1 : e.inThread c with
  | false => rfl
  | true => exact absurd ((Ev.inThread_iff.mp h1).2.elim (fun h => .inr (.inl h)) (·.elim (fun h => .inr (.inr h))
      .inl)) h

/-- What an outside party does is one step of A, or none where it only flushes its translations. -/
theorem Standing.env (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hc : decl.outside e.ctx = true) :
    ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' := by
  have hP := S.plain _ _ he
  have other : ∀ c, decl.outside c = false → e.ctx ≠ c := fun c h h1 => by rw [h1, h] at hc; cases hc
  have none : ∀ c, decl.outside c = false → ¬ e.Of c := fun c h h1 => other c h (hP.of.mp h1).1
  cases hi : e.idle with
  | true =>
    exact ⟨u, run, ix, L, H.idle S he hi (fun c h => threadOf_other (none c h)) fun c h h1 => absurd h (none c h1)⟩
  | false =>
    have hv : u.ref.revoked = [] := by
      have h16 := revoked_none (dom := dom) (fun _ _ => H.track.tracked) run.length (Nat.le_refl _)
      rw [Before, List.take_length] at h16
      rw [H.reached.ref]
      exact h16
    obtain ⟨st, h1, h2, h3, h4⟩ := H.beyond.answer S.plain S.wf S.rt H.even H.neat he hv (S.pages _ hc).1
      (H.reached.word (fun _ _ => H.track.tracked) (H.reached.fits S.safe)) hc hi (S.foreign _ _ he hh hc)
    obtain ⟨u', hR, h5, h6⟩ := H.reached.env h4 h1
    obtain ⟨-, ix', hF⟩ := H.toFooting.grow S he hh (r := some st) (ps := []) hR h6 nofun (.inr ⟨st, rfl, h2, h3⟩)
      (fun _ _ _ => hc) (.inr fun st' h => by cases h; exact ⟨h4, h1⟩)
    refine ⟨u', _, _, _, hF, fun c hc' => ?_, fun c hc' => ?_⟩
    · have h7 : threadOf c [readStep u.ref L st] = [] := by
        refine threadOf_other fun h => other c hc' (h2.ctx.1.symm.trans ?_)
        cases st with
        | access => exact h1.2.2.2.1.symm.trans (h.elim And.left (·.elim nofun nofun))
        | alloc | share => exact h.elim And.left (·.elim nofun nofun)
        | _ => exact h4.elim
      rw [threadOf_append, h7, H.same c hc', x.eventsTo_succ he, threadOf_append, threadOf_other (none c hc')]
    · refine (H.along c hc').pass S.wf he (none c hc') (by rw [h5]) ?_
      rw [h6]
      exact h2.ended _ fun shp h => other c hc' (by rw [h]; rfl)

/-- The event is the tick of an instruction without an event of its own. -/
theorem Standing.ran (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) (hh : e.ofHw = false) (hcx : e.ctx = c) (hc : decl.outside c = false) {t t₁ : TCtl}
    {s' : ThreadStage} {rest : List (Nat × Ev)} (hA : Abeam u c (.run t)) (h2 : ThreadRan x code hw c n t t₁)
    (h3 : ThreadGo x code hw c n (.run t₁) e s') (h4 : ThreadSteps x code hw c s' rest) (hl' : Left x c (n + 1) rest) :
    ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' := by
  have hP := S.plain _ _ he
  obtain ⟨ho, ins, v, dm, h5, h6, -, h7⟩ := h2
  have hi := S.threaded _ _ h5
  have C := hA.2.1.atJoin code
  have ht : ∃ p : Pending, t₁.owed = some p ∧ p.ticked = false ∧ p.ins = ins := by rw [h7]; exact ⟨_, rfl, rfl, rfl⟩
  obtain ⟨p, h8, h9, h10⟩ := ht
  obtain ⟨l', g1, g2⟩ := alike_silent (s := u.ref) C hi H.even.shape (H.hands.held c hc) h6
  cases h3 with
  | answer | crash | crashWarm | resetDev | glitch | glitchPc | undSet => exact hP.elim
  | emit _ _ _ _ _ h | spec _ _ _ _ _ _ _ h | stop _ _ h => rw [h8] at h; cases h
  | touch _ q h h' => rw [h8] at h; cases h; rw [h9] at h'; cases h'
  | tick _ q h h' =>
    rw [h8] at h
    cases h
    refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h5) (g1 _ _) (.inl ⟨rfl, rfl⟩) nofun (fun _ _ c =>
        ?_)
      fun _ _ u' h11 h12 => ⟨_, rest, hl', h4, h12.trans hA.1, ?_, ?_⟩
    · exact threadOf_untimed (by rw [h10]; rfl)
    · rw [h11, h7]; exact g2.owed_irrel _
    · intro q h h'
      cases h
      cases h'

/-- One event of the execution. -/
theorem Standing.next (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) : ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' := by
  have hP := S.plain _ _ he
  rcases S.doing _ _ he with ⟨cell, w, rfl⟩ | hh
  · exact ⟨u, run, ix, L, H.idle S he rfl (fun _ _ => threadOf_nil (.inl rfl)) fun c h => by cases (hP.of.mp h).2⟩
  cases hc : decl.outside e.ctx with
  | true => exact H.env S he hh hc
  | false =>
    obtain ⟨c, hcx⟩ : ∃ c, e.ctx = c := ⟨_, rfl⟩
    rw [hcx] at hc
    obtain ⟨s, evs, hl, hs, hA⟩ := H.along _ hc
    obtain ⟨rest, rfl⟩ := hl.head he (.inl ⟨hcx, hh⟩)
    have hl' := (hl.drop S.wf (l := [])).2.2
    -- an event that is only time, which leaves the control as it is
    have rest_ : ∀ s', ThreadSteps x code hw c s' rest → Abeam u c s' → e.idle = true →
        (∀ c, threadOf c [e] = []) → ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' :=
      fun s' h1 h2 h3 h4 => ⟨u, run, ix, L, H.idle S he h3 (fun c _ => h4 c) fun c' h _ => by
        cases hcx.symm.trans (hP.of.mp h).1
        exact ⟨s', rest, hl', h1, h2⟩⟩
    rcases hs.strip (as := []) (fun ⟨_, _, h⟩ => by rw [h] at hP; exact hP) nofun with
      ⟨s', h1, h2⟩ | ⟨t, t₁, a₁, a₂, s', rfl, h1, h2, -, h3, h4⟩
    · cases h1 with
      | answer | crash | crashWarm | resetDev | glitch | glitchPc | undSet => exact hP.elim
      | tick t p h3 h4 =>
        have hq := hA.2.2 p h3 h4
        exact rest_ _ h2 ⟨hA.1, hA.2.1.owed_irrel _, fun q h h' => by cases h; cases h'⟩ rfl fun c =>
          threadOf_nil (.inr (by rw [hq]; rfl))
      | touch t p h3 h4 =>
        exact rest_ _ h2 ⟨hA.1, hA.2.1.owed_irrel _, nofun⟩ rfl fun c => threadOf_nil (.inl rfl)
      | spec => exact rest_ _ h2 hA rfl fun c => threadOf_nil (.inl rfl)
      | overTick => exact rest_ _ h2 trivial rfl fun c => threadOf_nil (.inr rfl)
      | overTouch => exact rest_ _ h2 trivial rfl fun c => threadOf_nil (.inl rfl)
      | stop t dm h3 h4 h5 =>
        have C := hA.2.1.atJoin code
        refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h4) .stop (.inr ⟨_, rfl, ?_, trivial⟩)
          (by rintro _ ⟨⟩ ⟨_, _, _, _, _, h, -⟩; cases h) (fun _ _ c => ?_) fun _ _ u' _ _ => ⟨_, rest, hl', h2,
              trivial⟩
        · rw [C.ctlLab]; exact .endCtx _ _
        · rw [threadOf_quiet rfl, C.ctlLab]; rfl
      | emit t t' ins _ dm h3 h4 h5 h6 =>
        have C := hA.2.1.atJoin code
        have hi := S.threaded _ _ h4
        have hq := hi.quiet (by rintro k i rfl; cases h5)
        obtain ⟨st, l', g1, g2, g3, g4, g5⟩ := alike_emits S.plain S.wf S.rt S.zero H.even H.neat he C hi h5
          (fun m r h => H.even.locks.turn S.wf S.rt S.up (by rw [he, h]))
          (fun m h => H.even.locks.idle S.wf S.rt S.up (by rw [he, h]))
          (fun c' h => by
            obtain ⟨i, shp, h7 | ⟨_, _, _, h7⟩, h8, -⟩ := S.rt.joinEnded n _ c' (by rw [he, h])
            · exact H.even.ended i c' shp h8 h7
            · exact (S.plain _ _ h7).elim)
          (fun o h => (H.neat.owner S.plain S.wf he hh (by rw [hcx]; exact h)).trans
            (by rw [hcx]; exact (H.even.dom c).symm)) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c)
        -- the race freedom of A orders the writes of the word before the load
        have back : x.Ordered (n + 1) → (∀ h ev a d, e = .access h ev a d → x.Settled n ev.loc) →
            e.Returns fun m _ w => w = u.ref.word m := by
          intro hO hC h ev a d h7 h8
          subst h7
          have h9 := S.own _ _ _ _ _ he (by rw [show ev.ctx = c from hcx]; exact hc)
          exact H.even.words.read S.rt S.up S.plain hO S.dur he h9
            (hC _ _ _ _ rfl) h8 (g4 _ _ _ _ rfl h8)
        refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h4) g1 (.inr ⟨_, rfl, g2, g3⟩)
          (by rintro _ ⟨⟩ ⟨_, _, _, _, _, rfl, rfl⟩; cases g1; cases h5)
          (fun hO hC c => (threadOf_quiet hq _ _ _).trans (threadOf_untimed ((g5 (back hO hC)).2 L)))
          fun hO hC u' h7 h8 => ⟨_, rest, hl', h2, ?_, ?_, ?_⟩
        · rw [h8]
          refine (g2.ended _ fun shp h => ?_).trans hA.1
          subst h
          cases h5
        · rw [h7]; exact (g5 (back hO hC)).1.owed_irrel _
        · intro p h _
          cases h
          exact hq
    · cases (List.append_eq_nil_iff.mp h1.symm).2
      exact H.ran S he hh hcx hc hA h2 h3 h4 hl'

/-- A runs beside the whole execution. -/
theorem Several.beside (S : Several code decl hw dom x)
    (hs : Standing code decl hw dom x 0 (codeInit code dom none) [] [] []) :
    ∀ n, n ≤ x.size → ∃ u run ix L, Standing code decl hw dom x n u run ix L
  | 0, _ => ⟨_, _, _, _, hs⟩
  | n + 1, h => by
    obtain ⟨u, run, ix, L, H⟩ := S.beside hs n (Nat.le_of_succ_le h)
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((S.wf.domain n).mpr h)
    exact H.next S he

end Gabbro.Core.Axiomatic
