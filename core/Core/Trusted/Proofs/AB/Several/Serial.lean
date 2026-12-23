module

public import Core.Trusted.Proofs.AB.Several.Stand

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
    (ht : x.Ordered (n + 1) → ∀ c', threadOf c' (r.toList.map (readStep u.ref L)) = threadOf c' [e])
    (ha : x.Ordered (n + 1) → ∀ u' : CSys, u'.ctl c = l' → u'.ref.ended c = (applyOpt u.ref r).ended c →
      Along x code hw (n + 1) u' c) :
    ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' := by
  have hst : u.ref.started c = true := hcx ▸ H.started S he hh (by rw [hcx]; exact hc)
  obtain ⟨u', L', p, q, hp, hq, h1, h2, h3, h4, hR, h5, h6, h7⟩ := H.reached.act hc hst h0 hi
    (S.threaded _ _ hi).quiet hx
  have hT := H.track.append he hh (rs := r.toList ++ [p, q]) (by
      intro st hst
      rcases List.mem_append.mp hst with h | h
      · rcases hr with ⟨rfl, -⟩ | ⟨st', rfl, h8, -⟩
        · cases h
        · cases List.mem_singleton.mp h
          exact ⟨h8.ctx.1, h8.ctx.2.1, .inl h8⟩
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨h1.trans hcx.symm, h3, .inr hp⟩
        · cases List.mem_singleton.mp h
          exact ⟨h2.trans hcx.symm, h4, .inr hq⟩) (by
      intro h
      rcases hr with ⟨-, h8⟩ | ⟨st', rfl, h8, -⟩
      · rw [h] at h8; cases h8
      · exact ⟨st', List.mem_append_left _ List.mem_cons_self, h8⟩)
  obtain ⟨es, h8, h8', h9⟩ := hR.by_
  have hS := S.safe es u' h8 h8'
  rw [← h9] at hS
  -- the step is safe where A stands, so B's record of the cells stays neat
  have hN : Neat x (n + 1) := by
    rcases hr with ⟨-, h10⟩ | ⟨st', rfl, h10, h11⟩
    · exact H.neat.idle he h10
    · rw [show (some st').toList = [st'] from rfl] at hS
      have h12 : (run ++ ([st'] ++ [p, q]))[run.length]? = some st' := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have h13 : (State.empty dom none).after ((run ++ ([st'] ++ [p, q])).take run.length) = u.ref := by
        rw [List.take_left]
        exact H.reached.ref.symm
      have h14 := hS.1 _ _ h12
      have h15 := hS.2 _ _ h12
      rw [h13] at h14 h15
      refine H.even.neat S.plain H.neat he h10 h11 ?_ h14 h15
      have h16 := revoked_none (dom := dom) (fun _ _ => H.track.tracked) run.length (Nat.le_refl _)
      rw [Before, List.take_length] at h16
      rw [H.reached.ref]
      exact h16
  have hO := hT.orders S.wf S.handoff hN S.plain hS.1 (by rw [h9]; exact S.free es u' h8 h8')
  have hE : Even x (n + 1) (applyOpt u.ref r) := by
    rcases hr with ⟨rfl, h10⟩ | ⟨st', rfl, h10, h11⟩
    · exact H.even.idle he h10
    · exact H.even.does he (S.plain _ _ he) h10 h11
  have hend : u'.ref.ended = (applyOpt u.ref r).ended := by
    rw [h6]
    cases p <;> first | exact hp.elim | (cases q <;> first | exact hq.elim | rfl)
  refine ⟨u', _, _, L', hR, hT, by rw [h6]; exact (hE.pace hp).pace hq, hN, fun c' hc' => ?_, fun c' hc' => ?_⟩
  · rw [h7, H.same c' hc', x.eventsTo_succ he, threadOf_append, ht hO]
  · by_cases h : c' = c
    · subst h
      exact ha hO u' (by rw [h5]; exact if_pos rfl) (congrFun hend _)
    · refine (H.along c' hc').pass S.wf he (fun ho => h (((S.plain _ _ he).of.mp ho).1.symm.trans hcx)) ?_ ?_
      · rw [h5]; exact if_neg h
      · rw [hend]
        rcases hr with ⟨rfl, -⟩ | ⟨st', rfl, h10, -⟩
        · rfl
        · exact h10.ended _ fun shp h11 => h (by rw [← hcx, h11]; rfl)

/-- One event of the execution. -/
theorem Standing.next (S : Several code decl hw dom x) (H : Standing code decl hw dom x n u run ix L)
    (he : x.event n = some e) : ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' := by
  have hP := S.plain _ _ he
  rcases S.inside _ _ he with ⟨cell, w, rfl⟩ | ⟨hc, hh⟩
  · exact ⟨u, run, ix, L, H.idle S he rfl (fun _ => threadOf_nil (.inl rfl)) fun c h => by cases (hP.of.mp h).2⟩
  obtain ⟨c, hcx⟩ : ∃ c, e.ctx = c := ⟨_, rfl⟩
  rw [hcx] at hc
  obtain ⟨s, evs, hl, hs, hA⟩ := H.along _ hc
  obtain ⟨rest, rfl⟩ := hl.head he (.inl ⟨hcx, hh⟩)
  have hl' := (hl.drop S.wf (l := [])).2.2
  -- an event that is only time, which leaves the control as it is
  have rest_ : ∀ s', ThreadSteps x code hw c s' rest → Abeam u c s' → e.idle = true →
      (∀ c, threadOf c [e] = []) → ∃ u' run' ix' L', Standing code decl hw dom x (n + 1) u' run' ix' L' :=
    fun s' h1 h2 h3 h4 => ⟨u, run, ix, L, H.idle S he h3 h4 fun c' h _ => by
      cases hcx.symm.trans (hP.of.mp h).1
      exact ⟨s', rest, hl', h1, h2⟩⟩
  rcases hs.strip (as := []) (fun ⟨_, _, h⟩ => by rw [h] at hP; exact hP) nofun with
    ⟨s', h1, h2⟩ | ⟨t, t₁, a₁, a₂, s', rfl, h1, h2, -, h3, h4⟩
  · cases h1 with
    | answer | crash | crashWarm | resetDev | glitch | glitchPc | undSet => exact hP.elim
    | tick t p h3 h4 =>
      have hq := hA.2.2 p h3
      exact rest_ _ h2 ⟨hA.1, hA.2.1.owed_irrel _, fun q h => by cases h; exact hq⟩ rfl fun c =>
        threadOf_nil (.inr (by rw [hq]; rfl))
    | touch t p h3 h4 =>
      exact rest_ _ h2 ⟨hA.1, hA.2.1.owed_irrel _, nofun⟩ rfl fun c => threadOf_nil (.inl rfl)
    | spec => exact rest_ _ h2 hA rfl fun c => threadOf_nil (.inl rfl)
    | overTick => exact rest_ _ h2 trivial rfl fun c => threadOf_nil (.inr rfl)
    | overTouch => exact rest_ _ h2 trivial rfl fun c => threadOf_nil (.inl rfl)
    | stop t dm h3 h4 h5 =>
      have C := hA.2.1.atJoin code
      refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h4) .stop (.inr ⟨_, rfl, ?_, trivial⟩)
        (fun _ c => ?_) fun _ u' _ _ => ⟨_, rest, hl', h2, trivial⟩
      · rw [C.ctlLab]; exact .endCtx _ _
      · rw [C.ctlLab]; rfl
    | emit t t' ins _ dm h3 h4 h5 h6 =>
      have C := hA.2.1.atJoin code
      have hi := S.threaded _ _ h4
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
      have back : x.Ordered (n + 1) → e.Returns fun m _ w => w = u.ref.word m := by
        intro hO h ev a d h7 h8
        subst h7
        exact H.even.words.read S.rt S.up S.plain hO S.dur he h8 (g4 _ _ _ _ rfl h8)
      refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h4) g1 (.inr ⟨_, rfl, g2, g3⟩)
        (fun hO c => threadOf_untimed ((g5 (back hO)).2 L)) fun hO u' h7 h8 => ⟨_, rest, hl', h2, ?_, ?_, ?_⟩
      · rw [h8]
        refine (g2.ended _ fun shp h => ?_).trans hA.1
        subst h
        cases h5
      · rw [h7]; exact (g5 (back hO)).1.owed_irrel _
      · intro p h
        cases h
        exact hi.quiet
  · cases (List.append_eq_nil_iff.mp h1.symm).2
    obtain ⟨ho, ins, v, dm, h5, h6, -, h7⟩ := h2
    have hi := S.threaded _ _ h5
    have hq := hi.quiet
    have C := hA.2.1.atJoin code
    have ht : ∃ p : Pending, t₁.owed = some p ∧ p.ticked = false ∧ p.ins = ins := by rw [h7]; exact ⟨_, rfl, rfl, rfl⟩
    obtain ⟨p, h8, h9, h10⟩ := ht
    obtain ⟨l', g1, g2⟩ := alike_silent (s := u.ref) C hi h6
    cases h3 with
    | answer | crash | crashWarm | resetDev | glitch | glitchPc | undSet => exact hP.elim
    | emit _ _ _ _ _ h | spec _ _ _ _ _ _ _ h | stop _ _ h => rw [h8] at h; cases h
    | touch _ q h h' => rw [h8] at h; cases h; rw [h9] at h'; cases h'
    | tick _ q h h' =>
      rw [h8] at h
      cases h
      refine H.act S he hh hcx hc hA.1 (by rw [hA.2.1.pc]; exact h5) (g1 _ _) (.inl ⟨rfl, rfl⟩) (fun _ c => ?_)
        fun _ u' h11 h12 => ⟨_, rest, hl', h4, h12.trans hA.1, ?_, ?_⟩
      · exact (threadOf_nil (.inr (by rw [h10, hq]; rfl))).symm
      · rw [h11, h7]; exact g2.owed_irrel _
      · intro q h
        cases h
        exact h10 ▸ hq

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
