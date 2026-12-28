module

public import Core.Trusted.Proofs.AB.Several.Roam

/-
  What `serialised` asks for holds together in an execution in which two contexts run, one started by the other, and
  both take the same lock, the second waiting while the first holds it, beside an outside party that makes a cell and
  writes it (`serialised_erfuellbar`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.AB

variable {decl : Decl} {hw : Hw} {code : Code} {dom : Ctx → Domain} {u : CSys} {c : Ctx} {ins : Instr}

/-- The machine after a context ran an instruction. -/
def _root_.Gabbro.Core.Ref.CSys.ran (hw : Hw) (u : CSys) (c : Ctx) (i : Instr) (r : Option Step) (l : Ctl) : CSys :=
  ⟨Step.apply (applyOpt u.ref r) (.tick c (u.cost hw c i) i.readsArrival), upd u.ctl c l,
    upd u.uarch (hw.timingCell (u.ref.dom c))
      (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)),
    u.timeline ++ [(c, (applyOpt u.ref r).dom c, u.cost hw c i)]⟩

/-- From `u` the code can run light steps of its instructions, those of `want` among them. -/
def Works (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (want : List Step) : Prop :=
  ∃ es u', ReachesBy (CStep code decl hw) u es u' ∧ (∀ o ∈ es, CEv.Acts o) ∧
    AllSteps u.ref (emitted CEv.emit es) (LightAt decl hw) ∧ ∀ st ∈ want, st ∈ emitted CEv.emit es

theorem Works.done : Works code decl hw u [] :=
  ⟨[], u, .refl _, fun _ h => absurd h List.not_mem_nil, allSteps_done _, fun _ h => absurd h List.not_mem_nil⟩

theorem Works.act {want : List Step} {r : Option Step} {l' : Ctl} (hc : decl.outside c = false)
    (hs : u.ref.started c = true) (h0 : u.ref.ended c = false) (hi : code.instr (u.ctl c).pc = some ins)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (u.cost hw c ins) (u.ref.clockTicks hw.isolated c) ins r l')
    (hl : ∀ st, r = some st → LightAt decl hw u.ref st) (h : Works code decl hw (u.ran hw c ins r l') want) :
    Works code decl hw u (r.toList ++ want) := by
  obtain ⟨es, u', h1, h2, h3, h4⟩ := h
  have hf : ¬ CodeFinal decl u := fun h => by
    have := h c hs hc
    rw [h0] at this
    cases this
  refine ⟨_ :: es, u', .cons _ (.act hf hc hs h0 hi hx) h1, fun o ho => ?_, ?_, fun st hst => ?_⟩
  · rcases List.mem_cons.mp ho with rfl | ho
    · trivial
    · exact h2 o ho
  · have hp : ∀ s st, st.Paces → LightAt decl hw s st := fun s st h => by
      cases st <;> first | exact h.elim | exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    cases r with
    | none => exact allSteps_step (hp _ _ trivial) (allSteps_step (hp _ _ trivial) h3)
    | some r => exact allSteps_step (hl r rfl) (allSteps_step (hp _ _ trivial) (allSteps_step (hp _ _ trivial) h3))
  · rcases List.mem_append.mp hst with h5 | h5
    · exact List.mem_append_left _ (List.mem_append_left _ h5)
    · exact List.mem_append_right _ (h4 st h5)

theorem Works.env {want : List Step} {st : Step} (h1 : st.Lends)
    (h2 : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref st) (h3 : LightAt decl hw u.ref st)
    (h : Works code decl hw ⟨st.apply u.ref, u.ctl, u.uarch, u.timeline⟩ want) : Works code decl hw u (st :: want) := by
  obtain ⟨es, u', h4, h5, h6, h7⟩ := h
  refine ⟨some (.env st) :: es, u', .cons _ (.env h2 ⟨fun h => ?_, fun _ => ?_⟩) h4, fun o ho => ?_,
    allSteps_step h3 h6, fun st' hst => ?_⟩
  · rcases h with rfl | rfl <;> exact h1.elim
  · cases st <;> first | rfl | exact h1.elim
  · rcases List.mem_cons.mp ho with rfl | ho
    · exact h1
    · exact h5 o ho
  · rcases List.mem_cons.mp hst with rfl | h8
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (h7 st' h8)

/-- A program of two contexts: context `0` starts context `1` in the domain `d`; both take lock `0`, free it and end. -/
def meeting (d r : Nat) : Code where
  instr
    | 0 => some (.const 0 1)
    | 1 => some (.spawn 1 0 d)
    | 2 => some (.lock 0 r)
    | 3 => some (.unlock 0)
    | 4 => some .stop
    | _ => none
  entry
    | 0 => 0
    | _ => 2

theorem meeting_threaded (d r : Nat) : ∀ pc ins, (meeting d r).instr pc = some ins → ins.Threaded
  | 0, _, h | 1, _, h | 2, _, h | 3, _, h | 4, _, h => by cases h; trivial
  | _ + 5, _, h => by cases h

/-- Only outside parties touch memory. -/
theorem meeting_light {d r : Nat} {u u' : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep (meeting d r) decl hw) u es u') : (∀ o ∈ es, CEv.Acts o) →
      ∀ st ∈ emitted CEv.emit es, st.Light := by
  induction h with
  | refl => exact fun _ _ h => by cases h
  | cons e h1 _ ih =>
    intro h2 st hst
    rcases List.mem_append.mp (show st ∈ CEv.emit e ++ emitted CEv.emit _ from hst) with h3 | h3
    swap
    · exact ih (fun o ho => h2 o (List.mem_cons_of_mem _ ho)) st h3
    cases h1 with
    | @act c _ q _ _ _ _ _ hi hx =>
      rcases List.mem_append.mp (show st ∈ q.toList ++ _ from h3) with h4 | h4
      · cases q with
        | none => cases h4
        | some q =>
          cases List.mem_singleton.mp h4
          revert hi
          generalize (Ctl.pc _) = pc
          intro hi
          match pc, hi with
          | 0, hi | 1, hi | 2, hi | 3, hi | 4, hi => cases hi; cases hx <;> trivial
          | _ + 5, hi => cases hi
      · rcases List.mem_cons.mp h4 with rfl | h4
        · trivial
        · cases List.mem_singleton.mp h4
          trivial
    | env ho =>
      have h4 := h2 _ List.mem_cons_self
      cases List.mem_singleton.mp h3
      cases st with
      | access => exact ⟨ho.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.2.2.1, ho.2.2.2.2.2.2.2.2.1⟩
      | alloc | share | recv => trivial
      | _ => exact h4.elim
    | _ => exact (h2 _ List.mem_cons_self).elim

/-- Only context `0` starts another, and it does so while context `1` has not started: an instruction of the program
    keeps to that, and the code of a context never goes back. -/
theorem meeting_step {d r t : Nat} {s : State} {l l' : Ctl} {tl : List (Ctx × Nat)} {q : Option Step}
    (hx : Exec hw s c l t tl ins q l') (hi : (meeting d r).instr l.pc = some ins) (h1 : c ≠ 0 → 2 ≤ l.pc)
    (h2 : c = 0 → s.started 1 = true → 2 ≤ l.pc) (h4 : l.pc = 1 → l.reg 0 = 1) (hd : s.startDom 1 = d) :
    (∀ st, q = some st → (memorySafeAt s st ∧ confinementAt s st ∧ switchDeclaredAt decl s st) ∧
      (st.apply s).startDom 1 = d ∧ (Roams hw s → Roams hw (st.apply s))) ∧ l.pc ≤ l'.pc ∧
      ((applyOpt s q).started 1 = true → s.started 1 = true ∨ c = 0 ∧ 2 ≤ l'.pc) ∧ (l'.pc = 1 → l'.reg 0 = 1) := by
  have still : ∀ {st : Step}, (st.apply s).cells = s.cells → (st.apply s).held = s.held →
      (st.apply s).aliases = s.aliases → (st.apply s).durRegion = s.durRegion → Roams hw s → Roams hw (st.apply s) :=
    fun g1 g2 g3 g4 R => R.still g1 (fun _ _ h => by rw [g2] at h; exact h) g3 g4
  generalize hp : l.pc = pc at hi h1 h2 h4
  match pc, hi with
  | 0, hi =>
    cases hi
    cases hx
    exact ⟨nofun, hp ▸ Nat.le_succ _, .inl, fun _ => rfl⟩
  | 2, hi | 3, hi | 4, hi =>
    cases hi
    cases hx <;> exact ⟨fun st h => by
      cases h
      refine ⟨⟨trivial, trivial, trivial⟩, hd, ?_⟩
      first
      | exact still rfl rfl rfl rfl
      | refine fun R => R.still rfl (fun c' _ h => ?_) rfl rfl
        replace h : _ ∈ (if c' = c then [] else s.held c') := h
        split at h
        · cases h
        · exact h, by first | exact hp ▸ Nat.le_refl _ |
      exact hp ▸ Nat.le_succ _,
      .inl, fun h => by first | cases hp.symm.trans h | cases (congrArg (· + 1) hp).symm.trans h⟩
  | 1, hi =>
    have h0 : c = 0 := Classical.byContradiction fun h => by cases Nat.le_of_succ_le_succ (h1 h)
    cases hi
    cases hx with
    | spawn =>
      refine ⟨fun st h => ?_, hp ▸ Nat.le_succ _, fun _ => .inr ⟨h0, Nat.succ_le_succ (Nat.le_of_eq hp.symm)⟩,
        fun h => by cases (congrArg (· + 1) hp).symm.trans h⟩
      cases h
      refine ⟨⟨trivial, ?_, by rw [h4 rfl]; exact hd.symm⟩, if_pos (h4 rfl).symm, still rfl rfl rfl rfl⟩
      show s.started (l.reg 0) = false
      rw [h4 rfl]
      cases h3 : s.started 1 with
      | false => rfl
      | true => cases Nat.le_of_succ_le_succ (h2 h0 h3)
    | spawnFail => exact ⟨fun st h => by cases h; exact ⟨⟨trivial, trivial, trivial⟩, hd, still rfl rfl rfl rfl⟩,
        hp ▸ Nat.le_succ _,
        .inl,
        fun h => by cases (congrArg (· + 1) hp).symm.trans h⟩
  | _ + 5, hi => cases hi

/-- Where a run of the program stands: context `1` has not started before context `0` starts it. -/
structure Met (hw : Hw) (d : Nat) (u : CSys) : Prop where
  place : ∀ c, (c ≠ 0 → 2 ≤ (u.ctl c).pc) ∧ ((u.ctl c).pc = 1 → (u.ctl c).reg 0 = 1)
  once : u.ref.started 1 = true → 2 ≤ (u.ctl 0).pc
  home : u.ref.startDom 1 = d
  roams : Roams hw u.ref

/-- A start stands so. -/
theorem Met.start {d r : Nat} (h : RestartCtlOk (meeting d r) u.ctl) (h1 : u.ref.started 1 = false)
    (hd : u.ref.startDom 1 = d) (hR : Roams hw u.ref) : Met hw d u := by
  refine ⟨fun c => ?_, fun h2 => (by rw [h1] at h2; cases h2), hd, hR⟩
  have h2 : (u.ctl c).pc = (meeting d r).entry c := (h c).elim (·.1) fun h => by rw [h]; rfl
  rw [h2]
  cases c with
  | zero => exact ⟨fun h => (h rfl).elim, nofun⟩
  | succ => exact ⟨fun _ => Nat.le_refl _, nofun⟩

/-- Every run of the program and the outside parties, with crashes, is memory safe and confined: context `1` starts
    once. -/
theorem meeting_kept {d r : Nat} (hP : Pages decl hw) (hC : ∀ c, decl.outside c = true → hw.confined c = true)
    {u u' : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep (meeting d r) decl hw) u es u') : (∀ o ∈ es, CEv.Acts o ∨ o = some (.env .crash)) →
      Met hw d u → Met hw d u' ∧ AllSteps u.ref (emitted CEv.emit es) fun s st =>
        memorySafeAt s st ∧ confinementAt s st ∧ switchDeclaredAt decl s st := by
  induction h with
  | refl => exact fun _ h => ⟨h, allSteps_done _⟩
  | cons e h1 _ ih =>
    intro h2 ⟨h3, h4, hd, hR⟩
    have ih := ih fun o ho => h2 o (List.mem_cons_of_mem _ ho)
    cases h1 with
    | @act c _ q l' _ _ _ _ hi hx =>
      obtain ⟨g1, g2, g3, g4⟩ := meeting_step hx hi (h3 c).1 (fun h => h ▸ h4) (h3 c).2 hd
      have after : ∀ s, Roams hw s → (∀ st, q = some st → Roams hw s → Roams hw (st.apply s)) →
          Roams hw (applyOpt s q) := by
        intro s h5 h6
        cases q with
        | none => exact h5
        | some q => exact h6 q rfl h5
      have hR' := after _ hR fun st h => (g1 st h).2.2
      obtain ⟨hM, ih⟩ := ih ⟨fun c' => by
          by_cases h5 : c' = c
          · subst h5
            simp only [upd, if_true]
            exact ⟨fun hc' => Nat.le_trans ((h3 c').1 hc') g2, g4⟩
          · simp only [upd, h5, if_false]
            exact h3 c', fun h5 => by
          rcases g3 h5 with h6 | ⟨rfl, h6⟩
          · by_cases h7 : 0 = c
            · subst h7
              simp only [upd, if_true]
              exact Nat.le_trans (h4 h6) g2
            · simp only [upd, h7, if_false]
              exact h4 h6
          · simp only [upd, if_true]
            exact h6, by
          cases q with
          | none => exact hd
          | some q => exact (g1 q rfl).2.1, hR'.still rfl (fun _ _ h => h) rfl rfl⟩
      have hp : ∀ s st, st.Paces → memorySafeAt s st ∧ confinementAt s st ∧ switchDeclaredAt decl s st := by
        intro s st h
        cases st <;> first | exact h.elim | exact ⟨trivial, trivial, trivial⟩
      refine ⟨hM, ?_⟩
      cases q with
      | none => exact allSteps_step (hp _ _ trivial) (allSteps_step (hp _ _ trivial) ih)
      | some q =>
        exact allSteps_step (g1 q rfl).1
          (allSteps_step (hp _ _ trivial) (allSteps_step (hp _ _ trivial) ih))
    | @env st ctl' ho hctl =>
      rcases h2 _ List.mem_cons_self with h5 | h5
      swap
      · cases h5
        obtain ⟨hM, ih⟩ := ih (.start (hctl.1 (.inl rfl)) rfl hd hR.crash)
        exact ⟨hM, allSteps_step ⟨trivial, trivial, trivial⟩ ih⟩
      replace h5 : st.Lends := h5
      obtain ⟨g1, g2, g3⟩ := hR.env hP hC h5 ho
      have h6 : ctl' = _ := hctl.2 (by constructor <;> rintro rfl <;> exact h5.elim)
      subst h6
      cases st with
      | access | alloc | share | recv => exact ⟨(ih ⟨h3, h4, hd, g3⟩).1, allSteps_step ⟨g1, g2, trivial⟩
          (ih ⟨h3, h4, hd, g3⟩).2⟩
      | _ => exact h5.elim
    | _ => exact (h2 _ List.mem_cons_self).elim False.elim nofun

/-- Every run of the program on A is memory safe and confined and starts context `1` in its domain. -/
theorem meeting_safe (r : Nat) (hP : Pages decl hw) (hC : ∀ c, decl.outside c = true → hw.confined c = true) :
    SafeOnA (meeting (dom 1) r) decl hw dom := fun R hR es u h h1 => by
  obtain ⟨es₀, g1, g2, -⟩ := hR.by_
  have h2 := (meeting_kept hP hC h (fun o ho => .inl (h1 o ho))
    (meeting_kept hP hC g1 g2 (.start hR.start rfl rfl (.start hw dom))).1).2
  exact ⟨fun k st hk => (h2 k st hk).1, fun k st hk => (h2 k st hk).2.1, fun k st hk => (h2 k st hk).2.2⟩

/-- An outside party makes a page and writes its first word; the two contexts run, take the lock in turn and end. -/
theorem meeting_works (d r : Nat) {g : Ctx} (h0 : decl.outside 0 = false) (h1 : decl.outside 1 = false)
    (hg : decl.outside g = true) (hg' : g < 2 ^ 64) (hcoh : hw.dmaCoherent = true)
    (hpool : hw.pool = none) (hp : hw.pageWords ≠ 0)
    (hp' : hw.pageWords ≤ 2 ^ 64) {w : Nat} (hw' : IsWord w) :
    Works (meeting d r) decl hw (codeInit (meeting d r) dom none) [
      .alloc g 0 hw.pageWords (decl.clearance g) .data 0 0 (rawLayout hw.pageWords) false (decl.clearance g),
      .access g ⟨0, 0, true⟩ ⟨g, .write, 0, .rlx, w, none, 1, 0, 0, {}, none, none⟩ none 0,
      .spawn 0 1 d, .lockWait 0 0, .lockAcquire 0 0 r,
      .lockWait 1 0, .lockRelease 0 0, .lockAcquire 1 0 r, .lockRelease 1 0, .endCtx 0 0, .endCtx 1 0] := by
  have ok : ∀ {s : State} {q : Step}, q.Light → lockDisciplineAt s q → confinementAt s q → outsideClearAt decl hw s q →
      leakFreeAt (fun _ _ => False) s q → memorySafeAt s q → GuestAt s q → ∀ st, some q = some st →
        LightAt decl hw s st := by
    intro s q g1 g2 g3 g4 g5 g6 g7 st h
    cases h
    exact ⟨g1, g2, g3, g4, g5, g6, g7⟩
  have hp₀ := Nat.pos_of_ne_zero hp
  have g0 : g ≠ 0 := fun h => by rw [h, h0] at hg; cases hg
  have g1 : g ≠ 1 := fun h => by rw [h, h1] at hg; cases hg
  -- no context of the program made a cell
  have mine : ∀ {s : State}, (∀ b cell, s.cells b = some cell → s.creator b cell.gen = g) → s.started g = false →
      ∀ b cell, s.cells b = some cell → s.started (s.creator b cell.gen) = false :=
    fun h2 h3 b cell h4 => by rw [h2 b cell h4]; exact h3
  have made : ∀ {s : State}, s.cells = upd (fun _ => none) 0 (some ⟨hw.pageWords, dom g, 0, decl.clearance g, .data, 0,
      .live, rawLayout hw.pageWords, false⟩) → s.creator = (fun l g' => if l = 0 ∧ g' = 0 then g else 0) →
        ∀ b cell, s.cells b = some cell → s.creator b cell.gen = g := by
    intro s h2 h3 b cell h4
    rw [h2] at h4
    replace h4 : (if b = 0 then some _ else none) = some cell := h4
    split at h4
    · rename_i hb
      cases h4
      rw [h3]
      exact if_pos ⟨hb, rfl⟩
    · cases h4
  have idle : (if g = 1 then true else decide (g = 0)) = false := by rw [if_neg g1, decide_eq_false g0]
  refine Works.env trivial ⟨hg, rfl, rfl, .inl rfl, hp₀, rfl, rfl, nofun, nofun, nofun, rfl, Nat.zero_mod _,
      Nat.mod_self _,
    by rw [Nat.zero_add]; exact hp', hg', Hw.offPool_none hpool⟩ ⟨trivial, trivial, trivial, trivial, trivial, ⟨nofun,
        nofun, fun _ => rfl,
        hp₀,
      by rw [Nat.zero_add]; exact hp', rawLayout_ok _, nofun⟩, trivial⟩ ?_
  have g2 : (⟨0, 0, true⟩ : Cap) ∈ (if g = g then [⟨0, 0, true⟩] else []) := by
    rw [if_pos rfl]; exact List.mem_cons_self
  have g3 : rawLayout hw.pageWords 0 = some (0, 1) := if_pos hp₀
  refine Works.env trivial ⟨hg, fun _ => hcoh, fun _ => .inl ⟨g2, fun _ => rfl, .inl ⟨List.not_mem_nil, _, rfl, rfl,
    nofun, onPages_of_mem hp (Nat.le_refl _) (by rw [Nat.zero_add]; exact hp₀), fun _ _ => .inr g3⟩⟩, rfl, .inl rfl,
        rfl,
      rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, hw', nofun⟩ ⟨⟨rfl, rfl, rfl⟩, trivial, trivial, trivial, trivial,
          ⟨⟨g2, _, rfl,
          rfl, rfl⟩,
        Nat.two_pow_pos 64, _, rfl, Nat.le_refl _, by rw [Nat.zero_add]; exact hp₀, fun _ => rfl, g3, fun _ => rfl, hp₀,
          nofun, Bytes.ok_whole⟩, ⟨rfl, nofun, nofun, fun _ => (Bytes.set_whole _ _).trans (Bytes.get_whole _)⟩, rfl,
              fun cell h => by cases h; exact nofun⟩ ?_
  refine Works.act (c := 0) (r := none) h0 rfl rfl rfl (.const 0 1) nofun ?_
  refine Works.act (c := 0) h0 rfl rfl rfl (.spawn 1 0 d) (ok trivial trivial rfl h1 trivial trivial trivial) ?_
  refine Works.act (c := 0) h0 rfl rfl rfl (.lockWait 0 r rfl) (ok trivial rfl trivial trivial trivial trivial
      trivial) ?_
  refine Works.act (c := 0) h0 rfl rfl rfl (.lock 0 r rfl rfl)
    (ok trivial ⟨fun _ _ h => (by cases h), rfl, fun _ h => (by cases h), rfl⟩ trivial trivial trivial trivial
        trivial) ?_
  refine Works.act (c := 1) h1 rfl rfl rfl (.lockWait 0 r rfl) (ok trivial rfl trivial trivial trivial trivial
      trivial) ?_
  refine Works.act (c := 0) h0 rfl rfl rfl (.unlock 0) (ok trivial ⟨r, rfl⟩ trivial trivial trivial trivial trivial) ?_
  refine Works.act (c := 1) h1 rfl rfl rfl (.lock 0 r rfl rfl) (ok trivial
    ⟨fun l' _ h => (by cases l' <;> cases h), rfl, fun _ h => (by cases h; rfl), rfl⟩ trivial trivial trivial trivial
        trivial) ?_
  refine Works.act (c := 1) h1 rfl rfl rfl (.unlock 0) (ok trivial ⟨r, rfl⟩ trivial trivial trivial trivial trivial) ?_
  refine Works.act (c := 0) h0 rfl rfl rfl .stop (ok trivial trivial trivial trivial
    ⟨fun _ h => h.elim, fun l' _ h => (by cases l' <;> cases h), fun l' => by cases l' <;> rfl⟩ trivial
      (mine (made rfl rfl) idle)) ?_
  exact Works.act (c := 1) h1 rfl rfl rfl .stop (ok trivial trivial trivial trivial
    ⟨fun _ h => h.elim, fun l' _ h => (by cases l' <;> cases h), fun l' => by cases l' <;> rfl⟩ trivial
      (mine (made rfl rfl) idle)) .done

theorem readRun_mem {st : Step} {e : Ev} (he : ∀ s evs, readStep s evs st = e) : ∀ (rs : Run) (s : State)
    (evs : List Ev), (st ∈ rs ∨ e ∈ evs) → e ∈ readRun s evs rs
  | [], _, _, h => h.resolve_left List.not_mem_nil
  | r :: rs, s, evs, h => readRun_mem he rs (r.apply s) (evs ++ [readStep s evs r]) (by
      rcases h with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (List.mem_append_right _ (List.mem_singleton.mpr (he _ _).symm))
        · exact .inl h
      · exact .inr (List.mem_append_left _ h))

/-- What `serialised` asks for holds together, on all coherent hardware that clears fresh memory
    and confines outside parties, in an execution
    in which context `0` starts context `1` and both take the same lock, while an outside party writes any
    word into a cell it made. -/
theorem serialised_erfuellbar (decl : Decl) (dom : Ctx → Domain) (r : Nat) (hb : ∀ d, decl.budget d = none)
    (hrd : ∀ q, decl.random q = [])
    (hh : ∀ l, decl.holdLimit l = none) (hm : ∀ d, decl.memLimit d = none) (h0 : decl.outside 0 = false)
    (h1 : decl.outside 1 = false) {g : Ctx} (hg : decl.outside g = true) (hg' : g < 2 ^ 64)
    (hC : ∀ c, decl.outside c = true → hw.confined c = true) (hcoh : hw.dmaCoherent = true)
    (hz : hw.zeroesFresh = true) (hpool : hw.pool = none) (h21 : hw.iommuFlushOnRevoke = true) (hp : hw.pageWords ≠ 0)
    (hp' : hw.pageWords ≤ 2 ^ 64) {w : Nat} (hw' : IsWord w) :
    ∃ (code : Code) (x : Execution), ExecutionOfFrom code hw decl.outside decl.device decl.clearance dom
      (TCtl.init code) (fun _ => 0) (fun _ => 0) x ∧ x.durRegion = none ∧
      (∀ pc ins, code.instr pc = some ins → ins.Threaded) ∧ x.Alone decl.outside ∧ x.Heeds decl ∧
      hw.zeroesFresh = true ∧ hw.pool = none ∧
      Pages decl hw ∧ SafeOnA code decl hw dom ∧
      NoRaceOnA code decl hw dom ∧
      ∀ e ∈ [Ev.access ⟨0, 0, true⟩ ⟨g, .write, 0, .rlx, w, none, 1, 0, 0, {}, none, none⟩ none 0,
          .spawn 0 1 (dom 1), .lockAcquire
          0 0 r,
          .lockAcquire 1 0 r], ∃ i, x.event i = some e := by
  obtain ⟨es, u, h2, h3, h4, h5⟩ := meeting_works (hw := hw) (dom := dom) (dom 1) r h0 h1 hg hg' hcoh hpool hp hp' hw'
  have hP : Pages decl hw := fun _ _ => ⟨h21, hp⟩
  have hG := light_guarantees hb hh hm h4
  obtain ⟨h6, h7, h8, h9⟩ := serialised_of_run (meeting_threaded _ r) h2 h3 hG hcoh hrd
  refine ⟨_, _, h6, h7, meeting_threaded _ r, h8, h9, hz, hpool, hP, meeting_safe r hP hC,
    fun _ _ es u h ha => light_noRace (meeting_light h ha), fun e he => ?_⟩
  have key : ∀ st, st ∈ emitted CEv.emit es → (∀ s evs, readStep s evs st = e) → ∃ i, (Execution.ofList
      (readRun (State.empty dom none) [] (emitted CEv.emit es)) dom none).event i = some e := fun st h9 h10 =>
    List.mem_iff_getElem?.mp (readRun_mem h10 _ _ _ (.inl h9))
  rcases List.mem_cons.mp he with rfl | he
  · exact key (.access g ⟨0, 0, true⟩ ⟨g, .write, 0, .rlx, w, none, 1, 0, 0, {}, none, none⟩ none 0)
      (h5 _ (List.mem_of_getElem? (i := 1) rfl)) fun _ _ => rfl
  rcases List.mem_cons.mp he with rfl | he
  · exact key (.spawn 0 1 (dom 1)) (h5 _ (List.mem_of_getElem? (i := 2) rfl)) fun _ _ => rfl
  rcases List.mem_cons.mp he with rfl | he
  · exact key (.lockAcquire 0 0 r) (h5 _ (List.mem_of_getElem? (i := 4) rfl)) fun _ _ => rfl
  cases List.mem_singleton.mp he
  exact key (.lockAcquire 1 0 r) (h5 _ (List.mem_of_getElem? (i := 7) rfl)) fun _ _ => rfl

end Gabbro.Core.Axiomatic
