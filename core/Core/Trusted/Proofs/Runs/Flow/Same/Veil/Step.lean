module

public import Core.Trusted.Proofs.Runs.Flow.Same.Veil.Transient

/-
  Machine A beside itself: a step from one of two states an observer cannot tell apart is met by a step from the other
  that shows the observer the same, with any payload for an answer above it (`CStep.beside`).
-/

@[expose] public section

namespace Gabbro.Core.Ref

variable {code : Code} {hw : Hw} {decl : Decl} {Γ : Nat → Bound} {ℓ : Nat} {u u' v : CSys} {e : Option CEv}

/-- Two states of a run that an observer at `ℓ` cannot tell apart. -/
structure CSys.Beside (decl : Decl) (Γ : Nat → Bound) (ℓ : Nat) (u u' : CSys) : Prop where
  ref : u.ref.Beside ℓ u'.ref
  ctl : ∀ c, (u.ctl c).Beside ℓ (Γ (u.ctl c).pc) (u'.ctl c)
  uarch : u'.uarch = u.uarch
  timeline : u'.timeline = u.timeline
  told : Told decl u.ref

theorem State.Beside.told {s s' : State} (h : s.Beside ℓ s') (ht : Told decl s) : Told decl s' := by
  intro p hp
  have h1 : hideAt ℓ p ∈ s.received.map (hideAt ℓ) := h.received ▸ List.mem_map_of_mem hp
  obtain ⟨q, h2, h3⟩ := List.mem_map.mp h1
  obtain ⟨h4, h5, -⟩ := Msg.of_hide (congrArg Prod.snd h3).symm
  rw [h5, h4, ht q h2]

theorem CSys.Beside.symm (h : u.Beside decl Γ ℓ u') : u'.Beside decl Γ ℓ u :=
  ⟨h.ref.symm, fun c => by
    have h1 := (h.ctl c).symm
    rwa [show (u.ctl c).pc = (u'.ctl c).pc by rw [(h.ctl c).same]] at h1, h.uarch.symm, h.timeline.symm,
    h.ref.told h.told⟩

/-- A step without what an observer at `ℓ` must not learn. -/
def CEv.hide (chan : Nat → Nat) (ℓ : Nat) : CEv → CEv
  | .act c r v d cell w rd => .act c (r.map (Step.hide chan ℓ)) v d cell w rd
  | .env r => .env (r.hide chan ℓ)
  | e => e

/-- What the rows leave of the hardware's own steps: no register changes by itself, no party the text does not declare
    reaches one, and no host goes back to a snapshot. -/
structure Hw.Still (hw : Hw) : Prop where
  faults : hw.cpuFaults = false
  stable : hw.stableHw = true
  declared : hw.noUndeclaredAccess = true
  onward : hw.noRestore = true

/-- Hardware is even and still at once, with any hash and any timing cells. -/
theorem Hw.even_still_erfuellbar (hw : Hw) :
    ∃ h : Hw, h.hash = hw.hash ∧ h.timingCell = hw.timingCell ∧ h.Even ∧ h.Still := by
  obtain ⟨h, h1, h2, h3⟩ := Hw.even_erfuellbar hw
  exact ⟨{ h with cpuFaults := false, stableHw := true, noUndeclaredAccess := true, noRestore := true }, h1, h2,
    ⟨h3.steady, h3.buffers, h3.reads, h3.blind⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The payload an answer has beside: one that shows the observer the same. -/
structure Beside.Choice (ℓ : Nat) (f : Msg → Msg) : Prop where
  hide : ∀ m, (f m).hide ℓ = m.hide ℓ
  word : ∀ m, m.payload < 2 ^ 64 → (f m).payload < 2 ^ 64

theorem Beside.Choice.zero (ℓ : Nat) : Beside.Choice ℓ (Msg.hide ℓ) := by
  refine ⟨fun m => ?_, fun m h => ?_⟩
  · unfold Msg.hide
    by_cases h : Flows m.label ℓ
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  · unfold Msg.hide
    split
    · exact h
    · exact Nat.two_pow_pos 64

theorem Beside.Choice.same (ℓ : Nat) : Beside.Choice ℓ id := ⟨fun _ => rfl, fun _ h => h⟩

theorem State.Beside.outside {conf : Ctx → Bool} {a b : Bool} {s s' : State} {r : Step} (h : s.Beside ℓ s')
    (ho : OutsideStep decl hw conf a b s r) (hr : ∀ c m, r ≠ .recv c m) : OutsideStep decl hw conf a b s' r := by
  have h1 := h.same
  generalize s'.received = R at h1
  generalize s'.prompted = P at h1
  generalize s'.regOf = O at h1
  subst h1
  cases r <;> first
    | exact (hr _ _ rfl).elim
    | exact ho

theorem State.Beside.outside_recv {conf : Ctx → Bool} {a b : Bool} {s s' : State} {c : Ctx} {m m' : Msg}
    (h : s.Beside ℓ s') (hm : m'.hide ℓ = m.hide ℓ) (hw₀ : m.payload < 2 ^ 64 → m'.payload < 2 ^ 64)
    (ho : OutsideStep decl hw conf a b s (.recv c m)) : OutsideStep decl hw conf a b s' (.recv c m') := by
  obtain ⟨h1, h2, -⟩ := Msg.of_hide hm
  obtain ⟨h3, h4, h5, h6⟩ := ho
  have h7 := h.count fun a b => a == c && b == m.qid
  refine ⟨by rw [h.same]; exact h3, by rw [h2, h4, h1], hw₀ h5, fun h8 h9 => ?_⟩
  rw [h1] at h8 ⊢
  rw [← List.countP_eq_length_filter, h7, List.countP_eq_length_filter,
    show s'.askedBy = s.askedBy by rw [h.same]]
  exact h6 h8 h9

theorem Code.Levelled.entry (hc : code.Levelled decl Γ) {c : Ctx} {l : Ctl} (h : l.pc = code.entry c) :
    l.Beside ℓ (Γ l.pc) l := by
  rw [h]
  exact .refl ⟨fun r v h1 => (nomatch (hc.starts c r).2.symm.trans h1),
    fun r b m h1 => (nomatch (hc.starts c r).1.symm.trans h1)⟩

theorem Ctl.Beside.atJoin {L : Bound} {l m : Ctl} (h : l.Beside ℓ L m) : (l.atJoin code).Beside ℓ L (m.atJoin code) :=
  ⟨by rw [h.same]; rfl, h.reg, h.msg, ⟨h.known.val, h.known.msg⟩, ⟨h.known'.val, h.known'.msg⟩⟩

theorem State.Beside.visible {chan : Nat → Nat} {s s' : State} {r r' : Option Step} (h : s.Beside ℓ s')
    (hr : r'.map (Step.hide chan ℓ) = r.map (Step.hide chan ℓ)) : visibleTo s' r' = visibleTo s r := by
  cases r with
  | none => rw [Option.map_eq_none_iff.mp hr]; rfl
  | some r =>
    obtain ⟨r', rfl, h1⟩ := Option.map_eq_some_iff.mp hr
    rcases Step.of_hide h1 with rfl | ⟨_, _, _, _, _, _, rfl, rfl, -⟩ | ⟨_, _, _, rfl, rfl, -⟩
    · have h1 := h.same
      generalize s'.received = R at h1
      generalize s'.prompted = P at h1
      generalize s'.regOf = O at h1
      subst h1
      cases r' <;> rfl
    · rfl
    · rfl

theorem State.Beside.applyOpt {chan : Nat → Nat} {s s' : State} {r r' : Option Step} (h : s.Beside ℓ s')
    (hr : r'.map (Step.hide chan ℓ) = r.map (Step.hide chan ℓ)) : (applyOpt s r).Beside ℓ (applyOpt s' r') := by
  cases r with
  | none => rw [Option.map_eq_none_iff.mp hr]; exact h
  | some r =>
    obtain ⟨r', rfl, h1⟩ := Option.map_eq_some_iff.mp hr
    exact h.apply h1

theorem Told.apply {s : State} (h : Told decl s) {r : Step} (hr : ∀ c m, r = .recv c m → m.label = decl.qlabel m.qid)
    (hn : ∀ snap, r ≠ .restore snap) : Told decl (r.apply s) := by
  cases r with
  | recv c m =>
    intro p hp
    rcases List.mem_append.mp hp with h1 | h1
    · exact h p h1
    · cases List.mem_singleton.mp h1
      exact hr c m rfl
  | restore snap => exact (hn snap rfl).elim
  | crash => exact fun p hp => nomatch hp
  | crashWarm => exact fun p hp => nomatch hp
  | _ => first
    | exact h
    | (unfold Step.apply; dsimp only; split <;> exact h)

/-- No instruction brings an answer or goes back to a snapshot. -/
theorem Exec.fromCtx {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    (h : Exec hw s c l d tl i r l') : (∀ c m, r ≠ some (.recv c m)) ∧ ∀ snap, r ≠ some (.restore snap) := by
  cases h <;> exact ⟨fun _ _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem State.Beside.tick {s s' : State} (h : s.Beside ℓ s') (c : Ctx) (d : Nat) (b : Bool) :
    ((Step.tick c d b).apply s).Beside ℓ ((Step.tick c d b).apply s') :=
  h.apply_same (.tick c d b) fun _ _ h => (nomatch h)

/-- An instruction goes on, or it waits for a lock. -/
theorem Exec.goes {s : State} {c : Ctx} {l l' : Ctl} {d : Nat} {tl : List (Ctx × Nat)} {i : Instr} {r : Option Step}
    (h : Exec hw s c l d tl i r l') : (l'.pc ∈ i.succs l.pc ∨ l'.pc = l.pc + 1) ∨ ∃ lk rk, i = .lock lk rk ∧ l' = l :=
        by
  cases h <;> first
    | exact Or.inl (Or.inr rfl)
    | exact Or.inl (Or.inr (congrArg (· + 1) Ctl.found_pc))
    | exact Or.inl (Or.inl List.mem_cons_self)
    | exact Or.inr ⟨_, _, rfl, rfl⟩

/-- A step beside a step of a context. -/
theorem CSys.Beside.act (hc : code.Levelled decl Γ) (hh : hw.Even) (h : u.Beside decl Γ ℓ u') {c : Ctx} {i : Instr}
    {r : Option Step} {l : Ctl} (h1 : ¬ CodeFinal decl u) (h2 : decl.outside c = false) (h3 : u.ref.started c = true)
    (h4 : u.ref.ended c = false) (hi : code.instr (u.ctl c).pc = some i)
    (hx : Exec hw u.ref c ((u.ctl c).atJoin code) (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c)))
      (ctlView u.ref (u.ctl c) i)) (u.ref.clockTicks hw.isolated c) i r l) {ev : CEv} {v : CSys}
    (hv : ev = .act c r (visibleTo u.ref r)
        (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) (hw.timingCell (u.ref.dom c))
        (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)) i.readsArrival)
    (hu : v = ⟨Step.apply (applyOpt u.ref r)
          (.tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i)) i.readsArrival),
        upd u.ctl c l, upd u.uarch (hw.timingCell (u.ref.dom c))
          (hw.touch (u.uarch (hw.timingCell (u.ref.dom c))) i (touchOf u.ref (u.ctl c) l i)),
        u.timeline ++ [(c, (applyOpt u.ref r).dom c,
          hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i))]⟩) :
    ∃ e' v', CStep code decl hw u' (some e') v' ∧ e'.hide decl.channelLevel ℓ = ev.hide decl.channelLevel ℓ ∧
      v.Beside decl Γ ℓ v' := by
  have hl := h.ctl c
  have ho := hc.opens _ _ hi
  have hpc : (u'.ctl c).pc = (u.ctl c).pc := by rw [hl.same]
  obtain ⟨r', m', he', hr, hm⟩ := hx.beside hl.atJoin h.ref h.told ho
  have hm' : l.Beside ℓ (Γ l.pc) m' := by
    rcases hx.goes with h5 | ⟨lk, rk, rfl, rfl⟩
    · exact hc.follow hi h5 hm
    · have h7 : Ctl.Beside ℓ ((Γ (u.ctl c).pc).wrote []) _ m' := hm
      rwa [Bound.wrote_nil] at h7
  have hd := ho.dur hh hl h.ref (u.uarch (hw.timingCell (u.ref.dom c)))
  have hT := ho.touch hh hl h.ref hm (u.uarch (hw.timingCell (u.ref.dom c)))
  have hap := h.ref.applyOpt hr
  have hdom : ∀ {s s' : State}, s.Beside ℓ s' → s'.dom = s.dom := fun h => by rw [h.same]
  have hck : u'.ref.clockTicks hw.isolated c = u.ref.clockTicks hw.isolated c := by rw [h.ref.same]; rfl
  have hfin : ¬ CodeFinal decl u' := fun h5 => h1 fun c hs hd => by
    have h6 := h5 c (by rw [h.ref.same]; exact hs) hd
    rwa [h.ref.same] at h6
  have X := @CStep.act code decl hw u' c i r' m' hfin h2 (by rw [h.ref.same]; exact h3)
    (by rw [h.ref.same]; exact h4) (by rw [hpc]; exact hi)
  rw [h.uarch, hdom h.ref, ← hd, hck, ← hT, h.timeline, hdom hap, h.ref.visible hr] at X
  refine ⟨_, _, X he', ?_, ?_⟩
  · subst hv
    show CEv.act c (r'.map _) _ _ _ _ _ = CEv.act c (r.map _) _ _ _ _ _
    rw [hr]
  · subst hu
    refine ⟨hap.tick c (hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i))
      i.readsArrival, fun c' => ?_, rfl, rfl, ?_⟩
    · show (upd u.ctl c l c').Beside ℓ (Γ (upd u.ctl c l c').pc) (upd u'.ctl c m' c')
      unfold upd
      split
      · exact hm'
      · exact h.ctl c'
    · refine Told.apply ?_ (fun _ _ h => (nomatch h)) fun _ h => (nomatch h)
      cases r with
      | none => exact h.told
      | some r =>
        exact h.told.apply (fun c m h => (hx.fromCtx.1 c m (congrArg some h)).elim)
          (fun snap h => hx.fromCtx.2 snap (congrArg some h))

/-- What a step beside a step has in common with it: what the observer sees, and the payload the choice gives where an
    answer comes. -/
def Meets (chan : Nat → Nat) (ℓ : Nat) (f : Msg → Msg) (e e' : CEv) : Prop :=
  e'.hide chan ℓ = e.hide chan ℓ ∧ ∀ c m, e = .env (.recv c m) → e' = .env (.recv c (f m))

theorem CSys.Beside.env {f : Msg → Msg} (hc : code.Levelled decl Γ) (hf : Beside.Choice ℓ f)
    (h : u.Beside decl Γ ℓ u') {r : Step} {ctl' : Ctx → Ctl}
    (h1 : OutsideStep decl hw hw.confined hw.faults hw.crashes u.ref r)
    (h2 : (r = .crash ∨ r = .crashWarm) → RestartCtlOk code ctl')
    (h3 : r ≠ .crash ∧ r ≠ .crashWarm → ctl' = afterOutside code r u.ctl) (hn : ∀ snap, r ≠ .restore snap) :
    ∃ e' v', CStep code decl hw u' (some e') v' ∧ Meets decl.channelLevel ℓ f (.env r) e' ∧
      CSys.Beside decl Γ ℓ ⟨r.apply u.ref, ctl', u.uarch, u.timeline⟩ v' := by
  have hq : ∀ c m, r = .recv c m → m.label = decl.qlabel m.qid := fun c m h => by
    subst h
    exact h1.2.1
  have hT : Told decl (r.apply u.ref) := h.told.apply hq hn
  have ent : ∀ {c : Ctx} {l : Ctl}, l.pc = code.entry c → l.Beside ℓ (Γ l.pc) l := fun h => hc.entry h
  by_cases hcr : r = .crash ∨ r = .crashWarm
  · have h4 := h2 hcr
    refine ⟨.env r, ⟨r.apply u'.ref, ctl', u'.uarch, u'.timeline⟩, .env (h.ref.outside h1 fun c m h => ?_)
      ⟨fun _ => h4, fun h => (hcr.elim h.1 h.2).elim⟩, ⟨rfl, fun c m h => ?_⟩, ⟨h.ref.apply_same r fun c m h => ?_,
      fun c => ?_, h.uarch, h.timeline, hT⟩⟩
    · rcases hcr with h5 | h5 <;> cases h5.symm.trans h
    · injection h with h
      rcases hcr with h5 | h5 <;> cases h5.symm.trans h
    · rcases hcr with h5 | h5 <;> cases h5.symm.trans h
    · rcases h4 c with h5 | h5
      · exact ent h5.1
      · exact ent (c := c) (congrArg Ctl.pc h5)
  · have h4 : r ≠ .crash ∧ r ≠ .crashWarm := ⟨fun h => hcr (.inl h), fun h => hcr (.inr h)⟩
    have h5 := h3 h4
    by_cases hrc : ∃ c m, r = .recv c m
    · obtain ⟨c, m, rfl⟩ := hrc
      refine ⟨.env (.recv c (f m)), ⟨(Step.recv c (f m)).apply u'.ref, u'.ctl, u'.uarch, u'.timeline⟩,
        .env (h.ref.outside_recv (hf.hide m) (hf.word m) h1) ⟨fun h => ?_, fun _ => rfl⟩, ⟨?_, ?_⟩,
        ⟨h.ref.recv c (hf.hide m), ?_, h.uarch, h.timeline, hT⟩⟩
      · rcases h with h | h <;> cases h
      · show CEv.env (.recv c ((f m).hide ℓ)) = .env (.recv c (m.hide ℓ))
        rw [hf.hide]
      · intro c' m' h
        cases h
        rfl
      · rw [h5]
        exact h.ctl
    · have hr : ∀ c m, r ≠ .recv c m := fun c m h => hrc ⟨c, m, h⟩
      refine ⟨.env r, ⟨r.apply u'.ref, afterOutside code r u'.ctl, u'.uarch, u'.timeline⟩, .env (h.ref.outside h1 hr)
        ⟨fun h => (h.elim h4.1 h4.2).elim, fun _ => rfl⟩, ⟨rfl, fun c m h => ?_⟩, ⟨h.ref.apply_same r hr, fun c => ?_,
        h.uarch, h.timeline, hT⟩⟩
      · injection h with h
        exact (hr c m h).elim
      · subst h5
        have key : ∀ {x y : Ctx → Ctl}, x = u.ctl → y = u'.ctl → (x c).Beside ℓ (Γ (x c).pc) (y c) := by
          rintro _ _ rfl rfl
          exact h.ctl c
        cases r with
        | crash => exact (h4.1 rfl).elim
        | crashWarm => exact (h4.2 rfl).elim
        | resetDev d =>
          show (upd u.ctl d _ c).Beside ℓ (Γ (upd u.ctl d _ c).pc) (upd u'.ctl d _ c)
          unfold upd
          split
          · exact ent (c := d) rfl
          · exact h.ctl c
        | _ => exact key rfl rfl

/-- **Machine A beside itself.** Every step from one of two states an observer cannot tell apart is met by a step from
    the other that shows the observer the same, with the payload the choice gives an answer. -/
theorem CStep.beside {f : Msg → Msg} (hc : code.Levelled decl Γ) (hh : hw.Even) (hS : hw.Still)
    (hf : Beside.Choice ℓ f) (h : u.Beside decl Γ ℓ u') {e : CEv} (hx : CStep code decl hw u (some e) v) :
    ∃ e' v', CStep code decl hw u' (some e') v' ∧ Meets decl.channelLevel ℓ f e e' ∧ v.Beside decl Γ ℓ v' := by
  have pcs : ∀ c, (u'.ctl c).pc = (u.ctl c).pc := fun c => by rw [(h.ctl c).same]
  have hdom : u'.ref.dom = u.ref.dom := by rw [h.ref.same]
  have hfin : CodeFinal decl u' → CodeFinal decl u := fun h5 c hs hd => by
    have h6 := h5 c (by rw [h.ref.same]; exact hs) hd
    rwa [h.ref.same] at h6
  have glitched : ¬ (hw.cpuFaults = true ∨ hw.stableHw = false) := by
    rw [hS.faults, hS.stable]
    rintro (h | h) <;> cases h
  cases hx with
  | act h1 h2 h3 h4 hi hx =>
    obtain ⟨e', v', h5, h6, h7⟩ := h.act hc hh h1 h2 h3 h4 hi hx rfl rfl
    exact ⟨e', v', h5, ⟨h6, fun _ _ h => (nomatch h)⟩, h7⟩
  | env h1 h2 => exact h.env hc hf h1 h2.1 h2.2 fun snap h3 => by subst h3; exact h1
  | @spec c pc n w ds sc h1 h2 h3 h4 h5 h6 h7 =>
    subst h5
    have h8 := h7.resolve_right fun h => Bool.false_ne_true (h.1.symm.trans hS.stable)
    have hb : (u.ref.withRegs decl u.ctl).Beside ℓ (u'.ref.withRegs decl u'.ctl) :=
      ⟨by show ({ u'.ref with regOf := _ } : State) = _; rw [h.ref.same], h.ref.received, h.ref.prompted⟩
    have X := @CStep.spec code decl hw u' c _ n w ds sc (fun h => h1 (hfin h)) h2 (by rw [h.ref.same]; exact h3)
      (by rw [h.ref.same]; exact h4) rfl h6 (.inl ?_)
    · rw [pcs c, hdom, h.uarch, h.timeline] at X
      have hr := h.ref.apply_same (.spec c (u.ctl c).pc n (hw.timingCell (u.ref.dom c)) w sc ds)
        fun _ _ h => (nomatch h)
      exact ⟨_, _, X, ⟨rfl, fun _ _ h => (nomatch h)⟩, hr, h.ctl, rfl, rfl,
        h.told.apply (fun _ _ h => (nomatch h)) fun _ h => (nomatch h)⟩
    · rw [h.uarch, hdom, show u'.ref.clockTicks hw.isolated c = u.ref.clockTicks hw.isolated c by rw [h.ref.same]; rfl]
      exact hc.transient hh hb h.told h8 (h.ctl c)
  | @noise cell w h1 =>
    refine ⟨_, _, .noise h1, ⟨rfl, fun _ _ h => (nomatch h)⟩, h.ref, h.ctl, ?_, h.timeline, h.told⟩
    rw [h.uarch]
  | glitch _ h1 => exact (glitched h1).elim
  | glitchPc _ h1 => exact (glitched h1).elim
  | undSet _ h1 => cases hS.declared.symm.trans h1
  | undRegRead h1 => cases hS.declared.symm.trans h1
  | restore h1 => cases hS.onward.symm.trans h1
  | @clockJump c d h1 =>
    refine ⟨_, _, .clockJump h1, ⟨rfl, fun _ _ h => (nomatch h)⟩, h.ref, h.ctl, h.uarch, ?_, h.told⟩
    rw [h.timeline, hdom]
  | @physObsCF c pc nxt h1 h2 h3 =>
    exact ⟨_, _, .physObsCF h1 (h2.trans (pcs c).symm) h3, ⟨rfl, fun _ _ h => (nomatch h)⟩, h⟩

end Gabbro.Core.Ref
