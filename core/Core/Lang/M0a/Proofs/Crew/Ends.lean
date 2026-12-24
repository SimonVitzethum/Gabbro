module

public import Core.Lang.M0a.Proofs.Crew.Alive
public import Core.Lang.M0a.Proofs.Live.Quits
public import Core.Trusted.Goal.Legs2

/-
  Progress of a program of several contexts on machine A: every context executes only finitely many instructions before
  a crash, it can execute the next one unless it waits for one it started, and it comes to its end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v w : CSys} {c d : Ctx}

/-- An instruction can always be executed, but a wait for a context that has not ended; it is the last one of the
    context, or the context goes on. -/
theorem exec_can {s : State} {l : Ctl} {n : Nat} {tl : List (Ctx × Nat)} {i : Instr} (hi : CrewForm i)
    (hj : ∀ r, i = .join r → s.ended (l.reg r) = true) (he : s.ended c = false) :
    ∃ r m, Exec hw s c l n tl i r m ∧ ((∃ sh, r = some (.endCtx c sh)) ∨ (applyOpt s r).ended c = false) := by
  cases i with
  | const => exact ⟨_, _, .const _ _, .inr he⟩
  | arith => exact ⟨_, _, .arith _ _ _ _, .inr he⟩
  | jump => exact ⟨_, _, .jump _, .inr he⟩
  | branch r t =>
    by_cases h : l.reg r = 0
    · exact ⟨_, _, .branchNext _ _ h, .inr he⟩
    · exact ⟨_, _, .branchTaken _ _ h, .inr he⟩
  | free => exact ⟨_, _, .free _, .inr he⟩
  | ask => exact ⟨_, _, .ask _, .inr he⟩
  | take => exact ⟨_, _, .take _ _, .inr he⟩
  | msgPresent => exact ⟨_, _, .msgPresent _ _, .inr he⟩
  | msgPayload => exact ⟨_, _, .msgPayload _ _, .inr he⟩
  | assert => exact ⟨_, _, .assert _, .inr he⟩
  | stop => exact ⟨_, _, .stop, .inl ⟨_, rfl⟩⟩
  | load => exact ⟨_, _, .load _ _ _ _ _ _, .inr he⟩
  | store => exact ⟨_, _, .store _ _ _ _ _ _ _, .inr he⟩
  | allocS => exact ⟨_, _, .allocSFail _ _ _ _ _ _ _ _, .inr he⟩
  | send => exact ⟨_, _, .send _ _ _ _ _ _, .inr he⟩
  | spawn => exact ⟨_, _, .spawnFail _ _ _, .inr he⟩
  | join r => exact ⟨_, _, .join _ (hj r rfl), .inr he⟩
  | mark => exact ⟨_, _, .mark _, .inr he⟩
  | require => exact ⟨_, _, .require _, .inr he⟩
  | _ => exact hi.elim

/-- The event is an instruction of context `c`. -/
def ActOf (e : Option CEv) (c : Ctx) : Prop := ∃ r v d cell x rd, e = some (.act c r v d cell x rd)

theorem ActOf.calm {e : Option CEv} (h : ActOf e c) : ¬ Crash e := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rintro (h | h) <;> cases h

theorem ActOf.acts {e : Option CEv} (h : ActOf e c) (hs : CStep code decl hw u e v)
    (hf : ∀ i, code.instr (u.ctl c).pc = some i → CrewForm i) :
    ∃ i ev, u.ref.started c = true ∧ u.ref.ended c = false ∧ code.instr (u.ctl c).pc = some i ∧
      Acts code hw u i ev v c := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  cases hs with
  | @act _ i r l h1 h2 h3 h4 h5 h6 =>
    exact ⟨i, _, h3, h4, h5, _, u.ref.clockTicks hw.isolated c, _, i.readsArrival,
      exec_eq h6 (show upd u.ctl c l c = l from upd_self ..), rfl, rfl,
      fun hw => by cases h6 <;> first | exact hw | exact hf _ h5⟩

section

variable (hG : G.Ok code decl hw ρ t W)

include hG

theorem Rig.Alive.next (h : G.Alive code decl hw see u) {e : Option CEv} (hs : CStep code decl hw u e v) :
    ∃ see', G.Alive code decl hw see' v := ⟨_, (h.step hG hs).1⟩

variable (hcf : ∀ {n i}, code.instr n = some i → CrewForm i)

include hcf

/-- No context relies on the place of a lock. -/
theorem Rig.Ok.giftless {c : Ctx} (hm : c ∈ G.crew) : G.gifts c = [] := by
  refine Classical.byContradiction fun h => ?_
  obtain ⟨n, on, k, hk⟩ := hG.ok.gate c hm h
  have h1 := hG.ok.holding c hm
  rw [hk] at h1
  exact hcf h1.1

omit hG hcf in
/-- No context waits at a gate. -/
theorem Rig.Ok.past (hG : G.Ok code decl hw ρ t W) (hcf : ∀ {n i}, code.instr n = some i → CrewForm i) {w : CSys}
    {tr : Ctx → List Exchange} {c : Ctx} (hc : Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see)
    (hs : u.ref.started c = true) : ¬ G.AtGate tr c :=
  fun hg => let ⟨_, h⟩ := hc.at_gate hG.ok hs hg; hcf h

theorem Rig.Alive.hop (h : G.Alive code decl hw see u) {e : Option CEv} (hs : CStep code decl hw u e v)
    (hn : ¬ Crash e) (hc : u.ref.started c = true) :
    v.ref.started c = true ∧ ∃ n ev, Walk code decl hw c .many n u ev v := by
  obtain ⟨_, _, hs', _⟩ := h.seg
  exact hs'.hop hG.ok hG.calm hs hn hc (hG.giftless hcf (hs'.member c hc))

omit hcf in
theorem Rig.Alive.world (h : G.Alive code decl hw see u) : World decl hw.pageWords u.ref .many := by
  obtain ⟨_, _, hs, _⟩ := h.seg
  exact hs.world

/-- A step of another context leaves a context where it is. -/
theorem Rig.Alive.still (h : G.Alive code decl hw see u) {e : Option CEv} (hs : CStep code decl hw u e v)
    (hn : ¬ Crash e) (ha : ¬ ActOf e c) (hc : u.ref.started c = true) :
    v.ctl c = u.ctl c ∧ v.ref.ended c = u.ref.ended c := by
  obtain ⟨_, _, hseg, _⟩ := h.seg
  rcases step_split hG.calm hs hn with ⟨h1, h2, _⟩ | ⟨d, i, r, a, e', cell, y, rd, rfl, hme, h3, h4, h5, h6, h7, _⟩
  · exact ⟨(h2 c).resolve_right fun ⟨_, _, h⟩ => ha h,
    (h1 c .many (hG.ok.inside c (hseg.member c hc)) hseg.world).ended⟩
  · have hcd : c ≠ d := fun h => ha ⟨_, _, _, _, _, _, by rw [h]⟩
    obtain ⟨_, h8, _, _, h9⟩ := hseg.act hG.ok hG.calm h3 h4 h5 h6
    exact ⟨h7 c hcd, ((h8 c hcd fun l hl => by
      exact (h9 l c hl).2.2.2.2.2.1.2.1 (hG.giftless hcf (hseg.member c hc))).1 hc).ended⟩

/-- Every run without a crash has only finitely many instructions of a started context. -/
theorem Rig.Alive.halts (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) :
    Halts code decl hw c .many u := by
  obtain ⟨w, tr, hs, _⟩ := h.seg
  have hm := hs.member c hc
  obtain ⟨n, x, h1, h2, _, h4⟩ := hs.walk c hc (hG.past hcf hs hc)
  refine Halts.walk ?_ h4
  exact lines_halts hG.calm (hG.ok.inside c hm) hG.ok.names (G.tree c) (hG.stops c hm) (hG.ok.holding c hm)
    (hG.ok.regs c hm) (hG.ok.lawful c hm (h1.new ρ)) (h1.whole h2.1 h2.2 ρ W _) h1.pc fun S x tr hS _ _ =>
      (hG.ok.ends c hm hS).elim

/-- A context that has not ended is at an instruction; if it is a wait, then for a started context below it. -/
theorem Rig.Alive.at_ (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) (he : u.ref.ended c = false) :
    ∃ i, code.instr (u.ctl c).pc = some i ∧ CrewForm i ∧ ∀ r, i = .join r →
      u.ref.started ((u.ctl c).reg r) = true ∧ G.depth ((u.ctl c).reg r) < G.depth c := by
  obtain ⟨w, tr, hs, _⟩ := h.seg
  obtain ⟨hm, hnew, h1⟩ := hs.stand hG.ok hG.calm hc (hG.past hcf hs hc)
  obtain ⟨_, hl⟩ := h1.lines
  rcases h1 with ⟨h1, _⟩ | ⟨S, hu, ⟨⟨i, h2, h3⟩, _⟩ | ⟨a, h2, h3⟩⟩
  · rw [he] at h1
    cases h1
  · exact ⟨i, h2, hcf h2, fun r hr => by rw [hr] at h3; exact h3.elim⟩
  · refine ⟨_, h3, hcf h3, fun r hr => ?_⟩
    cases a with
    | more x on =>
      cases x with
      | join x =>
        cases hr
        have h4 := hG.ok.waits c hm hnew h2
        rw [← hu.1.num x (hG.ok.regs c hm x (h2.regs x (.head _)))] at h4
        exact ⟨hs.on h4, ((hG.ok.once c hm hnew hl).2 _ h4).2.2⟩
      | _ => cases hr
    | _ => cases hr

/-- A context that has not ended and does not wait for one that has not ended can execute its next instruction, and
    ends with it or goes on. -/
theorem Rig.Alive.can (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) (he : u.ref.ended c = false)
    (hj : ∀ r, code.instr (u.ctl c).pc = some (.join r) → u.ref.ended ((u.ctl c).reg r) = true) :
    ∃ r v d cell x rd t, CStep code decl hw u (some (.act c r v d cell x rd)) t ∧
      ((∃ sh, r = some (.endCtx c sh)) ∨ t.ref.ended c = false) := by
  obtain ⟨_, _, hs, _⟩ := h.seg
  have ho := hG.ok.inside c (hs.member c hc)
  obtain ⟨i, hi, hf, _⟩ := h.at_ hG hcf hc he
  have hnf : ¬ CodeFinal decl u := fun hf => by
    have := hf c hc ho
    rw [he] at this
    cases this
  obtain ⟨r, m, hx, h1⟩ := exec_can (hw := hw) (s := u.ref) (l := (u.ctl c).atJoin code)
    (n := hw.dur i (u.uarch (hw.timingCell (u.ref.dom c))) (ctlView u.ref (u.ctl c) i))
    (tl := u.ref.clockTicks hw.isolated c) hf (fun r hr => hj r (by rw [hi, hr])) he
  exact ⟨_, _, _, _, _, _, _, .act hnf ho hc he hi hx, h1⟩

/-- Steps of other contexts leave a context where it is. -/
theorem Rig.Alive.others {es : List (Option CEv)} (hr : ReachesBy (CStep code decl hw) u es v) :
    ∀ {see}, G.Alive code decl hw see u → u.ref.started c = true → (∀ e ∈ es, ∃ d, ActOf e d ∧ d ≠ c) →
      (∃ see', G.Alive code decl hw see' v) ∧ v.ref.started c = true ∧ v.ctl c = u.ctl c ∧
        v.ref.ended c = u.ref.ended c ∧ ∃ n ev, Walk code decl hw c .many n u ev v := by
  induction hr with
  | refl => exact fun h hc _ => ⟨⟨_, h⟩, hc, rfl, rfl, _, _, .refl _⟩
  | cons e hs _ ih =>
    intro see h hc ha
    obtain ⟨d, h1, h2⟩ := ha e List.mem_cons_self
    obtain ⟨_, h3⟩ := h.next hG hs
    obtain ⟨h4, _, _, h5⟩ := h.hop hG hcf hs h1.calm hc
    have hne : ¬ ActOf e c := fun h => by
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h1
      obtain ⟨_, _, _, _, _, _, h⟩ := h
      injection h with h
      injection h with h
      exact h2 h
    obtain ⟨h6, h7⟩ := h.still hG hcf hs h1.calm hne hc
    obtain ⟨h8, h9, h10, h11, _, _, h12⟩ := ih h3 h4 fun e he => ha e (List.mem_cons_of_mem _ he)
    obtain ⟨_, h13⟩ := h5.trans h12
    exact ⟨h8, h9, h10.trans h6, h11.trans h7, _, _, h13⟩

/-- Every started context can come to its end without a crash and without a fault, by steps of it and of those below
    it. -/
theorem Rig.Alive.goesOn : ∀ (n : Nat) {c : Ctx} {see : Ctx → List Nat} {u : CSys}, G.depth c = n →
    G.Alive code decl hw see u → u.ref.started c = true → u.ref.ended c = false →
    ∃ es w sh v d cell x rd t, ReachesBy (CStep code decl hw) u es w ∧
      (∀ e ∈ es, ∃ d, ActOf e d ∧ G.depth d ≤ n) ∧
      CStep code decl hw w (some (.act c (some (.endCtx c sh)) v d cell x rd)) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n deep =>
    intro c see u hd h hc
    have hq := h.halts hG hcf hc
    induction hq generalizing see with
    | intro u _ ih =>
      intro he
      -- first the context it waits for ends
      obtain ⟨es, y, h1, h2, h3⟩ : ∃ es y, ReachesBy (CStep code decl hw) u es y ∧
          (∀ e ∈ es, ∃ d, ActOf e d ∧ G.depth d < n) ∧
          ∀ r, code.instr (u.ctl c).pc = some (.join r) → y.ref.ended ((u.ctl c).reg r) = true := by
        obtain ⟨i, hi, _, hj⟩ := h.at_ hG hcf hc he
        by_cases hx : ∃ r, i = .join r ∧ u.ref.ended ((u.ctl c).reg r) = false
        · obtain ⟨r, rfl, hx⟩ := hx
          obtain ⟨h1, h2⟩ := hj r rfl
          obtain ⟨es, w, sh, v, d, cell, x, rd, t, h3, h4, h5⟩ := deep _ (hd ▸ h2) rfl h h1 hx
          refine ⟨es ++ [_], t, reachesBy_append h3 (.cons _ h5 (.refl t)), fun e he => ?_, fun q hq => ?_⟩
          · rcases List.mem_append.mp he with he | he
            · obtain ⟨d, h6, h7⟩ := h4 e he
              exact ⟨d, h6, Nat.lt_of_le_of_lt h7 (hd ▸ h2)⟩
            · rw [List.mem_singleton.mp he]
              exact ⟨_, ⟨_, _, _, _, _, _, rfl⟩, hd ▸ h2⟩
          · rw [hi] at hq
            cases hq
            cases h5
            exact if_pos rfl
        · refine ⟨[], u, .refl u, fun _ h => (by cases h), fun r hr => ?_⟩
          rw [hi] at hr
          cases hr
          exact (Bool.eq_false_or_eq_true _).resolve_right fun h => hx ⟨r, rfl, h⟩
      obtain ⟨⟨_, h4⟩, h5, h6, h7, _, _, h8⟩ := Rig.Alive.others hG hcf h1 h hc fun e he =>
        let ⟨d, h4, h5⟩ := h2 e he; ⟨d, h4, fun h => Nat.lt_irrefl _ (hd ▸ h ▸ h5)⟩
      have low : ∀ e ∈ es, ∃ d, ActOf e d ∧ G.depth d ≤ n := fun e he =>
        let ⟨d, h, h'⟩ := h2 e he; ⟨d, h, Nat.le_of_lt h'⟩
      obtain ⟨r, v, d, cell, x, rd, t, h9, ⟨sh, rfl⟩ | h10⟩ := h4.can hG hcf h5 (h7.trans he) (by rw [h6]; exact h3)
      · exact ⟨es, y, sh, v, d, cell, x, rd, t, h1, low, h9⟩
      · have ha : ActOf (some (.act c r v d cell x rd)) c := ⟨_, _, _, _, _, _, rfl⟩
        obtain ⟨i, ev, _, h11, h12, h13⟩ := ha.acts h9 fun _ => hcf
        obtain ⟨_, h14⟩ := h4.next hG h9
        obtain ⟨es', w, sh, v', d', cell', x', rd', t', h15, h16, h17⟩ :=
          ih t ⟨_, _, y, i, ev, h8, h11, h12, h13⟩ h14 (h4.hop hG hcf h9 ha.calm h5).1 h10
        refine ⟨es ++ _ :: es', w, sh, v', d', cell', x', rd', t', reachesBy_append h1 (.cons _ h9 h15),
            fun e he => ?_, h17⟩
        rcases List.mem_append.mp he with he | he
        · exact low e he
        · rcases List.mem_cons.mp he with rfl | he
          · exact ⟨c, ha, Nat.le_of_eq hd⟩
          · exact h16 e he

section fair

variable {state : Nat → CSys} {label : Nat → Option CEv} {N : Nat}

variable (hr : ∀ n, CStepOrWait code decl hw (state n) (label n) (state (n + 1)))
  (hN : ∀ m, N ≤ m → ¬ Crash (label m)) (hs : ∀ n, ∃ see, G.Alive code decl hw see (state n))

include hr hN hs

/-- After the last crash a started context goes its way: it stays started. -/
theorem Rig.far (n k : Nat) (hn : N ≤ n) (hc : (state n).ref.started c = true) :
    (state (n + k)).ref.started c = true ∧ ∃ l tr, Walk code decl hw c .many l (state n) tr (state (n + k)) := by
  induction k with
  | zero => exact ⟨hc, 0, [], .refl _⟩
  | succ k ih =>
    obtain ⟨h0, l, tr, h1⟩ := ih
    rcases hr (n + k) with h2 | ⟨_, h2⟩
    · obtain ⟨_, h3⟩ := hs (n + k)
      obtain ⟨h4, _, _, h5⟩ := h3.hop hG hcf h2 (hN _ (Nat.le_trans hn (Nat.le_add_right _ _))) h0
      obtain ⟨l', h6⟩ := h1.trans h5
      exact ⟨h4, l', _, h6⟩
    · rw [← Nat.add_assoc, h2]
      exact ⟨h0, l, tr, h1⟩

/-- Where a context does nothing it stays where it is. -/
theorem Rig.rests (n k : Nat) (hn : N ≤ n) (hc : (state n).ref.started c = true)
    (ha : ∀ j, n ≤ j → j < n + k → ¬ ActsAt label j c) : (state (n + k)).ctl c = (state n).ctl c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih := ih fun j h1 h2 => ha j h1 (Nat.lt_succ_of_lt h2)
    rcases hr (n + k) with h2 | ⟨_, h2⟩
    · obtain ⟨_, h3⟩ := hs (n + k)
      exact (h3.still hG hcf h2 (hN _ (Nat.le_trans hn (Nat.le_add_right _ _)))
        (ha _ (Nat.le_add_right _ _) (Nat.lt_succ_self _)) (Rig.far hG hcf hr hN hs n k hn hc).1).1.trans ih
    · rw [← Nat.add_assoc, h2]
      exact ih

/-- Every fair run without a crash from some step on comes to the end of every context that has started. -/
theorem Rig.ends (hf : FairRun code decl hw state label) : ∀ (k : Nat) {c : Ctx} {n : Nat}, G.depth c = k → N ≤ n →
    (state n).ref.started c = true → ∃ m, n ≤ m ∧ (state m).ref.ended c = true := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k deep =>
    intro c n hk hn hc
    have go : ∀ u, Halts code decl hw c .many u → ∀ n, N ≤ n → state n = u → u.ref.started c = true →
        ∃ m, n ≤ m ∧ (state m).ref.ended c = true := by
      intro u hq
      induction hq with
      | intro u _ ih =>
        intro n hn hu hc
        rw [← hu] at hc
        by_contra hne
        have hall : ∀ m, n ≤ m → (state m).ref.ended c = false := fun m hm =>
          Bool.not_eq_true _ ▸ fun h => hne ⟨m, hm, h⟩
        have far := fun j => Rig.far hG hcf hr hN hs n j hn hc
        have started : ∀ m, n ≤ m → (state m).ref.started c = true := fun m hm => by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
          exact (far j).1
        obtain ⟨m, hm, r, v, d, cell, x, rd, hl⟩ := hf.2.1 c (by rw [Hw.fairTo, hG.calm.delivers]; rfl) (fun l => by
          let a := max l n
          have ha : n ≤ a := Nat.le_max_right _ _
          obtain ⟨_, h1⟩ := hs a
          obtain ⟨i, hi, _, hj⟩ := h1.at_ hG hcf (started a ha) (hall a ha)
          by_cases hx : ∃ r, i = .join r
          · obtain ⟨r, rfl⟩ := hx
            obtain ⟨h2, h3⟩ := hj r rfl
            obtain ⟨m, h4, h5⟩ := deep _ (hk ▸ h3) rfl (Nat.le_trans hn ha) h2
            by_cases hact : ∃ j, a ≤ j ∧ j < m ∧ ActsAt label j c
            · obtain ⟨j, h6, _, r, v, d, cell, x, rd, h7⟩ := hact
              refine ⟨j, Nat.le_trans (Nat.le_max_left _ _) h6, r, v, d, cell, x, rd, state (j + 1), ?_⟩
              rcases hr j with h8 | ⟨h8, _⟩
              · rw [← h7]
                exact h8
              · rw [h7] at h8
                cases h8
            · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h4
              have h6 := Rig.rests hG hcf hr hN hs a b (Nat.le_trans hn ha) (started a ha) fun j h7 h8 h9 =>
                hact ⟨j, h7, h8, h9⟩
              obtain ⟨_, h7⟩ := hs (a + b)
              have hab := Nat.le_trans ha (Nat.le_add_right a b)
              obtain ⟨r', v, d, cell, x, rd, t, h8, _⟩ := h7.can hG hcf (started _ hab) (hall _ hab) fun q hq => by
                rw [h6, hi] at hq
                cases hq
                rw [h6]
                exact h5
              exact ⟨a + b, Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _), r', v, d, cell, x, rd, t, h8⟩
          · obtain ⟨r', v, d, cell, x, rd, t, h8, _⟩ := h1.can hG hcf (started a ha) (hall a ha) fun q hq => by
              rw [hi] at hq
              cases hq
              exact (hx ⟨_, rfl⟩).elim
            exact ⟨a, Nat.le_max_left _ _, r', v, d, cell, x, rd, t, h8⟩) n
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
        obtain ⟨h0, l, tr, h1⟩ := far j
        have h2 : CStep code decl hw (state (n + j)) (label (n + j)) (state (n + j + 1)) := by
          rcases hr (n + j) with h2 | ⟨h2, _⟩
          · exact h2
          · rw [hl] at h2
            cases h2
        obtain ⟨i, ev, _, h3, h4, h5⟩ := ActOf.acts ⟨r, v, d, cell, x, rd, hl⟩ h2 fun _ => hcf
        obtain ⟨m, h6, h7⟩ := ih _ ⟨l, tr, _, i, ev, hu ▸ h1, h3, h4, h5⟩ (n + j + 1) (by omega) rfl
            (started _ (by omega))
        exact hne ⟨m, by omega, h7⟩
    obtain ⟨_, h⟩ := hs n
    exact go _ (h.halts hG hcf hc) n hn rfl hc

end fair

end

end Gabbro.Core.Lang.M0a
