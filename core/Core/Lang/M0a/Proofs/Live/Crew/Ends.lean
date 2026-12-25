module

public import Core.Lang.M0a.Proofs.Live.Crew.Able
public import Core.Lang.M0a.Proofs.Live.Quits

/-
  Progress of a program of several contexts on machine A, with its starts and its locks: the contexts execute only
  finitely many instructions before a crash, and as long as one has not ended some context can go on. So every one comes
  to its end.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core.AB (ticket_upd_other ticket_upd_hit)

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat}
  {see : Ctx → List Nat} {u v w : CSys} {c d : Ctx}

/-- The event is an instruction of context `c`. -/
def ActOf (e : Option CEv) (c : Ctx) : Prop := ∃ r v d cell x rd, e = some (.act c r v d cell x rd)

theorem ActOf.calm {e : Option CEv} (h : ActOf e c) : ¬ Crash e := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rintro (h | h) <;> cases h

/-- What an instruction of a context is. -/
theorem ActOf.takes {e : Option CEv} (h : ActOf e c) (hs : CStep code decl hw u e v) :
    ∃ i r, (∃ a d cell x rd, e = some (.act c r a d cell x rd)) ∧ u.ref.started c = true ∧ u.ref.ended c = false ∧
      code.instr (u.ctl c).pc = some i ∧ ∃ d tl rd, Exec hw u.ref c ((u.ctl c).atJoin code) d tl i r (v.ctl c) ∧
        v.ref = Step.apply (applyOpt u.ref r) (.tick c d rd) := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  cases hs with
  | @act _ i r l h1 h2 h3 h4 h5 h6 =>
    exact ⟨i, _, ⟨_, _, _, _, _, rfl⟩, h3, h4, h5, _, u.ref.clockTicks hw.isolated c, i.readsArrival,
      exec_eq h6 (show upd u.ctl c l c = l from upd_self ..), rfl⟩

/-- Only the contexts draw tickets and use them up. -/
theorem still_ticket (hc : Calm decl hw) {e : Option CEv} (hs : CStep code decl hw u e v) (hn : ¬ Crash e)
    (ha : ∀ c, ¬ ActOf e c) : v.ref.ticket = u.ref.ticket := by
  have ff : ∀ {b : Bool}, b = true → b = false → False := fun h h' => by rw [h] at h'; cases h'
  cases hs with
  | act => exact absurd ⟨_, _, _, _, _, _, rfl⟩ (ha _)
  | env h1 h2 => exact outside_ticket (fun h => hn (.inl (by rw [h]))) (fun h => hn (.inr (by rw [h]))) h1
  | spec | noise | clockJump | undRegRead | physObsCF => rfl
  | glitch _ h | glitchPc _ h =>
    rcases h with h | h
    · exact (ff h hc.cpuFaults).elim
    · exact (ff hc.stable h).elim
  | undSet _ h => exact (ff hc.undeclared h).elim
  | restore h => exact (ff hc.restore h).elim

/-- `x` is a state of a run without a crash from the start `w` on, with the exchanges of its contexts. -/
def Rig.Runs (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (w : CSys) (x : CSys × (Ctx → List Exchange)) : Prop :=
  ∃ see, Crew G.toTeam (· ∈ G.crew) code decl hw w x.1 x.2 see

/-- Context `c` has started and came through the gate, if it has to. -/
def Rig.Past (G : Rig) (x : CSys × (Ctx → List Exchange)) (c : Ctx) : Prop :=
  x.1.ref.started c = true ∧ ¬ G.AtGate x.2 c

/-- Context `c` executes an instruction in a run from `x` to `y`, or comes through the gate. -/
def Rig.Does (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (w : CSys) (c : Ctx)
    (y x : CSys × (Ctx → List Exchange)) : Prop :=
  G.Runs code decl hw w y ∧ G.Past y c ∧ (G.Past x c → Ahead code decl hw c .many y.1 x.1)

open Classical in
/-- How many contexts of the program wait for no lock. -/
noncomputable def Rig.idle (G : Rig) (s : State) : Nat :=
  (G.crew.map fun c => if ∀ l, s.ticket c l = none then 1 else 0).sum

/-- The order in which the runs of a program go down. -/
def Rig.Down (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (w : CSys) :
    CSys × (Ctx → List Exchange) → CSys × (Ctx → List Exchange) → Prop :=
  Sinks (G.Does code decl hw w) G.crew fun x => G.idle x.1.ref

section

variable (hG : G.Ok code decl hw ρ t W)

include hG

theorem Rig.Alive.next (h : G.Alive code decl hw see u) {e : Option CEv} (hs : CStep code decl hw u e v) :
    ∃ see', G.Alive code decl hw see' v := ⟨_, (h.step hG hs).1⟩

/-- Every run without a crash has only finitely many instructions of a context that came through the gate. -/
theorem Rig.Runs.halts {x : CSys × (Ctx → List Exchange)} (h : G.Runs code decl hw w x) (hc : G.Past x c) :
    Halts code decl hw c .many x.1 := by
  obtain ⟨see, hs⟩ := h
  have hm := hs.member c hc.1
  obtain ⟨n, y, h1, h2, _, h4⟩ := hs.walk c hc.1 hc.2
  refine Halts.walk ?_ h4
  exact lines_halts hG.calm (hG.ok.inside c hm) hG.ok.names (G.tree c) (hG.stops c hm) (hG.ok.holding c hm)
    (hG.ok.regs c hm) (hG.ok.lawful c hm (h1.new ρ)) (h1.whole h2.1 h2.2 ρ W _) h1.pc fun S x tr hS _ _ =>
      (hG.ok.ends c hm hS).elim

/-- Each context does only finitely many steps. -/
theorem Rig.Runs.acc {x : CSys × (Ctx → List Exchange)} (h : G.Runs code decl hw w x) (c : Ctx) :
    Acc (G.Does code decl hw w c) x := by
  have key : ∀ s, Halts code decl hw c .many s → ∀ x : CSys × (Ctx → List Exchange), x.1 = s → G.Past x c →
      Acc (G.Does code decl hw w c) x := by
    intro s hs
    induction hs with
    | intro s _ ih =>
      intro x hx hp
      exact .intro _ fun y ⟨_, h2, h3⟩ => ih y.1 (hx ▸ h3 hp) y rfl h2
  by_cases hp : G.Past x c
  · exact key _ (h.halts hG hp) x rfl hp
  · exact .intro _ fun y ⟨h1, h2, _⟩ => key _ (h1.halts hG h2) y rfl h2

theorem Rig.Runs.down {x : CSys × (Ctx → List Exchange)} (h : G.Runs code decl hw w x) :
    Acc (G.Down code decl hw w) x := acc_sinks _ fun c _ => h.acc hG c

/-- A step but a crash: who started stays started, who came through the gate stays past it, and no context may do more
    than before. -/
theorem Rig.Runs.after {tr : Ctx → List Exchange} (h : G.Runs code decl hw w (u, tr)) {e : Option CEv}
    (hs : CStep code decl hw u e v) (hn : ¬ Crash e) : ∃ tr', G.Runs code decl hw w (v, tr') ∧
      (∀ c, G.AtGate tr' c → G.AtGate tr c) ∧ (∀ c, u.ref.started c = true → v.ref.started c = true) ∧
      NoMore (G.Does code decl hw w) G.crew (v, tr') (u, tr) := by
  obtain ⟨see, h⟩ := h
  obtain ⟨tr', h1, h2⟩ := h.step hG.ok hG.calm hs hn
  have h3 : ∀ c, G.AtGate tr' c → G.AtGate tr c := fun c hg => by
    refine ⟨hg.1, ?_⟩
    rcases h2 with ⟨rfl, _⟩ | ⟨d, _, ev, _, _, _, _, rfl, _⟩
    · exact hg.2
    · have hg := hg.2
      rw [upd] at hg
      split at hg
      · rename_i hcd
        rw [hcd]
        exact (List.append_eq_nil_iff.mp hg).1
      · exact hg
  refine ⟨tr', ⟨_, h1⟩, h3, fun c hc => ?_, fun c _ z ⟨g1, g2, g3⟩ => ⟨g1, g2, fun hp => ?_⟩⟩
  · rcases step_split hG.calm hs hn with ⟨_, _, _, h4, _⟩ | ⟨d, i, r, a, e', cell, y, rd, _, _, _, _, _, _, _, ⟨g, tl, hx⟩, h7⟩
    · rw [h4]
      exact hc
    · rw [h7]
      exact (exec_started hx c).mpr (.inl hc)
  · obtain ⟨h4, n, ev, h5⟩ := h.hop hG.ok hG.calm hs hn hp.1 hp.2
    obtain ⟨m, tr2, y, i, ev', h6, h7⟩ := g3 ⟨h4, fun hg => hp.2 (h3 c hg)⟩
    obtain ⟨k, h8⟩ := h5.trans h6
    exact ⟨k, _, y, i, ev', h8, h7⟩

/-- Every instruction of a context brings the run nearer to its end. -/
theorem Rig.Runs.act {tr : Ctx → List Exchange} (h : G.Runs code decl hw w (u, tr)) (ha : G.Alive code decl hw see u)
    {e : Option CEv} (hs : CStep code decl hw u e v) (hd : ActOf e d) : ∃ tr', G.Runs code decl hw w (v, tr') ∧
      (∀ c, u.ref.started c = true → v.ref.started c = true) ∧ G.Down code decl hw w (v, tr') (u, tr) := by
  obtain ⟨tr', h1, h2, h3, h4⟩ := h.after hG hs hd.calm
  obtain ⟨i, r, _, g1, g2, g3, n, tl, rd, g4, g5⟩ := hd.takes hs
  obtain ⟨see1, h⟩ := h
  have hm := h.member d g1
  refine ⟨tr', h1, h3, h4, ?_⟩
  by_cases hw' : Waits r
  · classical
    refine .inr ?_
    generalize v.ctl d = l at g4
    cases r with
    | none => exact hw'.elim
    | some r =>
      cases r with
      | lockWait d' k =>
        cases g4 with
        | lockWait _ m g6 =>
          have hv : v.ref.ticket = upd u.ref.ticket d (upd (u.ref.ticket d) k (some (u.ref.nextTicket k))) := by
            rw [g5]; rfl
          have h1 : ¬ ∀ l, v.ref.ticket d l = none := fun hx => by
            have := hx k
            rw [hv, ticket_upd_hit] at this
            cases this
          have h2 : ∀ l, u.ref.ticket d l = none := fun l => by
            cases ht : u.ref.ticket d l with
            | none => rfl
            | some n =>
              obtain ⟨m', hm'⟩ := ha.ticks d l n ht
              rw [g3] at hm'
              cases hm'
              exact ht.symm.trans g6
          refine sum_less (fun a _ => ?_) ⟨d, hm, ?_⟩
          · show (if ∀ l, v.ref.ticket a l = none then 1 else 0) ≤ if ∀ l, u.ref.ticket a l = none then 1 else 0
            by_cases hx : a = d
            · rw [hx, ite_eq_right h1]
              exact Nat.zero_le _
            · rw [show v.ref.ticket a = u.ref.ticket a by rw [hv]; exact upd_other _ _ hx]
              exact Nat.le_refl _
          · show (if ∀ l, v.ref.ticket d l = none then 1 else 0) < if ∀ l, u.ref.ticket d l = none then 1 else 0
            rw [ite_eq_right h1, ite_eq_left h2]
            exact Nat.one_pos
      | _ => exact hw'.elim
  · refine .inl ⟨d, hm, h1, ⟨h3 d g1, fun hg => ?_⟩, fun _ => ⟨0, [], u, i, _, .refl u, g2, g3, n, tl, r, rd, g4, g5,
      rfl, hw'⟩⟩
    obtain ⟨m, hi⟩ := h.at_gate hG.ok g1 (h2 d hg)
    rw [g3] at hi
    cases hi
    obtain ⟨see2, h1⟩ := h1
    have hf := ((h1.idle d (.inr hg)).2 hm).1
    generalize v.ctl d = l at g4
    cases g4 with
    | lockWait => exact hw' trivial
    | lock =>
      refine hf.locks 0 m ?_
      show v.ref.locks 0 = _
      rw [g5]
      show (if (0 : Nat) = 0 then some (d, m) else u.ref.locks 0) = some (d, m)
      exact ite_eq_left rfl

/-- Every started context can come to its end without a crash and without a fault, by steps of the contexts. -/
theorem Rig.Alive.goesOn (h : G.Alive code decl hw see u) (hc : u.ref.started c = true) (he : u.ref.ended c = false) :
    ∃ es w sh v d cell x rd t, ReachesBy (CStep code decl hw) u es w ∧ (∀ e ∈ es, ∃ d, ActOf e d) ∧
      CStep code decl hw w (some (.act c (some (.endCtx c sh)) v d cell x rd)) t := by
  obtain ⟨w, tr, hr⟩ : ∃ w tr, G.Runs code decl hw w (u, tr) :=
    have ⟨w, tr, hs, _⟩ := h.seg
    ⟨w, tr, _, hs⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (u, tr) := ⟨_, rfl⟩
  have hd := hr.down hG
  rw [← hx] at hd
  induction hd generalizing u tr see with
  | intro x _ ih =>
    subst hx
    obtain ⟨_, hs⟩ := id hr
    obtain ⟨d, hd⟩ := h.able hG hc he
    obtain ⟨r, a, n, cell, y, rd, v, h1⟩ := hd.step (hw := hw) (hG.ok.inside d (hs.member d hd.started))
    have ha : ActOf (some (.act d r a n cell y rd)) d := ⟨_, _, _, _, _, _, rfl⟩
    obtain ⟨tr', h2, h3, h4⟩ := hr.act hG h h1 ha
    obtain ⟨_, h5⟩ := h.next hG h1
    obtain ⟨i, r', ⟨_, _, _, _, _, h6⟩, _, _, h7, _, _, _, h8, h9⟩ := ha.takes h1
    cases h6
    rcases exec_ended h8 (hG.ok.form h7) c with h10 | ⟨rfl, sh, rfl⟩
    · obtain ⟨es, x, sh, a', n', cell', y', rd', t, k1, k2, k3⟩ := ih (v, tr') h4 h5 (h3 c hc)
        (by rw [h9]; exact h10.trans he) tr' h2 rfl
      refine ⟨_ :: es, x, sh, a', n', cell', y', rd', t, .cons _ h1 k1, fun e he => ?_, k3⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨d, ha⟩
      · exact k2 e he
    · exact ⟨[], u, sh, a, n, cell, y, rd, v, .refl u, fun _ he => absurd he List.not_mem_nil, h1⟩

section fair

variable {state : Nat → CSys} {label : Nat → Option CEv} {N : Nat}

variable (hr : ∀ n, CStepOrWait code decl hw (state n) (label n) (state (n + 1)))
  (hN : ∀ m, N ≤ m → ¬ Crash (label m)) (hs : ∀ n, ∃ see, G.Alive code decl hw see (state n))

include hr hN hs

/-- While no context executes an instruction the run gets no farther from its end. -/
theorem Rig.rests {tr : Ctx → List Exchange} {n : Nat} (hn : N ≤ n) (h : G.Runs code decl hw w (state n, tr)) :
    ∀ k, (∀ j, n ≤ j → j < n + k → ∀ d, ¬ ActOf (label j) d) → ∃ tr', G.Runs code decl hw w (state (n + k), tr') ∧
      (∀ c, (state n).ref.started c = true → (state (n + k)).ref.started c = true) ∧
      NoMore (G.Does code decl hw w) G.crew (state (n + k), tr') (state n, tr) ∧
      (state (n + k)).ref.ticket = (state n).ref.ticket
  | 0, _ => ⟨tr, h, fun _ => id, fun _ _ _ => id, rfl⟩
  | k + 1, hq => by
    obtain ⟨tr1, h1, h2, h3, h4⟩ := Rig.rests hn h k fun j g1 g2 => hq j g1 (Nat.lt_succ_of_lt g2)
    rcases hr (n + k) with h5 | ⟨_, h5⟩
    · have hc := hN (n + k) (Nat.le_trans hn (Nat.le_add_right _ _))
      obtain ⟨tr2, g1, _, g2, g3⟩ := h1.after hG h5 hc
      exact ⟨tr2, g1, fun c hc => g2 c (h2 c hc), g3.trans h3,
        (still_ticket hG.calm h5 hc (hq _ (Nat.le_add_right _ _) (Nat.lt_succ_self _))).trans h4⟩
    · rw [← Nat.add_assoc, h5]
      exact ⟨tr1, h1, h2, h3, h4⟩

/-- Every fair run without a crash from some step on comes to the end of every context that has started. -/
theorem Rig.ends (hf : FairRun code decl hw state label) {n : Nat} (hn : N ≤ n)
    (hc : (state n).ref.started c = true) : ∃ m, n ≤ m ∧ (state m).ref.ended c = true := by
  classical
  obtain ⟨w, tr, h⟩ : ∃ w tr, G.Runs code decl hw w (state n, tr) :=
    have ⟨_, h⟩ := hs n
    have ⟨w, tr, h, _⟩ := h.seg
    ⟨w, tr, _, h⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (state n, tr) := ⟨_, rfl⟩
  have hd := h.down hG
  rw [← hx] at hd
  induction hd generalizing n tr with
  | intro x _ ih =>
    subst hx
    by_contra hne
    have hall : ∀ m, n ≤ m → (state m).ref.ended c = false := fun m hm =>
      Bool.not_eq_true _ ▸ fun h => hne ⟨m, hm, h⟩
    -- some context executes an instruction
    have busy : ∃ m, n ≤ m ∧ ∃ d, ActOf (label m) d := by
      by_contra hno
      have quiet : ∀ m, n ≤ m → ∀ d, ¬ ActOf (label m) d := fun m hm d hd => hno ⟨m, hm, d, hd⟩
      obtain ⟨b, hb⟩ := bound_all (P := fun d m => ¬ Enabled code decl hw (state m) d) G.crew fun d _ => by
        by_contra h1
        obtain ⟨m, hm, h2⟩ := hf.2.1 d (by rw [Hw.fairTo, hG.calm.delivers]; rfl) (fun l => by
          by_contra h2
          exact h1 ⟨l, fun m hm he => h2 ⟨m, hm, he⟩⟩) n
        exact quiet m hm d h2
      obtain ⟨k, hk⟩ : ∃ k, max b n = n + k := Nat.exists_eq_add_of_le (Nat.le_max_right _ _)
      obtain ⟨_, _, h1, _⟩ := Rig.rests hG hr hN hs hn h k fun j hj _ => quiet j hj
      obtain ⟨_, h2⟩ := hs (n + k)
      obtain ⟨d, h3⟩ := h2.able hG (h1 c hc) (hall _ (Nat.le_add_right _ _))
      obtain ⟨_, _, h4, _⟩ := h2.seg
      have hm := h4.member d h3.started
      exact hb d hm (n + k) (hk ▸ Nat.le_max_left _ _) (h3.step (hG.ok.inside d hm))
    obtain ⟨m, ⟨h1, d, h2⟩, h3⟩ := least busy
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    obtain ⟨tr1, h4, h5, h6, h7⟩ := Rig.rests hG hr hN hs hn h k fun j hj hk d hd => h3 j hk ⟨hj, d, hd⟩
    have h8 : CStep code decl hw (state (n + k)) (label (n + k)) (state (n + k + 1)) := by
      rcases hr (n + k) with h8 | ⟨h8, _⟩
      · exact h8
      · obtain ⟨_, _, _, _, _, _, h2⟩ := h2
        rw [h2] at h8
        cases h8
    obtain ⟨_, h9⟩ := hs (n + k)
    obtain ⟨tr2, g1, g2, g3, g4⟩ := h4.act hG h9 h8 h2
    have g5 : G.Down code decl hw w (state (n + k + 1), tr2) (state n, tr) :=
      ⟨g3.trans h6, g4.imp (fun ⟨e, he, g⟩ => ⟨e, he, h6 e he _ g⟩) fun g => by
        have hi : G.idle (state (n + k)).ref = G.idle (state n).ref := by rw [Rig.idle, h7]; rfl
        show G.idle _ < G.idle _
        rw [← hi]
        exact g⟩
    obtain ⟨m, g6, g7⟩ := ih _ g5 (n := n + k + 1) (by omega) (g2 c (h5 c hc)) tr2 g1 rfl
    exact hne ⟨m, by omega, g7⟩

end fair

end

end Gabbro.Core.Lang.M0a
