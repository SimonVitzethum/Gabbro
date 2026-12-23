module

public import Core.Trusted.Proofs.Ideal.Later.Reads
public import Core.Trusted.Proofs.AB.Sim.Upto

/-
  A step of an execution of B is a step of every execution that goes on after it with ticks and touches: an
  instruction with its event, a transient run, and the reading of a control from the events of a context.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

namespace Later

variable {x y : Execution} (L : Later x y)
include L

theorem clocked {c : Ctx} {i : Nat} (hi : i < x.size) :
    y.elapsedWith (fun k => match y.event k with | some e => y.domainAtDet e.ctx k | .none => 0) (y.domainAtDet c i) i =
      x.elapsedWith (fun k => match x.event k with | some e => x.domainAtDet e.ctx k | .none => 0)
        (x.domainAtDet c i) i := by
  rw [L.domainAtDet hi]
  refine L.elapsedWith (Nat.le_of_lt hi) _ fun k hk => ?_
  have hk := Nat.lt_trans hk hi
  rw [L.event k hk]
  cases x.event k with
  | none => rfl
  | some e => exact L.domainAtDet hk

theorem emits {hw : Hw} {dur : Instr → Nat} {c : Ctx} {i : Nat} (hi : i < x.size) {t t' : TCtl} {ins : Instr} {e : Ev}
    (h : Emits x hw dur c i t ins e t') : Emits y hw dur c i t ins e t' := by
  have dom : ∀ {d}, x.DomainAt c i d → y.DomainAt c i d := fun h => (L.domainAt (L.at_ i hi)).mpr h
  have cel : ∀ {h lb}, x.CellLabel i h lb → y.CellLabel i h lb := fun h => by rw [L.cellLabel]; exact h
  have val : ∀ {l rf v}, ReadValue x l rf v → ReadValue y l rf v := fun h => by rw [L.readValue]; exact h
  have aut : ∀ {a ai}, AuthIdx x c i t a ai → AuthIdx y c i t a ai := fun h => (L.authIdx hi).mpr h
  have rd : ∀ {l rf v}, ReadsAt x i l rf v → ReadsAt y i l rf v := fun h => (L.readsAt hi).mpr h
  have dur : ∀ {P : Nat → Nat → Prop}, (∀ b n, x.durRegion = some (b, n) → P b n) →
      ∀ b n, y.durRegion = some (b, n) → P b n := fun h b n h1 => h b n (by rw [← L.durRegion]; exact h1)
  have gen : ∀ {b g : Nat}, g = ((x.cellsAt i b).elim 0 fun c => c.2.1 + 1) →
      g = ((y.cellsAt i b).elim 0 fun c => c.2.1 + 1) := fun h => by rw [L.cellsAt]; exact h
  cases h with
  | alloc k size label kind purpose layout exec base gen' owner h1 h2 h3 h4 h5 h6 =>
      rw [← L.shapeAt]
      exact .alloc k size label kind purpose layout exec base gen' owner (dom h1) h2 h3 h4 (dur h5) (gen h6)
  | free k lb h1 => exact .free k lb (cel h1)
  | load r k off order ty width rf v lb h1 h2 h3 =>
      rw [← L.wordLabel]; exact .load r k off order ty width rf v lb (val h1) h2 (cel h3)
  | store k off v order ty width auth ai h1 => exact .store k off v order ty width auth ai (aut h1)
  | swap r k off v order ty width rf old lb h1 h2 h3 =>
      rw [← L.wordLabel]; exact .swap r k off v order ty width rf old lb (val h1) h2 (cel h3)
  | fence order => exact .fence order
  | send q p label channel released auth ai h1 => exact .send q p label channel released auth ai (aut h1)
  | ask q => exact .ask q
  | grant k dst auth ai h1 => rw [← L.createdLabelAt]; exact .grant k dst auth ai (aut h1)
  | quarantine k => rw [← L.createdLabelAt]; exact .quarantine k
  | revoke k => rw [← L.createdLabelAt]; exact .revoke k
  | erase k => exact .erase k
  | persist k => exact .persist k
  | protect k => rw [← L.createdLabelAt]; exact .protect k
  | spawn st r d => rw [← L.shapeAt]; exact .spawn st r d
  | spawnFail st r d => rw [← L.shapeAt]; exact .spawnFail st r d
  | join r => exact .join r
  | switchDomain d => exact .switchDomain d
  | clock r v h1 =>
      have hd := L.domainAtDet (c := c) hi
      rw [← hd]
      refine .clock r v ⟨fun h => ?_, fun h => ?_⟩
      · rw [L.timelineBefore (Nat.le_of_lt hi)]
        exact h1.1 (by rw [← hd]; exact h)
      · exact (h1.2 (by rw [← hd]; exact h)).trans (L.clocked hi).symm
  | crypto key nonce purpose algo nv ai nf h1 h2 =>
      refine .crypto key nonce purpose algo nv ai nf (aut h1) ?_
      cases nonce with
      | none => cases nv with
        | none => exact h2
        | some p => exact h2
      | some r => cases nv with
        | none => exact h2
        | some p => exact ⟨h2.1, rd h2.2⟩
  | wrap key dest => exact .wrap key dest
  | lock l rank => exact .lock l rank
  | lockWait l rank => exact .lockWait l rank
  | unlock l => exact .unlock l
  | ctEq r a b va vb la lb v fa fb h0 h0' h1 h2 h3 h4 =>
      rw [← L.wordLabel]; exact .ctEq r a b va vb la lb v fa fb h0 h0' (cel h1) (cel h2) (rd h3) (rd h4)
  | mark p => exact .mark p
  | require p => exact .require p
  | assert r => exact .assert r
  | share k dst => rw [← L.createdLabelAt]; exact .share k dst
  | mac r key data purpose => exact .mac r key data purpose
  | preempt r h1 h2 h3 h4 =>
      rw [← L.createdLabelAt, ← L.heldList, ← L.shapeAt, ← L.domainAtDet hi]
      refine .preempt r h1 ?_ ?_ (by rw [L.locksAt, L.ticketsAt]; exact h4)
      · simp only [L.ev, ne_eq]; exact h2
      · simp only [L.ev]; exact h3
  | allocFail k size label kind purpose layout exec owner h1 =>
      rw [← L.shapeAt]; exact .allocFail k size label kind purpose layout exec owner (dom h1)
  | allocS k st size label kind purpose layout exec base gen' owner h1 h2 h3 h4 h5 h6 =>
      rw [← L.shapeAt]
      exact .allocS k st size label kind purpose layout exec base gen' owner (dom h1) h2 h3 h4 (dur h5) (gen h6)
  | allocSFail k st size label kind purpose layout exec owner h1 =>
      rw [← L.shapeAt]; exact .allocSFail k st size label kind purpose layout exec owner (dom h1)
  | allocP k st pages label purpose base gen' owner h1 h2 h3 h4 h5 h6 =>
      rw [← L.shapeAt]
      exact .allocP k st pages label purpose base gen' owner (dom h1) h2 h3 h4 (dur h5) (gen h6)
  | allocPFail k st pages label purpose owner h1 =>
      rw [← L.shapeAt]; exact .allocPFail k st pages label purpose owner (dom h1)
  | allocFresh k size label kind purpose layout exec base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      rw [← L.shapeAt]
      exact .allocFresh k size label kind purpose layout exec base gen' owner content h0 (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.created]; exact h6) h7 (gen h8)
  | allocSFresh k st size label kind purpose layout exec base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      rw [← L.shapeAt]
      exact .allocSFresh k st size label kind purpose layout exec base gen' owner content h0 (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.created]; exact h6) h7 (gen h8)
  | allocPFresh k st pages label purpose base gen' owner content h0 h1 h2 h3 h4 h5 h6 h7 h8 =>
      rw [← L.shapeAt]
      exact .allocPFresh k st pages label purpose base gen' owner content h0 (dom h1) h2 h3 h4 (dur h5)
        (by rw [L.durRegion, L.created]; exact h6) h7 (gen h8)

theorem ctrlStep {code : Code} {hw : Hw} {c : Ctx} {j : Nat} (hj : j < x.size) {t t' : TCtl} {e : Ev}
    (h : CtrlStep x code hw c j t e t') : CtrlStep y code hw c j t e t' := by
  cases h with
  | recv m => exact .recv m
  | tickOwed h1 h2 => exact .tickOwed h1 h2
  | tickSilent h1 h2 h3 h4 =>
      rw [← L.view, ← L.view, ← L.touchOf]
      exact .tickSilent h1 h2 (L.silent (L.at_ j hj) h3) ((L.domainAt (L.at_ j hj)).mpr h4)
  | tickAny => exact .tickAny
  | touchOwed h1 h2 => rw [← L.uarchAt (Nat.le_of_lt hj)]; exact .touchOwed h1 h2
  | touchAny => exact .touchAny
  | emit h1 h2 h3 h4 =>
      simp only [← L.view] at h3
      rw [← L.view, ← L.touchOf]
      exact .emit h1 h2 (L.emits hj h3) ((L.domainAt (L.at_ j hj)).mpr h4)
  | specStep h1 h2 => exact .specStep h1 h2
  | glitch h1 => exact .glitch h1
  | glitchPc h1 h2 => exact .glitchPc h1 h2
  | undSet h1 h2 => exact .undSet h1 h2
  | crash h1 => exact .crash h1
  | crashWarm h1 => exact .crashWarm h1
  | resetDev => exact .resetDev
  | clockJump => exact .clockJump
  | endCtx h1 h2 => exact .endCtx h1 h2
  | envAct h1 h2 => exact .envAct h1 h2

theorem ctrlFold {code : Code} {hw : Hw} {c : Ctx} {t t' : TCtl} {evs : List (Nat × Ev)}
    (h : CtrlFold x code hw c t evs t') (hn : ∀ p ∈ evs, p.1 < x.size) : CtrlFold y code hw c t evs t' := by
  induction h with
  | nil => exact .nil
  | @silent j dm w ins t1 u evs t h1 h2 h3 h4 _ ih =>
      obtain ⟨j', hj⟩ := L.late j
      rw [← L.view, ← L.touchOf] at ih
      have h5 := ih hn
      unfold TCtl.view TCtl.touchOf at h5
      rw [AB.silent_cellBases (L.silent hj h3) t j j'] at h5
      exact .silent h1 h2 (L.silent hj h3) ((L.domainAt hj).mpr h4) h5
  | cons h1 _ ih =>
      exact .cons (L.ctrlStep (hn _ List.mem_cons_self) h1) (ih fun p hp => hn p (List.mem_cons_of_mem _ hp))

/-- `y` records nothing, so what it goes on with bounds no answer count and no restart. -/
theorem lateAt (evs : List (Nat × Ev)) : y.LateAt evs :=
  fun _ j _ _ _ _ _ _ _ h => nomatch (L.free j).symm.trans h

theorem restartsAt {code : Code} {c : Ctx} {i : Nat} {t : TCtl} (h : x.RestartsAt code c i t) :
    y.RestartsAt code c i t :=
  ⟨h.1, fun _ h2 => nomatch (L.free i).symm.trans h2⟩

/-- The events of a context and the crashes before `i`, read forward, give the same control in both. -/
theorem sampled {code : Code} {hw : Hw} {k : Ctx} {i : Nat} (hi : i < x.size) {P : TCtl → Prop}
    (h : ∃ t0 t' evs, RestartTCtlOk code k t0 ∧ CtrlFold x code hw k t0 evs t' ∧
      (∀ f, x.free i = some f → t' = f.ctl k) ∧ P t' ∧
      (∀ p ∈ evs, p.1 < i ∧ x.event p.1 = some p.2 ∧ ((p.2.ctx = k ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
        p.2 = .crashWarm)) ∧ ∀ j e, x.event j = some e → ((e.ctx = k ∧ e.ofHw = false) ∨ e = .crash ∨
        e = .crashWarm) → j < i → (j, e) ∈ evs) :
    ∃ t0 t' evs, RestartTCtlOk code k t0 ∧ CtrlFold y code hw k t0 evs t' ∧
      (∀ f, y.free i = some f → t' = f.ctl k) ∧ P t' ∧
      (∀ p ∈ evs, p.1 < i ∧ y.event p.1 = some p.2 ∧ ((p.2.ctx = k ∧ p.2.ofHw = false) ∨ p.2 = .crash ∨
        p.2 = .crashWarm)) ∧ ∀ j e, y.event j = some e → ((e.ctx = k ∧ e.ofHw = false) ∨ e = .crash ∨
        e = .crashWarm) → j < i → (j, e) ∈ evs := by
  obtain ⟨t0, t', evs, h1, h2, -, h3, h4, h5⟩ := h
  refine ⟨t0, t', evs, h1, L.ctrlFold h2 fun p hp => Nat.lt_trans (h4 p hp).1 hi,
    fun _ h => (nomatch (L.free i).symm.trans h), h3, fun p hp => ?_,
    fun j e h6 h7 h8 => ?_⟩
  · obtain ⟨h6, h7, h8⟩ := h4 p hp
    exact ⟨h6, L.old h7, h8⟩
  · exact h5 j e (by rw [← L.event j (Nat.lt_trans h8 hi)]; exact h6) h7 h8

theorem fits {code : Code} {hw : Hw} {c : Ctx} {i : Nat} (hi : i < x.size) {fw : List (Nat × Nat)} {t : TCtl}
    {ch : TChoice} : ch.FitsB y code hw c i fw t ↔ ch.FitsB x code hw c i fw t := by
  cases ch with
  | stale idx => simp only [TChoice.FitsB, L.bypassAt (Nat.le_of_lt hi)]
  | _ => rfl

end Later

end Gabbro.Core.Axiomatic
