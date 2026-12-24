module

public import Core.Trusted.Proofs.AB.Agree.All
public import Core.Trusted.Proofs.Goal.WaitsGroupNil
public import Core.Lang.M0a.Proofs.B.Header
public import Core.Lang.M0a.Proofs.B.Walked
public import Core.Trusted.Proofs.Solo.Within
public import Core.Trusted.Goal.Legs2

/-
  The guarantees of B for every accepted text, over all its executions with their crashes, from the canonical start
  (`goal_B`) and from every free one (`goal_BFrom`). An execution of an accepted text is a solo execution whose program
  context does its duty (`Ran.dutiful`); the machine A is not used.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl}

/-- The program context of an accepted text does its duty in every execution. -/
theorem Ran.dutiful (hp : p.Accepted) (hs : Selected p.text hw) (R : Ran p hw t0 x) : Dutiful x hw p.decls.memory where
  solo := R.solo hp hs
  tidy n f _ h d sh he := (R.deeds hp hs he rfl rfl).2.2 f (Nat.lt_succ_self f) h d sh he
  own i e he hc hh := by
    obtain ⟨h1, ⟨z, h2, h3⟩, -⟩ := R.deeds hp hs he hc hh
    refine ⟨h1, z, h2, ?_⟩
    cases e with
    | ask c q =>
      obtain ⟨tr, o, h4, h5⟩ := h3
      intro j hj hj' he'
      have h6 := hp.askOnce h4
      rw [List.filterMap_append] at h6
      exact (List.nodup_append.mp h6).2.2 q (List.mem_filterMap.mpr ⟨_, h5 j hj hj' he', rfl⟩) q List.mem_cons_self rfl
    | send | recv | tick | touch | spec | allocFail => exact trivial
    | access | alloc | free | clause | endCtx => exact h3
    | _ => exact trivial

/-- Every program of the stage has an execution, the one in which nothing has happened yet; with it the premises `Solo`
    (`Ran.solo`) and `Dutiful` (`Ran.dutiful`) hold of an execution. -/
theorem Ran_erfuellbar (hp : p.Accepted) (hs : Selected p.text hw) :
    ∃ t0 x, Ran p hw t0 x ∧ ∀ i, x.event i = none := by
  have K := hp.calm hs
  have h := AB.aRunsAreBExecutions (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) none [] _
    (.refl _) (runGuarantees_nil _ _ _) K.coherent
  exact ⟨_, _, ⟨⟨_, _, h⟩, rfl, fun _ _ _ h => (by cases h), fun _ _ _ _ _ h => (by cases h),
    fun _ => .inr rfl⟩,
    fun _ => rfl⟩

/-- The guarantees of an execution in which the program context does its duty, for a text of the stage. -/
theorem _root_.Gabbro.Core.Axiomatic.Dutiful.guarantees {M : CodeModel} {d : Decl} {text : String}
    {B limit parties : Nat} {links questions starts : List Nat} (D : Dutiful x hw B)
    (cls : Headed limit parties links questions starts text) (hB : B ≤ limit) (hd : ∀ w, d.recover w = true)
    (h1 : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → (Decl.ofText text).outside e.ctx = true)
    (h2 : ∀ i e, x.event i = some e → e.ofHw = false → e.ctx ≠ 0 → x.domain0 e.ctx ≠ 0)
    (h3 : ∀ c, (Decl.ofText text).outside c = false → ∃ evs, x.EventsOf c evs)
    (h4 : ∀ i m ch, x.event i = some (.send 0 m ch false none) → (channelOfText text ch).isSome = true ∧
      ∀ r, (Decl.ofText text).reach 0 = some r → ch ∈ r.1)
    (h5 : ∀ i q, x.event i = some (.ask 0 q) → (channelOfText text q).isSome = true ∧
      ∀ r, (Decl.ofText text).reach 0 = some r → q ∈ r.2)
    (h6 : ∀ c, c ≠ 0 → (Decl.ofText text).reach c = none) : M.BGuaranteesOf text d hw x := by
  have L := D.unlocked (holdLimit := (M.decl text).holdLimit)
  have A := D.alone (device := (M.decl text).device) (sw := (M.decl text).switches)
  refine ⟨D.consistent cls.budget hd, D.memory (fun _ _ h => ?_) h2, D.stores, D.clauses, D.cleared h1,
    fun _ _ _ _ _ he => (D.solo.grants (.inr ⟨_, he⟩)).2, L.1, D.releases, D.typed, D.protocols cls.protocol,
    D.reach h6 h4 h5, D.askOnce, A.1, L.2.1, D.erases, ?_, A.2.1, D.faithful,
    A.2.2, L.2.2, D.silent h3,
    D.registers fun c => by rw [deviceCtx, cls.devices]; rfl⟩
  · obtain ⟨h, h'⟩ := cls.memLimit h
    exact ⟨h, h' ▸ hB⟩
  · rw [cls.durable]
    exact D.scoped h1

/-- Every guarantee of B in every execution of the text of an accepted program, from any start. -/
theorem Ran.guarantees (hp : p.Accepted) (hs : Selected p.text hw) (R : Ran p hw t0 x) {M : CodeModel} {d : Decl}
    (hd : ∀ w, d.recover w = true) : M.BGuaranteesOf p.text d hw x := by
  have hr := hp.reach
  have hdom : x.domain0 = domainsOfText p.text := by
    obtain ⟨_, _, X⟩ := R.run
    exact X.parts.2.2.2.1
  have hbd : p.decls.memory ≤ p.limit := Nat.le_trans (Nat.sub_le _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  have hpd := fun c => hp.partyDomain (c := c)
  have ho := fun i e he hh => R.others hp hs (i := i) (e := e) he hh
  have ht : ∀ c, (Decl.ofText p.text).outside c = false → ∃ evs, x.EventsOf c evs := fun c h => by
    obtain ⟨evs, h, -⟩ := R.thread h
    exact ⟨evs, h⟩
  have h4 : ∀ i m ch, x.event i = some (.send 0 m ch false none) → (channelOfText p.text ch).isSome = true ∧
      ch ∈ p.linkNumbers := fun i m ch he => by
    obtain ⟨-, ⟨_, -, tr, o, h⟩, -⟩ := R.deeds hp hs he rfl rfl
    have hm := List.mem_append_right tr (List.mem_cons_self (a := Exchange.send ch m.payload) (l := []))
    exact ⟨hp.declared h hm rfl, hp.spoken h hm rfl⟩
  have h5 : ∀ i q, x.event i = some (.ask 0 q) → (channelOfText p.text q).isSome = true ∧ q ∈ p.questionNumbers :=
    fun i q he => by
      obtain ⟨-, ⟨_, -, tr, o, h, -⟩, -⟩ := R.deeds hp hs he rfl rfl
      have hm := List.mem_append_right tr (List.mem_cons_self (a := Exchange.ask q) (l := []))
      exact ⟨hp.declared h hm rfl, hp.question h hm⟩
  have hh := hp.headed
  have h6 := fun c => hp.noReach (c := c)
  have D := R.dutiful hp hs
  generalize p.text = t at hr hdom hpd ho ht h4 h5 h6 hh ⊢
  refine D.guarantees hh hbd hd ho (fun i e he h h' => ?_) ht (fun i m ch he => ⟨(h4 i m ch he).1, fun r h => ?_⟩)
    (fun i q he => ⟨(h5 i q he).1, fun r h => ?_⟩) h6
  · rw [hdom]
    exact hpd _ (ho i e he h h')
  · cases hr.symm.trans h
    exact (h4 i m ch he).2
  · cases hr.symm.trans h
    exact (h5 i q he).2

section goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
include ha he

/-- The executions of B of an accepted text, from any free start, are runs of the program. -/
theorem ran_from {t : String} {h : Hw} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (hac : M.accepts t)
    (hr : M.rowsHold t h) (hx : M.execsBFrom t h t0 img ua0 x) :
    ∃ p : Prog, p.Accepted ∧ p.text = t ∧ Selected p.text h ∧ Ran p h t0 x := by
  rw [ha] at hac
  obtain ⟨p, hp, rfl⟩ := accepts_program hac
  have hd := hp.headed
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hd.devices, he]
    rfl
  obtain ⟨h1, h2, h3, h4, -, h5, -⟩ := hx
  rw [hcode] at h1 h3
  exact ⟨p, hp, rfl, ⟨hr.1, hr.2.1⟩, ⟨img, ua0, h1⟩, h2.trans hd.durable,
    fun i c m he => ⟨((h4 i c m he).1).trans (hd.label _), (h4 i c m he).2⟩, h5, fun c => .inl (h3 c)⟩

/-- The executions of B of an accepted text from its canonical start are runs of the program. -/
theorem ran_init {t : String} {h : Hw} (hac : M.accepts t) (hr : M.rowsHold t h) (hx : M.execsB t h x) :
    ∃ p : Prog, p.Accepted ∧ p.text = t ∧ Selected p.text h ∧ Ran p h (TCtl.init (elaborateText p.text)) x := by
  rw [ha] at hac
  obtain ⟨p, hp, rfl⟩ := accepts_program hac
  have hd := hp.headed
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hd.devices, he]
    rfl
  obtain ⟨h1, h2, h4, -, h5, -⟩ := hx
  rw [hcode] at h1
  exact ⟨p, hp, rfl, ⟨hr.1, hr.2.1⟩, ⟨_, _, h1⟩, h2.trans hd.durable,
    fun i c m he => ⟨((h4 i c m he).1).trans (hd.label _), (h4 i c m he).2⟩, h5, fun c => .inr rfl⟩

/-- All of it for one program: the code the model runs, the rows, and the executions from every start. -/
theorem on_text {t : String} {h : Hw} (hac : M.accepts t) (hr : M.rowsHold t h) :
    ∃ p : Prog, p.Accepted ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText p.text ∧
      (∀ x, M.execsB t h x → ∃ t0, Ran p h t0 x) ∧
        ∀ t0 img ua0 x, M.execsBFrom t h t0 img ua0 x → ∃ t0, Ran p h t0 x := by
  have hac' := hac
  rw [ha] at hac'
  obtain ⟨p, hp, hpt⟩ := accepts_program hac'
  have move : ∀ {q : Prog} {t0 : Ctx → TCtl} {x : Execution}, q.text = t → Ran q h t0 x → Ran p h t0 x :=
    fun hq R => by
      have hq := hq.trans hpt.symm
      obtain ⟨h1, h2, h3, h4, h5⟩ := R
      rw [hq] at h1 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
  refine ⟨p, hp, hpt, ?_, ?_, fun x hx => ?_, fun t0 img ua0 x hx => ?_⟩
  · rw [hpt]; exact ⟨hr.1, hr.2.1⟩
  · subst hpt
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  · obtain ⟨q, -, h1, -, R⟩ := ran_init M ha he hac hr hx
    exact ⟨_, move h1 R⟩
  · obtain ⟨q, -, h1, -, R⟩ := ran_from M ha he hac hr hx
    exact ⟨_, move h1 R⟩

/-- The guarantees of B, from the canonical start. -/
theorem goal_B : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ x, M.execsB p h x →
    WithinEnvelopeB (M.decl p) x → M.BGuarantees p h x := by
  intro t h hac hr _ x hx _
  obtain ⟨p, hp, rfl, hs, R⟩ := ran_init M ha he hac hr hx
  exact R.guarantees hp hs hp.headed.recover

/-- The guarantees of B, from every free start. -/
theorem goal_BFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 → ∀ x, M.execsBFrom p h t0 img ua0 x →
      WithinEnvelopeB (M.decl p) x → M.BGuaranteesOf p ((M.decl p).recoverFrom img) h x := by
  intro t h hac hr _ t0 img ua0 _ x hx _
  obtain ⟨p, hp, rfl, hs, R⟩ := ran_from M ha he hac hr hx
  exact R.guarantees hp hs fun w => by
    have h := hp.headed.recover w
    generalize p.text = t at h ⊢
    exact Bool.or_eq_true_iff.mpr (.inr h)

end goal

end Gabbro.Core.Lang.M0a
