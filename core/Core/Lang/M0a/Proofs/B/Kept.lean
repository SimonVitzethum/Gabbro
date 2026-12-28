module

public import Core.Lang.M0a.Proofs.B.Header
public import Core.Lang.M0a.Proofs.B.Walked
public import Core.Lang.M0a.Proofs.Crew.Beside
public import Core.Trusted.Proofs.Solo.Duty

/-
  The guarantees of B for every accepted text, over all its executions with their crashes, from the canonical start
  (`goal_B`) and from every free one (`goal_BFrom`), as `Ran.guarantees` has them for every program in order. An
  execution of an accepted text is a solo execution whose program context does its duty (`Ran.dutiful`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable {x : Execution} {hw : Hw} {p : Prog} {t0 : Ctx → TCtl}

/-- The program context of an accepted text does its duty in every execution. -/
theorem Ran.dutiful (hp : p.Lone) (hs : Selected p.text hw) (R : Ran p hw t0 x) : Dutiful x hw p.decls.memory where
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

section goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)

section ordered

variable {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h)
include he hp

theorem Prog.Ok.model_code : M.code p.text = elaborateText p.text := by
  rw [CodeModel.code, hp.headed.devices, (he _).1]
  rfl

include hr

/-- The executions of B of the text of a program in order, from any free start, are runs of the program. -/
theorem Prog.Ok.ranFrom {img ua0 : Nat → Nat} (hx : M.execsBFrom p.text h t0 img ua0 x) : Ran p h t0 x := by
  have hd := hp.headed
  have hcode := hp.model_code M he
  obtain ⟨h1, h2, h3, h4, -, h5, -⟩ := hx
  rw [hcode] at h1 h3
  exact ⟨⟨img, ua0, h1⟩, h2.trans hd.durable,
    fun i c m he => ⟨((h4 i c m he).1).trans (hd.label _), (h4 i c m he).2⟩, h5, fun c => .inl (h3 c)⟩

/-- The executions of B of the text of a program in order from its canonical start are runs of the program. -/
theorem Prog.Ok.ranInit (hx : M.execsB p.text h x) : Ran p h (TCtl.init (elaborateText p.text)) x := by
  have hd := hp.headed
  have hcode := hp.model_code M he
  obtain ⟨h1, h2, h4, -, h5, -⟩ := hx
  rw [hcode] at h1
  exact ⟨⟨_, _, h1⟩, h2.trans hd.durable,
    fun i c m he => ⟨((h4 i c m he).1).trans (hd.label _), (h4 i c m he).2⟩, h5, fun c => .inr rfl⟩

end ordered

include ha he

/-- The executions of B of an accepted text, from any free start, are runs of the program. -/
theorem ran_from {t : String} {h : Hw} {t0 : Ctx → TCtl} {img ua0 : Nat → Nat} (hac : M.accepts t)
    (hr : M.rowsHold t h) (hx : M.execsBFrom t h t0 img ua0 x) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ Ran p h t0 x := by
  rw [ha] at hac
  obtain ⟨p, hp, rfl⟩ := accepts_program hac
  exact ⟨p, hp, rfl, (selected he hr), hp.ranFrom M he hr hx⟩

/-- The executions of B of an accepted text from its canonical start are runs of the program. -/
theorem ran_init {t : String} {h : Hw} (hac : M.accepts t) (hr : M.rowsHold t h) (hx : M.execsB t h x) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ Ran p h (TCtl.init (elaborateText p.text)) x := by
  rw [ha] at hac
  obtain ⟨p, hp, rfl⟩ := accepts_program hac
  exact ⟨p, hp, rfl, (selected he hr), hp.ranInit M he hr hx⟩

/-- All of it for one program: the code the model runs, the rows, and the executions from every start. -/
theorem on_text {t : String} {h : Hw} (hac : M.accepts t) (hr : M.rowsHold t h) :
    ∃ p : Prog, p.Ok ∧ p.text = t ∧ Selected p.text h ∧ M.code t = elaborateText p.text ∧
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
  · rw [hpt]; exact selected he hr
  · subst hpt
    rw [CodeModel.code, hp.headed.devices, (he _).1]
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
