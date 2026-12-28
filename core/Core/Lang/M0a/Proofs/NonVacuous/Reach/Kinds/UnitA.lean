module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.After
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Base
public import Core.Lang.M0a.Proofs.Live.Crew.Final

/-
  A run of A through a whole unit, to the end of all contexts (`open_unitA`): a context starts another, which is
  visible, and calculates, which is hidden; from there every context runs to its end (`Rig.Alive.final`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The first three instructions of `Prog.mother`. -/
theorem mother_first : ∃ a b c, (elaborateText Prog.mother.text).instr ((elaborateText Prog.mother.text).entry 0) =
      some (.const a 2) ∧
    (elaborateText Prog.mother.text).instr ((elaborateText Prog.mother.text).entry 0 + 1) = some (.spawn b a 0) ∧
    (elaborateText Prog.mother.text).instr ((elaborateText Prog.mother.text).entry 0 + 1 + 1) =
      some (.arith .lor c b b) := by
  have h := Prog.Ok.holdingAt (p := Prog.mother) Prog.mother.zero_context
  rw [Prog.codeOf_zero, show Prog.mother.code = motherTree.whole from rfl] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  exact ⟨_, _, _, h1, h2, h3⟩

/-- A run of the machine is a path of the refinement. -/
theorem path_of {code : Code} {decl : Decl} {hw : Hw} {u v : CSys} {es : List (Option CEv)}
    (h : ReachesBy (CStep code decl hw) u es v) : ∃ tr, IdealRun.Path (implOf code decl hw) u tr v := by
  induction h with
  | refl => exact ⟨_, .nil _⟩
  | cons e h1 _ ih =>
    obtain ⟨tr, h2⟩ := ih
    exact ⟨_, .cons ⟨e, h1, rfl⟩ h2⟩

/-- Where every context has ended none has a step. -/
theorem final_done {code : Code} {decl : Decl} {hw : Hw} {u : CSys} (h : CodeFinal decl u) (c : Ctx) :
    IdealRun.Done (implOf code decl hw) c u := by
  rintro l v ⟨e, h1, rfl⟩ h2
  cases h1 with
  | act h3 => exact absurd h h3
  | _ => cases h2

/-- A context that is open does its instruction. -/
theorem act_open {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx} {i : Instr} {r : Nat → Option Step}
    {l : Ctl}
    (h0 : decl.outside c = false) (h1 : u.ref.started c = true) (h2 : u.ref.ended c = false)
    (hi : code.instr (u.ctl c).pc = some i)
    (hx : ∀ d tl, Exec hw u.ref c ((u.ctl c).atJoin code) d tl i (r d) l) :
    ∃ d n w rd v, CStep code decl hw u (some (.act c (r d) (visibleTo u.ref (r d)) d n w rd)) v ∧ v.ctl c = l ∧
      v.ref = Step.apply (applyOpt u.ref (r d)) (.tick c d rd) := by
  have h := CStep.act (decl := decl) (fun hf => by have := hf c h1 h0; rw [h2] at this; cases this) h0 h1 h2 hi (hx _ _)
  exact ⟨_, _, _, _, _, h, upd_self .., rfl⟩

/-- A code that computes, starts a context and computes again runs through a whole unit: the start, and a step nobody
    sees after it. -/
theorem unit_code {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {c : Ctx} {a b e : Reg} {n : Nat}
    (h0 : decl.outside c = false) (h1 : u.ref.started c = true) (h2 : u.ref.ended c = false)
    (i1 : code.instr (u.ctl c).pc = some (.const a n)) (i2 : code.instr ((u.ctl c).pc + 1) = some (.spawn b a 0))
    (i3 : code.instr ((u.ctl c).pc + 1 + 1) = some (.arith .lor e b b)) :
    ∃ pre x y v, IdealRun.Path (implOf code decl hw) u (pre ++ [x, y]) v ∧
      (∃ es, ReachesBy (CStep code decl hw) u es v) ∧
      (implOf code decl hw).actor x.2 = some c ∧ (implOf code decl hw).visible x.2 = true ∧
      (implOf code decl hw).actor y.2 = some c ∧ (implOf code decl hw).visible y.2 = false := by
  obtain ⟨_, _, _, _, v1, s1, c1, r1⟩ := act_open (hw := hw) (r := fun _ => none) h0 h1 h2 i1 fun _ _ => .const ..
  have p1 : (v1.ctl c).pc = (u.ctl c).pc + 1 := by rw [c1]; rfl
  have t1 : v1.ref.started c = true := by rw [r1]; exact h1
  have e1 : v1.ref.ended c = false := by rw [r1]; exact h2
  obtain ⟨_, _, _, _, v2, s2, c2, r2⟩ := act_open (hw := hw) (r := fun _ => some (.spawn c _ 0)) h0 t1 e1
    (by rw [p1]; exact i2) fun _ _ => .spawn ..
  have p2 : (v2.ctl c).pc = (u.ctl c).pc + 1 + 1 := by rw [c2, ← p1]; rfl
  have t2 : v2.ref.started c = true := by
    rw [r2]; show upd v1.ref.started _ true c = true; unfold upd; split; exacts [rfl, t1]
  have e2 : v2.ref.ended c = false := by rw [r2]; exact e1
  obtain ⟨_, _, _, _, v3, s3, c3, r3⟩ := act_open (hw := hw) (r := fun _ => none) h0 t2 e2
    (by rw [p2]; exact i3) fun _ _ => .arith ..
  refine ⟨[_], _, _, v3, .cons ⟨_, s1, rfl⟩ (.cons ⟨_, s2, rfl⟩ (.cons ⟨_, s3, rfl⟩ (.nil _))),
    ⟨_, .cons _ s1 (.cons _ s2 (.cons _ s3 (.refl _)))⟩, rfl, ?_, rfl, ?_⟩
  · exact rfl
  · dsimp only [implOf, readsOthers, visibleTo, Option.map]
    rw [p2, i3]
    rfl

theorem path_step {M : IdealRun.Impl} {t : M.State} {y : M.State × Option M.Label}
    {post : List (M.State × Option M.Label)} : ∀ {pre : List (M.State × Option M.Label)} {s : M.State},
      IdealRun.Path M s (pre ++ y :: post) t → ∃ v, M.step y.1 y.2 v
  | [], _, .cons h _ => ⟨_, h⟩
  | _ :: _, _, .cons _ h => path_step h

/-- **A program that starts a context has a run on A through a whole unit, to the end of all its contexts.** -/
theorem unit_of (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) {p : Prog} (hp : p.Ok)
    {h : Hw} (hr : M.rowsHold p.text h) {a b e : Reg} {n : Nat}
    (i1 : (elaborateText p.text).instr ((elaborateText p.text).entry 0) = some (.const a n))
    (i2 : (elaborateText p.text).instr ((elaborateText p.text).entry 0 + 1) = some (.spawn b a 0))
    (i3 : (elaborateText p.text).instr ((elaborateText p.text).entry 0 + 1 + 1) = some (.arith .lor e b b)) :
    IdealRun.RunWithUnit (impl M p.text h) (M.init p.text) := by
  have hs : Selected p.text h := ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2.trans (he _).2⟩
  have hc : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  have hA := (hp.init h).rig hp hs
  have hG := hp.rig hs
  suffices h0 : IdealRun.RunWithUnit (implOf (elaborateText p.text) (Decl.ofText p.text) h)
      (codeInit (elaborateText p.text) (domainsOfText p.text) (durableOfText p.text)) by
    unfold CodeModel.init Goal.impl
    rw [hc]
    exact h0
  obtain ⟨pre, x, y, v, h1, ⟨es, h2⟩, h3, h4, h5, h6⟩ := unit_code (hw := h) (c := 0)
    (u := codeInit (elaborateText p.text) (domainsOfText p.text) (durableOfText p.text))
    hp.home_inside rfl rfl i1 i2 i3
  obtain ⟨_, hB⟩ := hA.on hG h2
  obtain ⟨es', t, h7, -, h8⟩ := hB.final hG
  obtain ⟨tr, h9⟩ := path_of h7
  have h10 := Axiomatic.path_append h1 h9
  rw [List.append_assoc] at h10
  obtain ⟨w, h11⟩ := path_step (pre := pre ++ [x]) (by rw [List.append_assoc]; exact h10)
  exact ⟨pre, x, y, tr, t, 0, h10, h3, h4, fun hd => by (rw [hd _ _ h11 h5] at h6; cases h6), h5, h6, final_done h8⟩

/-- **An accepted text runs through a whole unit on A.** -/
theorem open_unitA : ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧
    IdealRun.RunWithUnit (impl stage p h) (stage.init p) := by
  obtain ⟨h, hr⟩ := accepted_hw _ mother_ok.accepts
  obtain ⟨_, _, _, i1, i2, i3⟩ := mother_first
  exact ⟨_, h, mother_ok.accepts, hr, unit_of stage (fun _ => ⟨rfl, rfl⟩) mother_ok hr i1 i2 i3⟩

end Gabbro.Core.Lang.M0a
