module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Kinds.Own
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Kinds.Party
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Store
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Choices
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Base

/-
  Steps of A and events of B that the lines of an accepted text reach by computing and sending alone: a start and an
  allocation, each with its failure.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The first line of a list that does more than compute and send is as `P` says. -/
def leadsTo (P : Instr → Bool) (l : List (Instr × Option Nat)) : Bool :=
  (l[(l.takeWhile fun x => onwardLine x.1).length]?).any fun x => P x.1

theorem leadsTo_at {P : Instr → Bool} {l : List (Instr × Option Nat)} (h : leadsTo P l = true) :
    ∃ k x, l[k]? = some x ∧ P x.1 = true ∧ ((l.take k).all fun x => onwardLine x.1) = true := by
  obtain ⟨x, h1, h2⟩ := (Option.any_eq_true ..).mp h
  refine ⟨_, x, h1, h2, ?_⟩
  rw [← List.prefix_iff_eq_take.mp (List.takeWhile_prefix _)]
  exact List.all_takeWhile

/-- What an instruction may do where a context stands, a step of it does. -/
theorem acts_at {code : Code} {decl : Decl} {hw : Hw} {u : CSys} {i : Instr} (h1 : decl.outside 0 = false)
    (h2 : u.ref.started 0 = true) (h3 : u.ref.ended 0 = false) (h4 : code.instr (u.ctl 0).pc = some i)
    {R : Nat → List (Ctx × Nat) → Option Step} {L : Nat → List (Ctx × Nat) → Ctl}
    (hx : ∀ d tl, Exec hw u.ref 0 ((u.ctl 0).atJoin code) d tl i (R d tl) (L d tl)) :
    ∃ t a d tl cell x rd, CStep code decl hw u (some (.act 0 (R d tl) a d cell x rd)) t :=
  ⟨_, _, _, _, _, _, _, .act (fun hf => Bool.false_ne_true (h3.symm.trans (hf 0 h2 h1))) h1 h2 h3 h4 (hx _ _)⟩

/-- The lines of context 0 of a program. -/
abbrev Prog.mainLines (p : Prog) : List (Instr × Option Nat) :=
  p.code.instrs (wordReg p.text) (tempBase p.text) (p.headLines.length + (p.front 0).len)
    ((elaborateText p.text).entry 0)

/-- **An accepted text reaches the first line that does more than compute and send**, by its own steps. -/
theorem reaches_line {p : Prog} {h : Hw} (hp : p.Ok) (hr : stage.rowsHold p.text h) {P : Instr → Bool}
    (hk : leadsTo P p.mainLines = true) :
    ∃ es v i, ReachesBy (stage.step p.text h) (stage.init p.text) es v ∧ (∀ o ∈ es, CEv.Asked o) ∧
      P i = true ∧ (stage.decl p.text).outside 0 = false ∧ v.ref.started 0 = true ∧ v.ref.ended 0 = false ∧
        (stage.code p.text).instr (v.ctl 0).pc = some i := by
  have hs : Selected p.text h := ⟨hr.1, hr.2.1⟩
  have hc : stage.code p.text = elaborateText p.text := Prog.Ok.model_code stage (fun _ => rfl) hp
  have h0 := hp.init h
  obtain ⟨k, x, h3, h4, h1⟩ := leadsTo_at hk
  have hh := Prog.Ok.holdingAt (p := p) p.zero_context
  rw [Prog.codeOf_zero] at hh
  obtain ⟨es, see, v, k1, k2, k3, k4, k5, k6, -⟩ := (h0.rig hp hs).straight (hp.rig hs) (c := 0) k rfl rfl hh
    h0.begins.pc (List.getElem?_eq_some_iff.mp h3).1 h1
  rw [CodeModel.step, CodeModel.init, hc]
  refine ⟨es, v, x.1, k1, fun o ho => ?_, h4, hp.home_inside, k4, k5, by rw [k6]; exact hh.get k x h3⟩
  obtain ⟨d, r, a, n, cell, w, rd, rfl⟩ := k2 o ho
  exact .inl ⟨_, _, _, _, _, _, _, rfl⟩

/-- A step of the program itself, after steps of its own, is seen on A and on B. -/
theorem step_seen {p : String} {h : Hw} (ha : stage.accepts p) (hr : stage.rowsHold p h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {v t : CSys} (k1 : ReachesBy (stage.step p h) (stage.init p) es v)
    (k2 : ∀ o ∈ es, CEv.Asked o) {c : Ctx} {r' : Step} {a : Bool} {d cell x : Nat} {rd : Bool}
    (k5 : stage.step p h v (some (.act c (some r') a d cell x rd)) t) {r : Step} {e : Axiomatic.Ev}
    (hr' : r'.ctorIdx = r.ctorIdx) (he : ∀ s evs, (AB.readStep s evs r').ctorIdx = e.ctorIdx) :
    StepSeen r ∧ EvSeen e := by
  refine ⟨⟨_, h, ha, hr, v, _, t, _, reaches_of_by k1, k5, .head _, hr'⟩,
    asked_seenB ha hr hd (reachesBy_append k1 (.cons _ k5 (.refl _))) (fun o ho => ?_)
      (List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), .head _⟩) he⟩
  rcases List.mem_append.mp ho with ho | ho
  · exact k2 o ho
  · exact .inl ⟨_, _, _, _, _, _, _, List.mem_singleton.mp ho⟩

/-- A step of the kind of `r` occurs in a run on A, and an event of the kind of `e` in an execution on B. -/
theorem line_seen {p : Prog} (hp : p.Ok) {P : Instr → Bool} (hk : leadsTo P p.mainLines = true) {r : Step} {e :
    Axiomatic.Ev}
    (hP : ∀ i, P i = true → ∀ (h : Hw) (s : State) (l : Ctl), ∃ (R : Nat → List (Ctx × Nat) → Step)
      (L : Nat → List (Ctx × Nat) → Ctl), ∀ d tl, Exec h s 0 l d tl i (some (R d tl)) (L d tl) ∧
        (R d tl).ctorIdx = r.ctorIdx ∧ ∀ s' evs, (AB.readStep s' evs (R d tl)).ctorIdx = e.ctorIdx) :
    StepSeen r ∧ EvSeen e := by
  have go : ∀ t, accepts t = true → stage.accepts t := fun _ h => h
  have ha := go _ hp.accepts
  obtain ⟨h, hr, H⟩ := accepted_calm ha
  obtain ⟨es, v, i, k1, k2, k3, m1, m2, m3, m4⟩ := reaches_line hp hr hk
  obtain ⟨R, L, h1⟩ := hP i k3 h v.ref ((v.ctl 0).atJoin (stage.code p.text))
  obtain ⟨t, a, d, tl, cell, x, rd, k5⟩ :=
    acts_at (R := fun d tl => some (R d tl)) (L := L) m1 m2 m3 m4 fun d tl => (h1 d tl).1
  exact step_seen ha hr H.dma k1 k2 k5 (h1 d tl).2.1 (h1 d tl).2.2

def isSpawn : Instr → Bool | .spawn .. => true | _ => false

/-- **A start that works and one that fails occur**, on A and on B. -/
theorem spawn_seen (c c' dm n : Nat) : (StepSeen (.spawn c c' dm) ∧ EvSeen (.spawn c c' dm)) ∧
    StepSeen (.spawnFail c n dm) ∧ EvSeen (.spawnFail c n dm) := by
  constructor
  · refine line_seen mother_ok (P := isSpawn) rfl fun i hi h s l => ?_
    cases i with
    | spawn => exact ⟨_, _, fun d tl => ⟨.spawn .., rfl, fun _ _ => rfl⟩⟩
    | _ => cases hi
  · refine line_seen mother_ok (P := isSpawn) rfl fun i hi h s l => ?_
    cases i with
    | spawn => exact ⟨_, _, fun d tl => ⟨.spawnFail .., rfl, fun _ _ => rfl⟩⟩
    | _ => cases hi

/-- **An allocation that fails occurs**, on A and on B. -/
theorem allocFail_seen {r : Step} {e : Axiomatic.Ev}
    (hr : ∀ c n l k p d ly ex dm sh, (Step.allocFail c n l k p d ly ex dm sh).ctorIdx = r.ctorIdx)
    (he : ∀ c n l k p d ly ex dm sh s evs,
      (AB.readStep s evs (.allocFail c n l k p d ly ex dm sh)).ctorIdx = e.ctorIdx) : StepSeen r ∧ EvSeen e := by
  refine line_seen Prog.storer_ok.toOk (P := isRoom) rfl fun i hi h s l => ?_
  cases i with
  | allocS => exact ⟨_, _, fun d tl => ⟨.allocSFail .., hr .., fun _ _ => he ..⟩⟩
  | _ => cases hi

/-- The kinds of steps not shown to occur. -/
def stepRest : Step → Bool
  | .spawn .. | .spawnFail .. | .allocFail .. => false
  | r => stepLater r

/-- The kinds of events not shown to occur. -/
def evRest : Axiomatic.Ev → Bool
  | .spawn .. | .spawnFail .. | .allocFail .. => false
  | e => evLater e

/-- **Kinds of steps that occur in a run of an accepted text on A.** -/
theorem steps_occur (r : Step) (hl : stepRest r = false) : StepSeen r := by
  cases r with
  | spawn c c' dm => exact (spawn_seen c c' dm 0).1.1
  | spawnFail c n dm => exact (spawn_seen c 0 dm n).2.1
  | allocFail => exact (allocFail_seen (e := .allocFail 0 0 0 .data 0 0 (fun _ => none) false 0 0)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl).1
  | _ => exact steps_seen _ hl

/-- **Kinds of events that occur in an execution of an accepted text on B.** -/
theorem evs_occur (e : Axiomatic.Ev) (hl : evRest e = false) : EvSeen e := by
  cases e with
  | spawn c c' dm => exact (spawn_seen c c' dm 0).1.2
  | spawnFail c n dm => exact (spawn_seen c 0 dm n).2.2
  | allocFail => exact (allocFail_seen (r := .allocFail 0 0 0 .data 0 0 (fun _ => none) false 0 0)
      (fun _ _ _ _ _ _ _ _ _ _ => rfl) fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl).2
  | _ => exact evs_seen _ hl

end Gabbro.Core.Lang.M0a
