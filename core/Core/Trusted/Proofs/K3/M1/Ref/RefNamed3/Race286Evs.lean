module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286EvsStep
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286EvsStepB

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The events read off the two runs of `r286race` (NV:286): `AB.readRun` of the emitted
  labels of trace A is the explicit list of `44` events below (the loads of value `1`
  read from the store events at indices `17` and `32`), and of trace B the explicit
  list of `38` events (its loads of value `1` read from the store at index `10`).
-/

/-- In a crash-free execution every event is in start `0`. -/
theorem startOf_eq_zero_of_crashFree {evs : List Ev} {dom : Ctx → Nat}
    (hfree : ∀ (i : Nat) (e : Ev), evs[i]? = some e → e ≠ Ev.crash) (i : Nat) :
    (Execution.ofList evs dom).startOf i = 0 := by
  have hev : ∀ k, (Execution.ofList evs dom).event k ≠ some Ev.crash := by
    intro k hk
    have h1 : (Execution.ofList evs dom).event k = evs[k]? := rfl
    rw [h1] at hk
    cases hke : evs[k]? with
    | none => rw [hke] at hk; cases hk
    | some e =>
      rw [hke] at hk
      exact hfree k e hke (Option.some.inj hk)
  simp only [Execution.startOf, decide_eq_true_eq, List.filter_eq_nil_iff,
    List.length_eq_zero_iff, not_and]
  exact fun k _ h1 _hb => hev k h1

/-- A list mapped to `none` everywhere is a replicate. -/
theorem map_none_replicate (l : List Nat) (f : Nat → Option Ev)
    (hf : ∀ i ∈ l, f i = none) :
    l.map f = List.replicate l.length none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : f a = none := hf a List.mem_cons_self
    have hl : ∀ i ∈ l, f i = none := fun i hi => hf i (List.mem_cons_of_mem a hi)
    simp only [List.map_cons, List.length_cons, List.replicate_succ, ha]
    rw [ih hl]

/-- Every input view of a trace without inputs is blank. -/
theorem inputView_replicate {x : Execution} {outside : Ctx → Bool}
    (hni : ∀ i, ¬ x.InputAt outside i) (c n : Nat) (vs : List (Option Ev))
    (h : x.InputViewIn outside c n vs) :
    ∃ k, vs = List.replicate k none := by
  obtain ⟨is, -, -, hmap⟩ := h
  refine ⟨is.length, ?_⟩
  rw [← hmap]
  exact map_none_replicate is _ (fun i _ => if_neg (hni i))

/-- The renamed blank view is blank. -/
theorem map_replicate_none (θ : Nat → Nat) (k : Nat) :
    (List.replicate k (none : Option Ev)).map (Option.map (Ev.renamed θ)) =
      List.replicate k none := by
  simp only [List.map_replicate, Option.map_none]

theorem replicate_prefix {k k' : Nat} (h : k ≤ k') :
    (List.replicate k (none : Option Ev)) <+: List.replicate k' none := by
  refine ⟨List.replicate (k' - k) none, ?_⟩
  rw [List.replicate_append_replicate, Nat.add_sub_cancel' h]

/-- One step of a read run: the state advances by the step and its event is
    appended. -/
theorem readRun_cons (s : State) (evs : List Ev) (r : Step) (rs : List Step) :
    AB.readRun s evs (r :: rs) =
      AB.readRun (r.apply s) (evs ++ [AB.readStep s evs r]) rs := rfl

/-- The events read off trace A are the explicit list. -/
theorem r286race_evsA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    AB.readRun (M.start r286race) [] (emitted CEv.emit (r286raceLabelsA (M := M))) =
      r286raceRunEvsA := by
  rw [r286race_start]
  simp only [r286raceLabelsA, emitted, CEv.emit, Option.toList_some, Option.toList_none,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons]
  rw [readStep_loadA1 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons, readStep_spawnA3, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons]
  rw [readStep_loadA5 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons, readStep_spawnA7, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons, readStep_storeA9 hE, readRun_cons,
    readStep_tick, readRun_cons, readStep_touch, readRun_cons]
  rw [readStep_loadA9 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons,
    readStep_sendA10 hE, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons, readStep_endCtx, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons, readStep_storeA13 hE, readRun_cons, readStep_tick, readRun_cons,
    readStep_touch, readRun_cons]
  rw [readRun_cons]
  have hsucc1 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 1 r l).ctl 1).ctl = l.ctl := fun u r l => rfl
  have hsucc0 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 0 r l).ctl 0).ctl = l.ctl := fun u r l => rfl
  have hsucc01 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 0 r l).ctl 1).ctl = (u.ctl 1).ctl := fun u r l => rfl
  have hsucc10 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 1 r l).ctl 0).ctl = (u.ctl 0).ctl := fun u r l => rfl
  have hnext : ∀ l : Ctl, (l.next).ctl = l.ctl := fun l => rfl
  have hload : ∀ (u : CSys) (c : Ctx), (r286raceLoadCtl M u c).ctl =
      ((u.ctl c).atJoin (M.code r286race)).ctl := fun u c => rfl
  have hatjoin : ∀ (code : Code) (l : Ctl), (l.atJoin code).ctl =
      l.ctl.filter (fun e => code.joinAt e.2 != some l.pc) := fun code l => rfl
  have hshp : (((r286raceA11 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab = 0 := by
    have hctl : ((r286raceA11 (M := M)).ctl 1).ctl = [] := by
      simp only [r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6,
        r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, hsucc1, hsucc0,
        hsucc01, hsucc10, hload, hatjoin, hnext, CodeModel.init, codeInit, Ctl.init,
        List.filter_nil]
    simp only [Ctl.atJoin, Ctl.ctlLab, hctl, List.filter_nil, List.foldl_nil]
  simp only [hshp]
  rw [readStep_loadA13 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons,
    readStep_sendA14 hE, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons, readStep_endCtx, readRun_cons, readStep_tick, readRun_cons, readStep_touch]
  have hshp : (((r286raceA15 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab = 0 := by
    have hctl : ((r286raceA15 (M := M)).ctl 0).ctl = [] := by
      simp only [r286raceA15, r286raceA14, r286raceA13, r286raceA12, r286raceA11, r286raceA10, r286raceA9, r286raceA8, r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2, r286raceA1, r286raceA0, hsucc1, hsucc0, hsucc01, hsucc10, hload, hatjoin, hnext,
        CodeModel.init, codeInit, Ctl.init, List.filter_nil]
    simp only [Ctl.atJoin, Ctl.ctlLab, hctl, List.filter_nil, List.foldl_nil]
  simp only [hshp]
  exact rfl

/-- The events read off trace B are the explicit list. -/
theorem r286race_evsB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    AB.readRun (M.start r286race) [] (emitted CEv.emit (r286raceLabelsB (M := M))) =
      r286raceRunEvsB := by
  rw [r286race_start]
  simp only [r286raceLabelsB, emitted, CEv.emit, Option.toList_some, Option.toList_none,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons]
  rw [readStep_loadB1 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons, readStep_spawnB3, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons, readStep_storeB5 hE, readRun_cons,
    readStep_tick, readRun_cons, readStep_touch, readRun_cons]
  rw [readStep_loadB5 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons,
    readStep_sendB6 hE, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons, readStep_endCtx, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons]
  have hsucc1 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 1 r l).ctl 1).ctl = l.ctl := fun u r l => rfl
  have hsucc0 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 0 r l).ctl 0).ctl = l.ctl := fun u r l => rfl
  have hsucc01 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 0 r l).ctl 1).ctl = (u.ctl 1).ctl := fun u r l => rfl
  have hsucc10 : ∀ (u : CSys) (r : Option Step) (l : Ctl),
      ((r286raceSucc u 1 r l).ctl 0).ctl = (u.ctl 0).ctl := fun u r l => rfl
  have hnext : ∀ l : Ctl, (l.next).ctl = l.ctl := fun l => rfl
  have hload : ∀ (u : CSys) (c : Ctx), (r286raceLoadCtl M u c).ctl =
      ((u.ctl c).atJoin (M.code r286race)).ctl := fun u c => rfl
  have hatjoin : ∀ (code : Code) (l : Ctl), (l.atJoin code).ctl =
      l.ctl.filter (fun e => code.joinAt e.2 != some l.pc) := fun code l => rfl
  have hshp : (((r286raceB7 (M := M)).ctl 0).atJoin (M.code r286race)).ctlLab = 0 := by
    have hctl : ((r286raceB7 (M := M)).ctl 0).ctl = [] := by
      simp only [r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3, r286raceB2, r286raceB1, r286raceB0, hsucc1, hsucc0, hsucc01, hsucc10, hload, hatjoin, hnext,
        CodeModel.init, codeInit, Ctl.init, List.filter_nil]
    simp only [Ctl.atJoin, Ctl.ctlLab, hctl, List.filter_nil, List.foldl_nil]
  simp only [hshp]
  rw [readStep_loadB9 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons, readStep_tick,
    readRun_cons, readStep_touch, readRun_cons]
  rw [readStep_loadB11 hE _ (by simp only [apply_durRegion, State.empty])]
  rw [readRun_cons, readStep_tick, readRun_cons, readStep_touch, readRun_cons,
    readStep_sendB12 hE, readRun_cons, readStep_tick, readRun_cons, readStep_touch,
    readRun_cons, readStep_endCtx, readRun_cons, readStep_tick, readRun_cons, readStep_touch]
  have hshp : (((r286raceB13 (M := M)).ctl 1).atJoin (M.code r286race)).ctlLab = 0 := by
    have hctl : ((r286raceB13 (M := M)).ctl 1).ctl = [] := by
      simp only [r286raceB13, r286raceB12, r286raceB11, r286raceB10, r286raceB9, r286raceB8, r286raceB7, r286raceB6, r286raceB5, r286raceB4, r286raceB3, r286raceB2, r286raceB1, r286raceB0, hsucc1, hsucc0, hsucc01, hsucc10, hload, hatjoin, hnext,
        CodeModel.init, codeInit, Ctl.init, List.filter_nil]
    simp only [Ctl.atJoin, Ctl.ctlLab, hctl, List.filter_nil, List.foldl_nil]
  simp only [hshp]
  exact rfl

end Gabbro.Core.Goal.M1.RefNamed
