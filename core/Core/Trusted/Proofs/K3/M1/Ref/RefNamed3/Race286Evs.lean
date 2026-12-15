module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed3.Race286States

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

/-- The events of trace A, read concretely. -/
def r286raceRunEvsA : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0,
    .spawn 0 1 0, .tick 0 1 false, .touch 0 0 0,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0, .tick 1 1 false, .touch 1 0 0,
    .spawn 1 1 0, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 20, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .send 1 ⟨0, 0, 1⟩ 0 false none, .tick 1 1 false, .touch 1 0 0,
    .endCtx 1, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 32, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨0, 0, 1⟩ 0 false none, .tick 0 1 false, .touch 0 0 0,
    .endCtx 0, .tick 0 1 false, .touch 0 0 0]

/-- The events of trace B, read concretely. -/
def r286raceRunEvsB : List Ev :=
  [.tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 0, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0, .tick 0 1 false, .touch 0 0 0,
    .spawn 0 1 0, .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .write, 0, .rlx, 1, none, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 0 1 false, .touch 0 0 0,
    .send 0 ⟨0, 0, 1⟩ 0 false none, .tick 0 1 false, .touch 0 0 0,
    .endCtx 0, .tick 0 1 false, .touch 0 0 0,
    .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0, .tick 1 1 false, .touch 1 0 0,
    .access ⟨0, 0, false⟩ ⟨1, .read, 0, .rlx, 1, some 10, 8, 0, 0⟩ none 1,
    .tick 1 1 false, .touch 1 0 0,
    .send 1 ⟨0, 0, 1⟩ 0 false none, .tick 1 1 false, .touch 1 0 0,
    .endCtx 1, .tick 1 1 false, .touch 1 0 0]

theorem r286raceRunEvsA_length : r286raceRunEvsA.length = 44 := rfl

theorem r286raceRunEvsB_length : r286raceRunEvsB.length = 38 := rfl

/-- The events read off trace A are the explicit list. -/
theorem r286race_evsA {M : CodeModel} (hE : M.elaborate = elaborateText) :
    AB.readRun (M.start r286race) [] (emitted CEv.emit (r286raceLabelsA (M := M))) =
      r286raceRunEvsA := by
  rw [r286race_start]
  simp only [r286raceLabelsA, emitted, CEv.emit, AB.readRun, AB.readStep,
    Option.toList_some, Option.toList_none, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, r286raceLoadStep,
    r286raceStoreStep, r286raceSpawnStep, r286raceSendStep, r286raceA16, r286raceA15,
    r286raceA14, r286raceA13, r286raceA12, r286raceA11, r286raceA10, r286raceA9,
    r286raceA8, r286raceA7, r286raceA6, r286raceA5, r286raceA4, r286raceA3, r286raceA2,
    r286raceA1, r286raceA0, r286raceSucc, r286raceLoadCtl, r286raceConstCtl, AB.toHandle,
    AB.toMessage, Ctl.atJoin, Ctl.set, Ctl.next, Ctl.branched, Ctl.addr, upd, joinLabel,
    cellLabel, Step.apply, State.charge, applyOpt, CodeModel.init, codeInit, Ctl.init,
    State.empty, Nat.or_zero, Nat.zero_or, Ctl.ctlLab, List.filter_nil, List.foldl_nil,
    ↓reduceIte, Nat.add_zero, Nat.zero_add, Option.bind_none, r286raceRunEvsA,
    r286race_joinAt_none hE, r286race_entry_all hE, noCap, wrapLoc, eq_self_iff_true,
    if_true, List.filter_cons, Nat.reduceAdd, List.find?_nil, Option.map_none,
    Option.getD_none, AccessKind.writes, Bool.false_eq_true, Bool.true_eq_false, Bool.false_and, Option.elim_none,
    show ((none != some 4) = true) by rfl, show ((none != some 5) = true) by rfl,
    show ((none != some 6) = true) by rfl, show ((none != some 10) = true) by rfl,
    show ((none != some 8) = true) by rfl, show ((none != some 9) = true) by rfl,
    show ((none != some 10) = true) by rfl, show ((none != some 11) = true) by rfl,
    show ¬ ((0 : Nat) = 1) by omega,
    show ¬ ((0 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 3) by omega,
    show ¬ ((1 : Nat) = 0) by omega, show ¬ ((1 : Nat) = 2) by omega,
    show ¬ ((1 : Nat) = 3) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 3) by omega,
    show ¬ ((3 : Nat) = 0) by omega, show ¬ ((3 : Nat) = 1) by omega,
    show ¬ ((3 : Nat) = 2) by omega]
  exact rfl

/-- The events read off trace B are the explicit list. -/
theorem r286race_evsB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    AB.readRun (M.start r286race) [] (emitted CEv.emit (r286raceLabelsB (M := M))) =
      r286raceRunEvsB := by
  rw [r286race_start]
  simp only [r286raceLabelsB, emitted, CEv.emit, AB.readRun, AB.readStep,
    Option.toList_some, Option.toList_none, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append, r286raceLoadStep,
    r286raceStoreStep, r286raceSpawnStep, r286raceSendStep, r286raceB14, r286raceB13,
    r286raceB12, r286raceB11, r286raceB10, r286raceB9, r286raceB8, r286raceB7, r286raceB6,
    r286raceB5, r286raceB4, r286raceB3, r286raceB2, r286raceB1, r286raceB0, r286raceSucc,
    r286raceLoadCtl, r286raceConstCtl, AB.toHandle, AB.toMessage, Ctl.atJoin, Ctl.set,
    Ctl.next, Ctl.branched, Ctl.addr, upd, joinLabel, cellLabel, Step.apply, State.charge,
    applyOpt, CodeModel.init, codeInit, Ctl.init, State.empty, Nat.or_zero, Nat.zero_or,
    Ctl.ctlLab, List.filter_nil, List.foldl_nil, ↓reduceIte, Nat.add_zero, Nat.zero_add,
    Option.bind_none, r286raceRunEvsB, r286race_joinAt_none hE, r286race_entry_all hE,
    noCap, wrapLoc, eq_self_iff_true, if_true, List.filter_cons, Nat.reduceAdd,
    List.find?_nil, Option.map_none, Option.getD_none, AccessKind.writes, Bool.false_eq_true, Bool.true_eq_false, Bool.false_and, Option.elim_none,
    show ((none != some 4) = true) by rfl, show ((none != some 5) = true) by rfl,
    show ((none != some 6) = true) by rfl, show ((none != some 10) = true) by rfl,
    show ((none != some 8) = true) by rfl, show ((none != some 9) = true) by rfl,
    show ((none != some 10) = true) by rfl, show ((none != some 11) = true) by rfl,
    show ¬ ((0 : Nat) = 1) by omega,
    show ¬ ((0 : Nat) = 2) by omega, show ¬ ((0 : Nat) = 3) by omega,
    show ¬ ((1 : Nat) = 0) by omega, show ¬ ((1 : Nat) = 2) by omega,
    show ¬ ((1 : Nat) = 3) by omega, show ¬ ((2 : Nat) = 0) by omega,
    show ¬ ((2 : Nat) = 1) by omega, show ¬ ((2 : Nat) = 3) by omega,
    show ¬ ((3 : Nat) = 0) by omega, show ¬ ((3 : Nat) = 1) by omega,
    show ¬ ((3 : Nat) = 2) by omega]
  exact rfl

/-- Trace A as an execution. -/
noncomputable def r286raceRunXA {M : CodeModel} : Execution :=
  Execution.ofList r286raceRunEvsA (M.initDom r286race) (durableOfText r286race)

/-- Trace B as an execution. -/
noncomputable def r286raceRunXB {M : CodeModel} : Execution :=
  Execution.ofList r286raceRunEvsB (M.initDom r286race) (durableOfText r286race)

end Gabbro.Core.Goal.M1.RefNamed
