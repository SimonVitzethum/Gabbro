module
public import Core.Lang.M0a.Proofs.NonVacuous.Prob.Walk
public import Core.Lang.M0a.Proofs.NonVacuous.Secret.Shown
public import Core.Lang.M0a.Proofs.NonVacuous.Hidden

@[expose] public section

/-!
A refused text that asks for a secret, takes the answer and asks the question whose number the answer is. Two
adversaries that differ in that answer alone, and let the program go on after it, look the same to the observer in what
they choose; what the program asks then differs. So noninterference in probability fails for it on machine A.
-/

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.AB
open Gabbro.Core.Axiomatic (Ev Execution Obs)

/-- The answers to question `1` carry the label `1`. -/
def echoHead : List DeclLine := [.label 1 1]

/-- It asks question `1`, takes the answer, asks the question the answer names, and stays there. -/
def echoText : List Stmt := [.const (.num 0) 1, .ask (.num 0), .take (.num 1) (.num 0), .msgPayload (.num 2) (.num 1),
  .ask (.num 2), .jump 6]

/-- An instruction of context `0` as a choice. -/
def doing (u : CSys) (r : Option Step) (l : Ctl) (rd : Bool) : Choice := (some (didEv u r rd), u.did r l rd)

/-- The choice number `n` in the state `u`, where the answer is `v`. -/
noncomputable def tells (v : Nat) : Nat → CSys → Choice
  | 0, u => doing u none ((u.ctl 0).set 0 1 (u.ctl 0).ctlLab).next false
  | 1, u => doing u (some (.ask 0 ((u.ctl 0).reg 0))) (u.ctl 0).next false
  | 2, u => (some (.env (.recv 0 ⟨1, 1, v⟩)), ⟨(Step.recv 0 ⟨1, 1, v⟩).apply u.ref, u.ctl, u.uarch, u.timeline⟩)
  | 3, u => doing u none { u.ctl 0 with
        msg := upd (u.ctl 0).msg 1 (shownAnswer u.ref 0 ((u.ctl 0).reg 0)),
        msgLab := upd (u.ctl 0).msgLab 1 (joinLabel ((u.ctl 0).lab 0) (u.ctl 0).ctlLab),
        taken := upd (u.ctl 0).taken 1 u.ref.received.length,
        pc := (u.ctl 0).pc + 1 } true
  | 4, u => doing u none ((u.ctl 0).set 2 (((u.ctl 0).msg 1).elim 0 Msg.payload) (joinLabel (joinLabel
        (((u.ctl 0).msg 1).elim 0 Msg.label) ((u.ctl 0).msgLab 1)) (u.ctl 0).ctlLab)).next false
  | 5, u => doing u (some (.ask 0 ((u.ctl 0).reg 2))) (u.ctl 0).next false
  | _, u => doing u none { u.ctl 0 with pc := 6 } false

/-- The states, and the choices. -/
noncomputable def tellAt (v : Nat) : Nat → CSys
  | 0 => beginAt echoHead
  | n + 1 => (tells v n (tellAt v n)).2

noncomputable def telling (v n : Nat) : Choice := tells v n (tellAt v n)

theorem telling_before (v : Nat) : ∀ n, before (beginAt echoHead) (telling v) n = tellAt v n
  | 0 => rfl
  | _ + 1 => rfl

theorem telling_undrawn {decl : Decl} {fresh : Bool} (hr : decl.random 1 = []) (v : Nat) :
    Undrawn fresh decl (telling v) := by
  refine undrawn_of fun n => ?_
  match n with
  | 0 | 1 | 3 | 4 | 5 | _ + 6 => rfl
  | 2 => exact if_pos hr

/-- An instruction that neither allocates nor touches memory looks the same, whatever it does. -/
theorem doing_same {ℓ : Nat} {u u' : CSys} {r r' : Option Step} {l l' : Ctl} {rd rd' : Bool}
    (h : r = none ∨ ∃ c q, r = some (.ask c q)) (h' : r' = none ∨ ∃ c q, r' = some (.ask c q)) :
    PickMatch ℓ (doing u r l rd) (doing u' r' l' rd') := by
  rcases h with rfl | ⟨_, _, rfl⟩ <;> rcases h' with rfl | ⟨_, _, rfl⟩ <;>
    exact ⟨rfl, nofun, rfl, nofun, nofun, rfl, nofun⟩

theorem no_flow : ¬ Ref.Flows 1 0 := fun h => nomatch (Nat.and_zero 1).symm.trans h

/-- Whatever the answer is, the choices look the same. -/
theorem tells_same (v w n : Nat) (u u' : CSys) : PickMatch 0 (tells v n u) (tells w n u') := by
  match n with
  | 0 | 3 | 4 | _ + 6 => exact doing_same (.inl rfl) (.inl rfl)
  | 1 | 5 => exact doing_same (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩)
  | 2 => exact answering_same (u₀ := u) (m := ⟨1, 1, v⟩) (m' := ⟨1, 1, w⟩) rfl rfl no_flow [] []

/-- What no choice changes. -/
theorem tells_keep (v n : Nat) (u : CSys) : (tells v n u).2.ref.started 0 = u.ref.started 0 ∧
    (tells v n u).2.ref.ended 0 = u.ref.ended 0 ∧ ((tells v n u).2.ctl 0).ctl = (u.ctl 0).ctl := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact ⟨rfl, rfl, rfl⟩

theorem tell_runs (v : Nat) : ∀ n, (tellAt v n).ref.started 0 = true ∧ (tellAt v n).ref.ended 0 = false ∧
    ((tellAt v n).ctl 0).ctl = []
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2, h3⟩ := tells_keep v n (tellAt v n)
    obtain ⟨g1, g2, g3⟩ := tell_runs v n
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩

/-- Where the program stands before choice `n`. -/
def tellPc : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 3
  | 4 => 4
  | 5 => 5
  | _ => 6

theorem tells_pc (v n : Nat) (u : CSys) (h : (u.ctl 0).pc = tellPc n) :
    ((tells v n u).2.ctl 0).pc = tellPc (n + 1) := by
  match n with
  | 0 | 1 | 3 | 4 | 5 => exact congrArg (· + 1) h
  | 2 => exact h
  | _ + 6 => rfl

theorem tell_pc (v : Nat) : ∀ n, ((tellAt v n).ctl 0).pc = tellPc n
  | 0 => rfl
  | n + 1 => tells_pc v n _ (tell_pc v n)

/-- The instruction there. -/
theorem tell_instr (v n : Nat) {i : Instr} (h : refInstr echoHead.length echoText (tellPc n) = some i) :
    refInstr echoHead.length echoText ((tellAt v n).ctl 0).pc = some i := by
  rw [tell_pc]
  exact h

theorem telling_steps (S : Solo echoHead echoText) {h : Hw} (hh : PlainHw h)
    (hq : (stage.decl (refText echoHead echoText)).qlabel 1 = 1)
    (hr : (stage.decl (refText echoHead echoText)).random 1 = []) {v : Nat} (hv : v < 2 ^ 64) (n : Nat) :
    CStepOrWait (stage.code (refText echoHead echoText)) (stage.decl (refText echoHead echoText)) h
      (before (stage.init (refText echoHead echoText)) (telling v) n) (telling v n).1 (telling v n).2 := by
  rw [S.init, telling_before]
  obtain ⟨h1, h2, h3⟩ := tell_runs v n
  refine .inl ?_
  match n with
  | 0 => exact S.act hh h1 h2 h3 (tell_instr v 0 rfl) (.const _ _)
  | 1 => exact S.act hh h1 h2 h3 (tell_instr v 1 rfl) (.ask _)
  | 2 => exact .env ⟨h1, hq.symm, hv, fun h => absurd hr h⟩ ⟨nofun, fun _ => rfl⟩
  | 3 => exact S.act hh h1 h2 h3 (tell_instr v 3 rfl) (.take _ _)
  | 4 => exact S.act hh h1 h2 h3 (tell_instr v 4 rfl) (.msgPayload _ _)
  | 5 => exact S.act hh h1 h2 h3 (tell_instr v 5 rfl) (.ask _)
  | n + 6 => exact S.act hh h1 h2 h3 (tell_instr v (n + 6) rfl) (.jump _)

/-- What the program knows before it takes the answer. -/
theorem tell_asked (v : Nat) : (tellAt v 3).ref.askedBy = [(0, 1)] ∧
    (tellAt v 3).ref.received = [(0, ⟨1, 1, v⟩)] ∧ ((tellAt v 3).ctl 0).reg 0 = 1 := ⟨rfl, rfl, rfl⟩

theorem tell_taken (v : Nat) : ((tellAt v 4).ctl 0).msg 1 = some ⟨1, 1, v⟩ := by
  obtain ⟨h1, h2, h3⟩ := tell_asked v
  show shownAnswer (tellAt v 3).ref 0 (((tellAt v 3).ctl 0).reg 0) = _
  rw [h3]
  unfold shownAnswer
  rw [if_neg]
  · unfold newestReceived
    rw [h2]
    rfl
  · unfold openAsk
    rw [h1, h2]
    exact Nat.lt_irrefl 1

/-- The question it asks at last is the answer. -/
theorem tell_asks (v : Nat) (hv : v < 2 ^ 64) :
    (telling v 5).1 = some (didEv (tellAt v 5) (some (.ask 0 v)) false) := by
  have h1 : ((tellAt v 5).ctl 0).reg 2 = v := by
    show (((tellAt v 4).ctl 0).msg 1).elim 0 Msg.payload % 2 ^ 64 = v
    rw [tell_taken]
    exact Nat.mod_eq_of_lt hv
  show some (didEv _ (some (.ask 0 (((tellAt v 5).ctl 0).reg 2))) false) = _
  rw [h1]

/-- A question is seen by everyone. -/
theorem asked_shown {x : Execution} {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {chan level : Nat → Nat} {iso : Nat → Bool} {ℓ c q i : Nat}
    (hi : i < x.size) (he : x.event i = some (.ask c q)) (ho : outside c = false) :
    (Obs.asked c q, x.wallAt hw.wall i) ∈ x.lowOutputs hw outside conf clearance release chan level iso ℓ := by
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_append_left _ (List.mem_map.mpr ⟨_, ?_, rfl⟩)⟩
  rw [he]
  exact Option.mem_toList.mpr (if_pos ho)

/-- What the observer sees asked was asked. -/
theorem shown_asked {x : Execution} {hw : Hw} {outside conf : Ctx → Bool} {clearance : Ctx → Nat}
    {release : Ctx → Nat → Bool} {chan level : Nat → Nat} {iso : Nat → Bool} {ℓ c q t : Nat}
    (h : (Obs.asked c q, t) ∈ x.lowOutputs hw outside conf clearance release chan level iso ℓ) :
    ∃ i, x.event i = some (.ask c q) := by
  obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨o, h1, h2⟩ := List.mem_map.mp h
    have h1 := Option.mem_toList.mp h1
    cases h2
    revert h1
    unfold Execution.obsOf
    split
    case h_2 c' q' he =>
      split
      · intro h1; cases h1; exact ⟨i, he⟩
      · exact nofun
    all_goals (repeat' split) <;> exact nofun
  · obtain ⟨o, h1, h2⟩ := List.mem_map.mp h
    have h1 := Option.mem_toList.mp h1
    cases h2
    exfalso
    revert h1
    unfold Execution.viewOf
    repeat' split
    all_goals exact nofun

theorem tell_dom (v : Nat) : ∀ n, (tellAt v n).ref.dom 0 = 0
  | 0 => rfl
  | n + 1 => by
    have h1 : (tells v n (tellAt v n)).2.ref.dom 0 = (tellAt v n).ref.dom 0 := by
      generalize tellAt v n = u
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => rfl
    exact h1.trans (tell_dom v n)

/-- The steps of the program up to its last question. -/
def tellSteps (v : Nat) : List Step :=
  [.tick 0 1 false, .touch 0 0 0, .ask 0 1, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨1, 1, v⟩, .tick 0 1 true,
    .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .ask 0 v, .tick 0 1 false, .touch 0 0 0]

theorem emit_did (u : CSys) (r : Option Step) (rd : Bool) (h : u.ref.dom 0 = 0) :
    CEv.emit (some (didEv u r rd)) = r.toList ++ [.tick 0 1 rd, .touch 0 0 0] := by
  rw [didEv, h]
  rfl

theorem tell_steps {v : Nat} (hv : v < 2 ^ 64) :
    emitted CEv.emit ((runOf (telling v) 6).map Prod.fst) = tellSteps v := by
  have h1 : (telling v 1).1 = some (didEv (tellAt v 1) (some (.ask 0 1)) false) := rfl
  show CEv.emit (some (didEv (tellAt v 0) none false)) ++ (CEv.emit (telling v 1).1 ++
    ([Step.recv 0 ⟨1, 1, v⟩] ++ (CEv.emit (some (didEv (tellAt v 3) none true)) ++
      (CEv.emit (some (didEv (tellAt v 4) none false)) ++ (CEv.emit (telling v 5).1 ++ []))))) = _
  rw [h1, tell_asks v hv, emit_did _ _ _ (tell_dom v 0), emit_did _ _ _ (tell_dom v 1), emit_did _ _ _ (tell_dom v 3),
    emit_did _ _ _ (tell_dom v 4), emit_did _ _ _ (tell_dom v 5)]
  rfl

/-- What such a run reads as. -/
theorem tell_read (v : Nat) (s : State) : readRun s [] (tellSteps v) =
    [.tick 0 1 false, .touch 0 0 0, .ask 0 1, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨1, 1, v⟩, .tick 0 1 true,
      .touch 0 0 0, .tick 0 1 false, .touch 0 0 0, .ask 0 v, .tick 0 1 false, .touch 0 0 0] := rfl

/-- **Noninterference in probability over A fails for a program that asks for a secret and shows it.** The secret
    arrives when the program has asked for it, and the program goes on after it. -/
theorem echo_leaks (S : Solo echoHead echoText) {h : Hw} (hh : PlainHw h)
    (hq : (stage.decl (refText echoHead echoText)).qlabel 1 = 1)
    (hr : (stage.decl (refText echoHead echoText)).random 1 = []) :
    ¬ ProbNoninterferent (stage.code (refText echoHead echoText)) (stage.decl (refText echoHead echoText)) h
      (stage.init (refText echoHead echoText)) 0 (stage.lowObs (refText echoHead echoText) h 0) := by
  have lt : ∀ {n : Nat}, n < 4 → n < 2 ^ 64 := fun h => Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right Nat.two_pos
    (Nat.le_of_ble_eq_true (rfl : Nat.ble 2 64 = true)))
  have h2 : 2 < 2 ^ 64 := lt (.step .refl)
  have h3 : 3 < 2 ^ 64 := lt .refl
  refine leak_refutes (f := telling 2) (g := telling 3) (n := 6) (telling_undrawn hr 2) (telling_undrawn hr 3)
    (telling_steps S hh hq hr h2) (telling_steps S hh hq hr h3) (fun n => tells_same _ _ _ _ _) (fun n x y => ?_)
    fun he => ?_
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact nofun
  · have h4 := congrArg Prod.fst he
    have read : ∀ v, v < 2 ^ 64 → (stage.readOfFrom (refText echoHead echoText)
        (stage.start (refText echoHead echoText)) (stage.init (refText echoHead echoText)).uarch
        (runOf (telling v) 6)).event = fun i =>
          (readRun (stage.start (refText echoHead echoText)) [] (tellSteps v))[i]? := by
      intro v hv
      unfold CodeModel.readOfFrom
      rw [tell_steps hv]
      rfl
    have h5 := asked_shown (hw := h) (outside := (stage.decl (refText echoHead echoText)).outside) (conf := h.confined)
      (clearance := (stage.decl (refText echoHead echoText)).clearance)
      (release := (stage.decl (refText echoHead echoText)).release)
      (chan := (stage.decl (refText echoHead echoText)).channelLevel)
      (level := (stage.decl (refText echoHead echoText)).level) (iso := h.isolated) (ℓ := 0) (c := 0) (q := 2) (i := 10)
      (x := stage.readOfFrom (refText echoHead echoText) (stage.start (refText echoHead echoText))
        (stage.init (refText echoHead echoText)).uarch (runOf (telling 2) 6))
      (by unfold CodeModel.readOfFrom; rw [tell_steps h2]; exact Nat.lt_of_sub_pos (Nat.succ_pos 2))
      (by rw [read 2 h2]; rfl) S.inside
    change _ ∈ (stage.lowObs (refText echoHead echoText) h 0 (runOf (telling 2) 6)).1 at h5
    rw [h4] at h5
    obtain ⟨i, h6⟩ := shown_asked h5
    rw [read 3 h3, tell_read] at h6
    have h7 := List.mem_of_getElem? h6
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at h7
    rcases h7 with h7 | h7
    · cases h7
    · cases h7

theorem echo_label (S : Solo echoHead echoText) : (stage.decl (refText echoHead echoText)).qlabel 1 = 1 := by
  show labelOfText _ 1 = 1
  unfold labelOfText channelOfText
  rw [S.lines]
  rfl

theorem echo_drawn (S : Solo echoHead echoText) (q : Nat) :
    (stage.decl (refText echoHead echoText)).random q = [] := by
  show (declLines (refText echoHead echoText)).foldl _ [] = []
  rw [S.lines]
  rfl

theorem echo_time (S : Solo echoHead echoText) (h : Hw) : timeKept (refText echoHead echoText) h := by
  unfold timeKept opensTiming
  rw [S.lines]
  exact nofun

theorem echo_ok : testText echoHead echoText = true := rfl

/-- Noninterference in probability over A is no empty leg: a refused text breaks it with a secret it asked for. -/
theorem probA_refuted : ∃ p h ℓ, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ timeKept p h ∧ ¬ ProbNoninterferent (stage.code p) (stage.decl p) h.simulated (stage.init p) ℓ
      (stage.lowObs p h.simulated ℓ) := by
  obtain ⟨h1, h2, h3, h4⟩ := testText_iff echo_ok
  have S := solo_of h1 h2
  exact ⟨_, _, 0, fun h => absurd (h4.symm.trans h) nofun, refText_well h1, refHw_rows h1 h3 false false, rfl, rfl,
    echo_time S _, echo_leaks S ⟨rfl, rfl, rfl⟩ (echo_label S) (echo_drawn S 1)⟩

end Gabbro.Core.Lang.M0a
