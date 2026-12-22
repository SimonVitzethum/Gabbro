module

public import Core.Trusted.Axiomatic.Sites
public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Axiomatic.OfEvents
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Core.Trusted.Proofs.Ideal.IdealSound
public import Core.Trusted.Proofs.Axiomatic.Extra.LegsTwo

/-
  The legs that machine B states as machine A does are not degenerate: an instruction without an effect at
  an address mapped to a site of an effect breaks the faithfulness of effects in B, and a message that a
  linked program sends against the session of its link breaks the composition in B.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Code whose only instruction, at the entry of every context, sets a register: no effect. -/
def constCode : Code := { instr := fun pc => if pc = 0 then some (.const 0 0) else none, entry := fun _ => 0 }

/-- The execution without events. -/
def emptyExec : Execution := Execution.ofList [] fun _ => 0

theorem emptyExec_eventsOf (c : Ctx) : emptyExec.EventsOf c [] := by
  refine ⟨fun i e hi _ => ?_, (fun p hp => nomatch hp), List.Pairwise.nil⟩
  change ([] : List Ev)[i]? = some e at hi
  rw [List.getElem?_nil] at hi
  cases hi

/-- An instruction without an effect at an address mapped to a site of allocations breaks the faithfulness
    of effects in B. -/
theorem effectsFaithfulB_refutable :
    ¬ EffectsFaithfulB (fun x => x = emptyExec) constCode plainHw (fun _ => false) [[.alloc]] (fun _ => some 0)
      (fun _ => false) := by
  intro h
  have hv : Visits emptyExec constCode plainHw 0 (TCtl.init constCode 0) [] (TCtl.init constCode 0) [] :=
    .here (.done _)
  have h2 := (h.2.2 emptyExec rfl 0 [] _ [] (.const 0 0) rfl rfl (Or.inl rfl) (emptyExec_eventsOf 0)
    _ (Or.inr rfl) hv rfl rfl).2
  exact (h2 0 [.alloc] rfl rfl).2.1 _ (Silent.const 0 0)

/-- One link from program `0`, sending on channel `7` to context `0` of program `1` as question `4`, and
    back on channel `8` to context `0` of program `0` as question `3`. -/
def oneLink : Link := ⟨0, 1, 7, 0, 3, 8, 0, 4⟩

/-- Program `0` sends one message of question `1` on the link; program `1` receives it. -/
def linkedExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] fun _ => 0
  else Execution.ofList [.recv 0 ⟨4, 0, 0⟩] fun _ => 0

/-- The send of program `0` arrives as the first event of program `1`. -/
def linkedDlv (k i j : Nat) : Bool := decide (k = 0 ∧ i = 0 ∧ j = 0)

/-- Declarations whose session on channel `7` allows only question `0` from its start. -/
def sessionDecl : Decl := { probDecl [] with session := fun ch => if ch = 7 then some (3, false, [(0, false, 0, 1)]) else none }

theorem linkedDlv_eq {k i j : Nat} (h : linkedDlv k i j = true) : k = 0 ∧ i = 0 ∧ j = 0 := by
  simp only [linkedDlv, decide_eq_true_eq] at h
  exact h

/-- The receiving context of the linked execution has not ended: its only event is the arrival. -/
theorem linkedExecs_notEnded : (linkedExecs 1).NotEnded 0 := by
  intro i shp hi
  rcases hi with hi | ⟨_, _, _, hi⟩ <;>
    cases i with
    | zero =>
      have h0 : (linkedExecs 1).event 0 = some (.recv 0 ⟨4, 0, 0⟩) := rfl
      rw [h0] at hi
      cases hi
    | succ i =>
      have h1 : (linkedExecs 1).event (i + 1) = none := by
        show ([Ev.recv 0 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
        rw [List.getElem?_cons_succ, List.getElem?_nil]
      rw [h1] at hi
      cases hi

theorem linked_sysExec : SysExecB (fun k x => x = linkedExecs k) (fun _ _ => 0) (fun _ => true) 2 [oneLink] linkedExecs linkedDlv := by
  refine ⟨fun k _ => rfl, fun k i j h => ?_, fun k i i' j j' h h' _ hi _ => ?_,
    fun k k' i i' j j' h h' _ _ => ?_,
    fun j idx c m hj he _ _ => ?_, fun k _ => k, fun k i j _ hij hj => ?_, fun k i j x h hx => ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    exact ⟨Nat.zero_lt_two, 0, ⟨1, 0, 0⟩, 7, false, none, ⟨7, 1, 0, 4⟩, rfl, rfl,
      fun i' _ hi' _ => absurd hi' (Nat.not_lt_zero i'), ⟨4, 0, 0⟩, rfl, rfl, rfl, fun _ => rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    obtain ⟨_, rfl, rfl⟩ := linkedDlv_eq h'
    exact absurd hi (Nat.lt_irrefl 0)
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h'
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  · match j, idx, hj, he with
    | 0, i, _, he =>
      exfalso
      cases i with
      | zero => cases he
      | succ i =>
        change [Ev.send 0 ⟨1, 0, 0⟩ 7 false none][i + 1]? = _ at he
        rw [List.getElem?_cons_succ, List.getElem?_nil] at he
        cases he
    | 1, 0, _, _ => exact ⟨0, 0, rfl, rfl⟩
    | 1, i + 1, _, he =>
      exfalso
      change [Ev.recv 0 ⟨4, 0, 0⟩][i + 1]? = _ at he
      rw [List.getElem?_cons_succ, List.getElem?_nil] at he
      cases he
    | j + 2, _, hj, _ => omega
  · have hs : (linkedExecs k).size = 1 := by
      unfold linkedExecs
      split <;> rfl
    omega
  · obtain ⟨rfl, rfl, rfl⟩ := linkedDlv_eq h
    have hw : sendWire [oneLink] linkedExecs 0 0 = some ⟨7, 1, 0, 4⟩ := rfl
    rw [hw] at hx
    cases hx
    exact Nat.zero_lt_one

/-- A message sent on a link against the session of the link breaks the composition in B. -/
theorem systemKeptB_refutable :
    ¬ SystemKeptB (fun k x => x = linkedExecs k) (fun _ => constCode) (fun _ => sessionDecl)
      (fun _ => { plainHw with authenticLink := true }) 2
      [oneLink] := by
  intro h
  have hw := ((h.1 linkedExecs linkedDlv linked_sysExec).1 oneLink (List.mem_singleton_self _) rfl rfl
    3 [(0, false, 0, 1)] rfl).1
  have hf : walksSessionStarts [(0, false, 0, 1)] 0 (endViewSeg oneLink linkedExecs linkedDlv oneLink.a) = false := rfl
  rw [hf] at hw
  cases hw

/-- Program `0` sends one message of question `0` on the link; program `1` receives it twice. -/
def dupExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨0, 0, 0⟩ 7 false none] fun _ => 0
  else Execution.ofList [.recv 0 ⟨4, 0, 0⟩, .recv 0 ⟨4, 0, 0⟩] fun _ => 0

/-- The one send of program `0` arrives at both events of program `1`: a duplicate delivery, bound to
    the send it duplicates. -/
def dupDlv (k i j : Nat) : Bool := decide (k = 0 ∧ i = 0 ∧ (j = 0 ∨ j = 1))

theorem dupDlv_eq {k i j : Nat} (h : dupDlv k i j = true) :
    k = 0 ∧ i = 0 ∧ (j = 0 ∨ j = 1) := by
  simp only [dupDlv, decide_eq_true_eq] at h
  exact h

/-- Without `authenticLink` the duplicated arrival is a system execution of B: the one send is delivered
    at both receiving events, each with the wire's question and declared label. -/
theorem dup_sysExec :
    SysExecB (fun k x => x = dupExecs k) (fun _ _ => 0) (fun _ => false) 2 [oneLink] dupExecs dupDlv := by
  refine ⟨fun k _ => rfl, fun k i j h => ?_, fun k i i' j j' h h' _ hi _ => ?_,
    fun k k' i i' j j' h h' _ hauth => ?_,
    fun j idx c m _ _ _ hauth => (Bool.false_ne_true hauth).elim, fun k i => 2 * k + i,
    fun k i j _ hij _ => by show 2 * k + i < 2 * k + j; exact Nat.add_lt_add_left hij _, fun k i j x h hx => ?_⟩
  · obtain ⟨rfl, rfl, hj⟩ := dupDlv_eq h
    have h0 : (dupExecs 1).event 0 = some (.recv 0 ⟨4, 0, 0⟩) := rfl
    have h1 : (dupExecs 1).event 1 = some (.recv 0 ⟨4, 0, 0⟩) := rfl
    refine ⟨Nat.zero_lt_two, 0, ⟨0, 0, 0⟩, 7, false, none, ⟨7, 1, 0, 4⟩, rfl, rfl, ?_,
      ⟨4, 0, 0⟩, ?_, rfl, rfl, fun hm => rfl⟩
    · intro i' shp hi' hend
      rcases hj with rfl | rfl
      · exact absurd hi' (Nat.not_lt_zero i')
      · have hi0 : i' = 0 := Nat.lt_one_iff.mp hi'
        subst hi0
        rw [h0] at hend
        rcases hend with hend | ⟨_, _, _, hend⟩ <;> cases hend
    · rcases hj with rfl | rfl
      · exact h0
      · exact h1
  · obtain ⟨rfl, rfl, _⟩ := dupDlv_eq h
    obtain ⟨_, rfl, _⟩ := dupDlv_eq h'
    exact absurd hi (Nat.lt_irrefl 0)
  · obtain ⟨rfl, rfl, _⟩ := dupDlv_eq h
    obtain ⟨rfl, rfl, _⟩ := dupDlv_eq h'
    have hw : sendWire [oneLink] dupExecs 0 0 = some ⟨7, 1, 0, 4⟩ := rfl
    rw [hw] at hauth
    cases hauth
  · obtain ⟨rfl, rfl, _⟩ := dupDlv_eq h
    have hw : sendWire [oneLink] dupExecs 0 0 = some ⟨7, 1, 0, 4⟩ := rfl
    rw [hw] at hx
    cases hx
    show 2 * 0 + 0 < 2 * 1 + j
    simp only [mul_zero, mul_one, add_zero]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_two (Nat.le_add_right 2 j)

/-- A duplicating wire without `authenticLink` breaks the naive session leg on B: the duplicated send is
    a system execution, yet the receiving end's view is two arrivals of the one send, which does not walk
    the one-step session the send was made in. -/
theorem dupWire_refutableB :
    ∃ (xs : Nat → Execution) (dlv : DlvB),
      SysExecB (fun k x => x = xs k) (fun _ _ => 0) (fun _ => false) 2 [oneLink] xs dlv ∧
      dlv 0 0 0 = true ∧ dlv 0 0 1 = true ∧
      walksSessionStarts [(0, false, 0, 1)] 0 (endViewSeg oneLink xs dlv oneLink.b) = false :=
  ⟨dupExecs, dupDlv, dup_sysExec, rfl, rfl, rfl⟩

/-- Satisfiable: a context that has not ended since the last crash waits on a fed question at the end of
    the empty execution (`WaitsOnB` with its not-ended conjunct, as `WaitingB` has). -/
theorem waitsOnB_notEnded_erfuellbar : ∃ (w : Wiring) (code : Code) (hw : Hw) (k k' : Nat)
    (x : Execution) (c : Ctx), WaitsOnB w code hw k k' x c ∧ x.NotEnded c := by
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  have hne : emptyExec.NotEnded 0 := by
    intro i shp hi
    have h1 : emptyExec.event i = none := List.getElem?_nil
    rcases hi with hi | ⟨_, _, _, hi⟩ <;> rw [h1] at hi <;> cases hi
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], { instr := fun _ => some (.take 0 0), entry := fun _ => 0 },
    plainHw, 1, 0, emptyExec, 0, ⟨[], TCtl.init _ 0, TCtl.init _ 0, 0, 0, Or.inl rfl, hne, emptyExec_eventsOf 0,
    Or.inr rfl, .here (.done _), rfl, rfl, ⟨⟨0, 1, 0, 0⟩, by rw [ho]; exact List.mem_cons_self, rfl, rfl, rfl⟩, ?_⟩, hne⟩
  intro j msg hj
  have h1 : emptyExec.event j = none := List.getElem?_nil
  rw [h1] at hj
  cases hj

/-- Satisfiable: a context whose only execution has one act and cannot extend in its execution set to a
    synchronising event or an owed touch has fewer than `n` acts and is counted by `StepsWithoutEndB`
    through its deadlock. -/
theorem stepsWithoutEndB_blocked_erfuellbar :
    ∃ (E : Execution → Prop) (dom0 : Ctx → Nat) (c : Ctx) (n : Nat) (h : List Execution),
      StepsWithoutEndB E (fun _ => false) dom0 c n h ∧
        ¬ ProgressEnabledB E (fun _ => false) (lastExec dom0 h) c ∧
        (lastExec dom0 h).actsOf c < n ∧ (lastExec dom0 h).event 0 = some (.ask c 7) := by
  have hblocked : ¬ ProgressEnabledB (fun x => x = Execution.ofList [.ask 0 7] (fun _ => 0))
      (fun _ => false) (Execution.ofList [.ask 0 7] (fun _ => 0)) 0 := by
    rintro ⟨y, rfl, -, -, hdisj⟩
    have hnone : ∀ i, 1 ≤ i → (Execution.ofList [.ask 0 7] (fun _ => 0)).event i = none := by
      intro i hi
      cases i with
      | zero => omega
      | succ i =>
        show ([Ev.ask 0 7] : List Ev)[i + 1]? = none
        rw [List.getElem?_cons_succ, List.getElem?_nil]
    rcases hdisj with ⟨i, hi, hadv⟩ | ⟨i, cell, w, -, hi, htev, -, -⟩
    · obtain ⟨e, he, -, -, -⟩ := hadv
      rw [hnone i hi] at he
      cases he
    · rw [hnone i hi] at htev
      cases htev
  have hne : ∀ i shp, (Execution.ofList [.ask 0 7] (fun _ => 0)).event i ≠ some (.endCtx 0 shp) := by
    intro i shp hi
    cases i with
    | zero =>
      have h0 : (Execution.ofList [.ask 0 7] (fun _ => 0)).event 0 = some (.ask 0 7) := rfl
      rw [h0] at hi
      cases hi
    | succ i =>
      have h1 : (Execution.ofList [.ask 0 7] (fun _ => 0)).event (i + 1) = none := by
        show ([Ev.ask 0 7] : List Ev)[i + 1]? = none
        rw [List.getElem?_cons_succ, List.getElem?_nil]
      rw [h1] at hi
      cases hi
  have hacts : (Execution.ofList [.ask 0 7] (fun _ => 0)).actsOf 0 = 0 := by
    have hnot : ∀ i, ¬ ∃ d _rd, (Execution.ofList [.ask 0 7] (fun _ => 0)).event i =
        some (.tick 0 d _rd) := by
      intro i
      cases i with
      | zero =>
        rintro ⟨d, _rd, hd2⟩
        have he : (Execution.ofList [.ask 0 7] (fun _ => 0)).event 0 = some (.ask 0 7) := rfl
        rw [he] at hd2
        injection hd2 with hcontra
        cases hcontra
      | succ i =>
        rintro ⟨d, _rd, hd2⟩
        have he : (Execution.ofList [.ask 0 7] (fun _ => 0)).event (i + 1) = none := by
          show ([Ev.ask 0 7] : List Ev)[i + 1]? = none
          rw [List.getElem?_cons_succ, List.getElem?_nil]
        rw [he] at hd2
        cases hd2
    have hd : ∀ i, ¬ @Decidable.decide (∃ d _rd, (Execution.ofList [.ask 0 7] (fun _ => 0)).event i =
        some (.tick 0 d _rd)) (Classical.propDecidable _) = true :=
      fun i hdec => hnot i ((@decide_eq_true_iff _ (Classical.propDecidable _)).mp hdec)
    unfold Execution.actsOf
    rw [show (Execution.ofList [.ask 0 7] (fun _ => 0)).size = 1 from rfl, List.range_one,
      List.filter_cons_of_neg (p := fun i => @Decidable.decide (∃ d _rd,
        (Execution.ofList [.ask 0 7] (fun _ => 0)).event i = some (.tick 0 d _rd))
        (Classical.propDecidable _)) (a := 0) (hd 0)]
    rfl
  exact ⟨fun x => x = Execution.ofList [.ask 0 7] (fun _ => 0), fun _ => 0, 0, 3,
    [Execution.ofList [.ask 0 7] (fun _ => 0)],
    ⟨Or.inr (Or.inr hblocked), hne⟩, hblocked,
    by show (Execution.ofList [.ask 0 7] (fun _ => 0)).actsOf 0 < 3; rw [hacts]; omega, rfl⟩

/-- Satisfiable: the linked send arrives at its wire's context, which has not ended, in a system
    execution of B (arrival only at a not-ended destination). -/
theorem arrivalLiveB_erfuellbar :
    ∃ (E : Nat → Execution → Prop) (qlabel : Nat → Nat → Nat) (auth : Nat → Bool) (n : Nat) (w : Wiring)
      (xs : Nat → Execution) (dlv : DlvB),
      SysExecB E qlabel auth n w xs dlv ∧ (xs 1).NotEnded 0 ∧ dlv 0 0 0 = true :=
  ⟨fun k x => x = linkedExecs k, fun _ _ => 0, fun _ => true, 2, [oneLink], linkedExecs, linkedDlv,
    linked_sysExec, linkedExecs_notEnded, rfl⟩

/-- Satisfiable: an answer on a fed question at a context the wire does not name is no arrival in a
    system execution of B (authenticity is context-exact), while a wire to the answering program exists. -/
theorem sysExecB_dst_erfuellbar :
    ∃ (xs : Nat → Execution) (dlv : DlvB),
      SysExecB (fun k x => x = xs k) (fun _ _ => 0) (fun _ => true) 2 [oneLink] xs dlv ∧
      (xs 1).event 0 = some (.recv 1 ⟨4, 0, 0⟩) ∧
      (∃ k' x, x ∈ Wiring.out [oneLink] k' ∧ x.prog = 1 ∧ x.qid = 4) := by
  have hout : ∀ kk (y : Wire), y ∈ Wiring.out [oneLink] kk →
      (kk = 0 ∧ y = ⟨7, 1, 0, 4⟩) ∨ (kk = 1 ∧ y = ⟨8, 0, 0, 3⟩) := by
    intro kk y hy
    by_cases hk0 : kk = 0
    · subst hk0
      have ho : Wiring.out [oneLink] 0 = [⟨7, 1, 0, 4⟩] := rfl
      rw [ho, List.mem_singleton] at hy
      exact Or.inl ⟨rfl, hy⟩
    · by_cases hk1 : kk = 1
      · subst hk1
        have ho : Wiring.out [oneLink] 1 = [⟨8, 0, 0, 3⟩] := rfl
        rw [ho, List.mem_singleton] at hy
        exact Or.inr ⟨rfl, hy⟩
      · have ho : Wiring.out [oneLink] kk = [] := by
          have h0 : (0 : Nat) ≠ kk := fun h => hk0 h.symm
          have h1 : (1 : Nat) ≠ kk := fun h => hk1 h.symm
          unfold Wiring.out oneLink
          simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
            List.append_nil]
        rw [ho] at hy
        cases hy
  refine ⟨fun k => if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
      else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0), fun _ _ _ => false,
    ⟨fun k _ => rfl, ?_, ?_, ?_, ?_, fun _ i => i, fun k i j _ hij _ => hij, ?_⟩, rfl,
    ⟨0, ⟨7, 1, 0, 4⟩, by
      have ho : Wiring.out [oneLink] 0 = [⟨7, 1, 0, 4⟩] := rfl
      rw [ho]; exact List.mem_cons_self, rfl, rfl⟩⟩
  · intro k i j h
    exact (Bool.false_ne_true h).elim
  · intro k i i' j j' h _ _ _ _
    exact (Bool.false_ne_true h).elim
  · intro k k' i i' j j' h _ _ _
    exact (Bool.false_ne_true h).elim
  · intro j idx c m _ he hwire _
    obtain ⟨k', x, hx, hprog, hdst, -⟩ := hwire
    rcases hout k' x hx with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · have hc : c = 0 := hdst.symm
      subst hc
      have hj1 : j = 1 := hprog.symm
      subst hj1
      cases idx with
      | zero =>
        have h0 : (if (1 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
            else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
            some (.recv 1 ⟨4, 0, 0⟩) := rfl
        rw [h0] at he
        cases he
      | succ i =>
        have h1 : (if (1 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
            else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) = none := by
          show ([Ev.recv 1 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
          rw [List.getElem?_cons_succ, List.getElem?_nil]
        rw [h1] at he
        cases he
    · cases idx with
      | zero =>
        by_cases hj0 : j = 0
        · subst hj0
          have h0 : (if (0 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
              some (.send 0 ⟨1, 0, 0⟩ 7 false none) := rfl
          rw [h0] at he
          cases he
        · have hc : c = 0 := hdst.symm
          change (if j = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
              some (.recv c m) at he
          rw [if_neg hj0] at he
          have h1 : (Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event 0 =
              some (.recv 1 ⟨4, 0, 0⟩) := rfl
          rw [h1] at he
          cases he
          exact absurd hc (by decide)
      | succ i =>
        by_cases hj0 : j = 0
        · subst hj0
          have h1 : (if (0 : Nat) = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) = none := by
            show ([Ev.send 0 ⟨1, 0, 0⟩ 7 false none] : List Ev)[i + 1]? = none
            rw [List.getElem?_cons_succ, List.getElem?_nil]
          rw [h1] at he
          cases he
        · change (if j = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none] (fun _ => 0)
              else Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) =
              some (.recv c m) at he
          rw [if_neg hj0] at he
          have h1 : (Execution.ofList [.recv 1 ⟨4, 0, 0⟩] (fun _ => 0)).event (i + 1) = none := by
            show ([Ev.recv 1 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
            rw [List.getElem?_cons_succ, List.getElem?_nil]
          rw [h1] at he
          cases he
  · intro k i j x h _
    exact (Bool.false_ne_true h).elim

/-- Satisfiable: after crashes of both ends, the first arrival of a post-crash peer message begins a new
    segment of the end's view (`endViewSeg` marker), and the new segment walks its session from the start. -/
theorem systemKeptB_bothCrash_erfuellbar :
    ∃ (l : Link) (xs : Nat → Execution) (dlv : DlvB),
      endViewSeg l xs dlv l.a = [none, some (true, 1)] ∧
      walksSessionStarts [(0, true, 1, 1)] 0 (endViewSeg l xs dlv l.a) = true ∧
      (∃ i, (xs l.a).event i = some .crash) ∧ (∃ i, (xs l.b).event i = some .crash) := by
  refine ⟨oneLink, fun k => if k = 0 then Execution.ofList [.crash, .recv 0 ⟨4, 0, 0⟩] (fun _ => 0)
      else Execution.ofList [.crash, .send 0 ⟨1, 0, 0⟩ 8 false none] (fun _ => 0),
    fun k i j => decide (k = 1 ∧ i = 1 ∧ j = 1), rfl, ?_, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  rw [show endViewSeg oneLink _ _ oneLink.a = [none, some (true, 1)] from rfl]; rfl

end Gabbro.Core.Axiomatic
