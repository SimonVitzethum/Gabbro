module

public import Core.Trusted.Proofs.Axiomatic.LegsRefutableB

/-
  The clean cuts of a link on B (`CleanCutB`) and the complete sessions (`SessionDoneB`): without any crash the session
  clause of `SystemKeptB` speaks of everything each end sees, sends that never arrive included; clean cuts exist after
  crashes of both ends and a complete session occurs; a cut a delivered message crosses is none.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Where no end of an authentic link crashes, everything each end sees on it from its first event on, up to any later
    event (and so up to a send that never arrives, and past it), walks the session of the link. -/
theorem systemKeptB_noCrash {E : Nat → Execution → Prop} {codes : Nat → Code} {decls : Nat → Decl} {hws : Nat → Hw}
    {n : Nat} {w : Wiring} (h : SystemKeptB E codes decls hws n w) {xs : Nat → Execution} {dlv : DlvB}
    (hsys : SysExecB E (fun k q => (decls k).qlabel q) (fun k => (hws k).authenticLink) n w xs dlv) {l : Link}
    (hl : l ∈ w) (ha : (hws l.a).authenticLink = true) (hb : (hws l.b).authenticLink = true) {q : Nat}
    {ts : List (Nat × Bool × Nat × Nat)} (hse : (decls l.a).session l.ch₁ = some (q, false, ts))
    (hc : ∀ k ∈ [l.a, l.b], ∀ i, isCrash ((xs k).event i) = false) (k : Nat) (hk : k ∈ [l.a, l.b]) (m : Nat) :
    (walksSession ts 0 ((List.range m).filterMap (endStep l xs dlv k))).isSome := by
  have hpeer : ∀ c, isCrash ((xs (linkSide l k).2.2.1).event c) = false := by
    intro c
    unfold linkSide
    split
    · exact hc l.b (List.mem_cons_of_mem _ List.mem_cons_self) c
    · exact hc l.a List.mem_cons_self c
  exact (h.1 xs dlv hsys).1 l hl ha hb q ts hse k hk 0 0 m (cleanCutB_zero l xs dlv k)
    fun m' _ => ⟨fun _ => hc k hk m', fun _ c _ _ _ _ => hpeer c⟩

/-- Both ends crash; then program `1` sends question `1` on the link and program `0` receives it. -/
def cutExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.crash, .recv 0 ⟨3, 0, 0⟩] fun _ => 0
  else Execution.ofList [.crash, .send 0 ⟨1, 0, 0⟩ 8 false none] fun _ => 0

/-- The send of program `1` arrives at the second event of program `0`. -/
def cutDlv (k i j : Nat) : Bool := decide (k = 1 ∧ i = 1 ∧ j = 1)

/-- Satisfiable: the crashes of both ends are a clean cut, the message after them is the first of a new session, and the
    session of one message is complete. -/
theorem sessionDoneB_bothCrash_erfuellbar : CleanCutB oneLink cutExecs cutDlv 0 0 0 ∧
    isCrash ((cutExecs 0).event 0) = true ∧ isCrash ((cutExecs 1).event 0) = true ∧
    SessionDoneB [(0, true, 1, 0)] oneLink cutExecs cutDlv 0 := by
  refine ⟨cleanCutB_zero _ _ _ _, rfl, rfl, 0, 0, cleanCutB_zero _ _ _ _, fun i' j' h => ?_, rfl⟩
  rcases h.1 with h0 | h0
  · exact Nat.le_of_eq h0
  · match i', h0 with
    | 0, _ => exact Nat.le_refl 0
    | 1, h0 => cases h0
    | i + 2, h0 =>
      have hn : (cutExecs 0).event (i + 2) = none := by
        change ([Ev.crash, .recv 0 ⟨3, 0, 0⟩] : List Ev)[i + 2]? = none
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil]
      rw [hn] at h0
      cases h0

/-- A session whose question got no answer is not complete: waiting for ever in its middle is not excused. -/
theorem sessionDoneB_midway_refutable :
    ¬ SessionDoneB [(0, false, 1, 1), (1, true, 1, 0)] oneLink linkedExecs linkedDlv 1 := by
  rintro ⟨i, j, h, -, hw⟩
  have h0 : i = 0 := by
    rcases h.1 with h0 | h0
    · exact h0
    · match i, h0 with
      | 0, _ => rfl
      | i + 1, h0 =>
        have hn : (linkedExecs 1).event (i + 1) = none := by
          change ([Ev.recv 0 ⟨4, 0, 0⟩] : List Ev)[i + 1]? = none
          rw [List.getElem?_cons_succ, List.getElem?_nil]
        rw [hn] at h0
        cases h0
  subst h0
  cases (show some 1 = some 0 from hw)

/-- Program `0` sends and crashes; program `1` crashes and then receives the message. -/
def staleExecs (k : Nat) : Execution :=
  if k = 0 then Execution.ofList [.send 0 ⟨1, 0, 0⟩ 7 false none, .crash] fun _ => 0
  else Execution.ofList [.crash, .recv 0 ⟨4, 0, 0⟩] fun _ => 0

/-- The crashes of both ends are no clean cut when a message sent before the one arrived after the other. -/
theorem cleanCutB_stale_refutable :
    ¬ CleanCutB oneLink staleExecs (fun k i j => decide (k = 0 ∧ i = 0 ∧ j = 1)) 0 1 0 := by
  intro h
  exact absurd ((h.2.2 0 1 (Or.inl ⟨rfl, rfl⟩)).1 Nat.zero_lt_one) (Nat.not_lt_zero 1)

end Gabbro.Core.Axiomatic
