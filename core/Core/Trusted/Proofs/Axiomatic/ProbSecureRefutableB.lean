module

public import Core.Trusted.Axiomatic.ProbB
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  Noninterference in probability over B is not degenerate: an outside that lets a secret answer arrive, `5`
  or `0`, adds events that look the same to the observer at level `0`; an observation that shows the first
  answer tells the two apart with probability one.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The secret answer with payload `v`. -/
def secretB (v : Nat) : Message := ⟨0, 1, v⟩

/-- The execution of `n` secret answers `v` arriving at context `0`. -/
def recvExec (n v : Nat) : Execution where
  size := n
  event i := if i < n then some (.recv 0 (secretB v)) else none
  po i j := i < j ∧ j < n
  handoff _ _ := False
  domain0 _ := 0

/-- The outside lets one more secret answer `v` arrive. -/
def advB (v : Nat) : AdversaryB := fun h => recvExec (h.length + 1) v

/-- The execution `x` of `n` events is `n` secret answers `v` as far as a chain extending it can tell. -/
def RecvShape (v : Nat) (x : Execution) (n : Nat) : Prop :=
  x.size = n ∧ x.domain0 = (fun _ => 0) ∧ (∀ i, i < n → x.event i = some (.recv 0 (secretB v))) ∧
    ∀ i j, i < n → j < n → (x.po i j ↔ i < j) ∧ (x.handoff i j ↔ False)

theorem recvExec_shape (n v : Nat) : RecvShape v (recvExec n v) n :=
  ⟨rfl, rfl, fun _ hi => if_pos hi, fun _ _ _ hj => ⟨⟨fun h => h.1, fun h => ⟨h, hj⟩⟩, Iff.rfl⟩⟩

theorem empty_shape (v : Nat) : RecvShape v (Execution.ofList [] fun _ => 0) 0 :=
  ⟨rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ hi _ => absurd hi (Nat.not_lt_zero _)⟩

theorem rndB_none (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) :
    rndB (probDecl []) dom0 h x = none := by
  unfold rndB
  split <;> rfl

theorem lastExec_snoc (dom0 : Ctx → Nat) (h : List Execution) (x : Execution) : lastExec dom0 (h ++ [x]) = x := by
  simp only [lastExec, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]

theorem advB_reached (v : Nat) {h : List Execution} (hr : ReachedB (probDecl []) (fun _ => 0) (advB v) h) :
    RecvShape v (lastExec (fun _ => 0) h) h.length := by
  induction hr with
  | nil => exact empty_shape v
  | @step h d _ _ _ =>
    rw [rndB_none, lastExec_snoc, List.length_append, List.length_singleton]
    exact recvExec_shape (h.length + 1) v

theorem advB_new (v : Nat) {h : List Execution} (hr : ReachedB (probDecl []) (fun _ => 0) (advB v) h) :
    newEvent (fun _ => 0) h (advB v h) = some (.recv 0 (secretB v)) := by
  unfold newEvent
  rw [(advB_reached v hr).1, if_pos (show h.length < (advB v h).size from Nat.lt_succ_self _)]
  show (if h.length + 1 - 1 < h.length + 1 then some (Ev.recv 0 (secretB v)) else none) = _
  exact if_pos (by omega)

theorem advB_valid (v : Nat) : (advB v).Valid (fun _ => True) (probDecl []) (fun _ => 0) := by
  intro h d hr _
  have hp := advB_reached v hr
  unfold fillB
  rw [advB_new v hr]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, trivial⟩
  · rw [hp.1]
    exact Nat.le_succ _
  · rw [hp.2.1]
    rfl
  · intro i hi
    rw [hp.1] at hi
    rw [hp.2.2.1 i hi]
    show (if i = h.length + 1 - 1 then _ else (if i < h.length + 1 then some (Ev.recv 0 (secretB v)) else none)) = _
    rw [if_neg (by omega), if_pos (by omega)]
  · intro i j hi hj
    rw [hp.1] at hi hj
    rw [(hp.2.2.2 i j hi hj).1, (hp.2.2.2 i j hi hj).2]
    exact ⟨⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩, Iff.rfl⟩
  · rw [hp.1]
    rfl

theorem advB_pick (v : Nat) {h : List Execution} (hr : ReachedB (probDecl []) (fun _ => 0) (advB v) h) :
    (newEvent (fun _ => 0) h (advB v h)).map (pickB (probDecl []) 0 (advB v h)) = some (.recv 0 (secretB 0)) := by
  rw [advB_new v hr]
  show some (if Flows 1 0 then _ else _) = _
  rw [if_neg (by decide)]
  rfl

theorem advB_match (v w : Nat) {h h' : List Execution} (hr : ReachedB (probDecl []) (fun _ => 0) (advB v) h)
    (hr' : ReachedB (probDecl []) (fun _ => 0) (advB w) h') :
    PickMatchB (probDecl []) 0 (advB v h) (advB w h') (newEvent (fun _ => 0) h (advB v h))
      (newEvent (fun _ => 0) h' (advB w h')) := by
  refine ⟨?_, fun p q hp => ?_, fun p q hp => ?_, fun p q hp => ?_, fun p q hp => ?_, ?_,
    fun _ _ => by rw [advB_pick v hr, advB_pick w hr']⟩
  · rw [advB_new v hr, advB_new w hr']; rfl
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr] at hp; cases hp
  · rw [advB_new v hr, advB_new w hr']; rfl

/-- A write of `7` to location `0` by context `0`. -/
def shiftWrite : Ev := .access ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 7, none, 0, 0, 0⟩ none 0

/-- A read of `7` at location `0` reading from a write at index `0`. -/
def shiftRead0 : Ev := .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 7, some 0, 0, 0, 0⟩ none 0

/-- The same read, reading from the write at index `1` after one invisible tick. -/
def shiftRead1 : Ev := .access ⟨0, 0, false⟩ ⟨0, .read, 0, .rlx, 7, some 1, 0, 0, 0⟩ none 0

/-- Two reads of the same value from the same write are the same choice at level `0` although an
    invisible tick shifts every event index between them: `PickMatchB` compares the values read, not
    the indices `rf`. -/
theorem pickMatchB_shiftedRf_erfuellbar :
    PickMatchB (probDecl []) 0
        (Execution.ofList [shiftWrite, shiftRead0] (fun _ => 0))
        (Execution.ofList [.tick 0 5, shiftWrite, shiftRead1] (fun _ => 0))
        (some shiftRead0) (some shiftRead1) ∧
      (some shiftRead0).bind readValueB = some 7 ∧ (some shiftRead1).bind readValueB = some 7 ∧
      ((some shiftRead0).bind (fun e => match e with | .access _ ev _ _ => ev.rf | _ => none)) ≠
        ((some shiftRead1).bind (fun e => match e with | .access _ ev _ _ => ev.rf | _ => none)) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, fun p q hp => (by cases hp), fun p q hp hq => (Option.some.inj hp).symm.trans (Option.some.inj hq),
      fun p q hp => (by cases hp), fun p q hp => (by cases hp), rfl, ?_⟩
    intro hn _
    have hact : (some shiftRead0).bind (progCtx (probDecl [])) = some 0 := rfl
    rw [hact] at hn
    cases hn
  · intro h
    change (some (0 : Nat) : Option Nat) = some 1 at h
    cases h

open Classical in
theorem advB_prob (v : Nat) (P : List Execution → Prop) :
    probB (probDecl []) (fun _ => 0) (advB v) P 1 = if P ([] ++ [advB v []]) then 1 else 0 := by
  unfold probB expB
  simp only [expOfG, rndB_none]

/-- Noninterference in probability over B can fail: an observation that shows the first answer sees the
    secret. -/
theorem probNoninterferentB_refutable :
    ¬ ProbNoninterferentB (fun _ => True) (probDecl []) (fun _ => 0) 0
      (fun h => (lastExec (fun _ => 0) h).firstAnswer 0) := by
  intro h
  have hb : ∀ v, (advB v).BlindAt (probDecl []) (fun _ => 0) 0 (fun h => (lastExec (fun _ => 0) h).firstAnswer 0) :=
    fun v _ _ hr hr' _ => advB_match v v hr hr'
  have hs : (advB 5).SameLow (probDecl []) (fun _ => 0) 0 (fun h => (lastExec (fun _ => 0) h).firstAnswer 0)
      (advB 0) := fun _ _ hr hr' _ => advB_match 5 0 hr hr'
  have he := h _ _ (advB_valid 5) (advB_valid 0) (hb 5) (hb 0) hs 1 (fun o => o = some 5)
  rw [advB_prob, advB_prob] at he
  have h5 : (lastExec (fun _ => 0) ([] ++ [advB 5 []])).firstAnswer 0 = some 5 := rfl
  have h0 : ¬ (lastExec (fun _ => 0) ([] ++ [advB 0 []])).firstAnswer 0 = some 5 := by
    intro hc
    have hc' : (some 0 : Option Nat) = some 5 := hc
    cases hc'
  rw [if_pos h5, if_neg h0] at he
  exact one_ne_zero he

end Gabbro.Core.Axiomatic
