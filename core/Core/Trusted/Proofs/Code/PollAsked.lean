module

public import Core.Trusted.Axiomatic.ComposeB
public import Core.Trusted.Proofs.Asked
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Code for the poller (context `1`, at the load at address `10`) and the device (context `0`, asking
    question `7`, taking the answer, asking again and standing at its next take). -/
def pollCodeB : Code :=
  { instr := fun pc => if pc = 0 then some (.const 0 7) else if pc = 1 then some (.ask 0)
      else if pc = 2 then some (.take 0 0) else if pc = 3 then some (.ask 0)
      else if pc = 4 then some (.take 0 0)
      else if pc = 10 then some (.load 0 0 0 .na 0 1) else none,
    entry := fun c => if c = 1 then 10 else 0 }

/-- The execution: context `2` allocates the shared cell and shares it to the device and the poller, then
    the device asks, receives one answer and asks again, with its ticks and touches. -/
def pollExecB : Execution := Execution.ofList
  [.alloc 2 0 1 0 0 0 .data 0 0 (fun _ => none) 0, .share 2 0 ⟨0, 0, true⟩ 0, .share 2 1 ⟨0, 0, false⟩ 0,
   .tick 0 1 false, .touch 0 0 0, .ask 0 7, .tick 0 1 false, .touch 0 0 0, .recv 0 ⟨7, 0, 0⟩,
   .tick 0 1 true, .touch 0 0 0, .ask 0 7, .tick 0 1 false, .touch 0 0 0] (fun _ => 0)

/-- The device's events in `pollExecB`, by index: its ticks, touches, asks and the one answer taken. -/
def pollEvsB : List (Nat × Ev) :=
  ((List.range pollExecB.size).filterMap fun i => pollExecB.event i |>.map fun e => (i, e)).filter
    (fun p => p.2.ctx == 0 && !(p.2.ofHw) || match p.2 with | .crash => true | _ => false)

/-- Every event of `pollExecB` is one of its fourteen listed events. -/
theorem pollExecB_event_cases {i : Nat} {e : Ev} (h : pollExecB.event i = some e) :
    e = .alloc 2 0 1 0 0 0 .data 0 0 (fun _ => none) 0 ∨ e = .share 2 0 ⟨0, 0, true⟩ 0 ∨
    e = .share 2 1 ⟨0, 0, false⟩ 0 ∨ e = .tick 0 1 false ∨ e = .touch 0 0 0 ∨ e = .ask 0 7 ∨
    e = .tick 0 1 false ∨ e = .touch 0 0 0 ∨ e = .recv 0 ⟨7, 0, 0⟩ ∨ e = .tick 0 1 true ∨
    e = .touch 0 0 0 ∨ e = .ask 0 7 ∨ e = .tick 0 1 false ∨ e = .touch 0 0 0 := by
  have hm := List.mem_of_getElem? h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact hm

/-- No event of `pollExecB` switches a domain or spawns, so context `0` is in domain `0` at every index. -/
theorem pollExecB_domainAt (i : Nat) : pollExecB.DomainAt 0 i 0 := by
  refine Or.inr ⟨fun s d' _ _ hs => ?_, Or.inr ⟨fun s c0 d' hs => ?_, rfl⟩⟩
  · have hm := pollExecB_event_cases hs
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h
  · have hm := pollExecB_event_cases hs
    rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h

/-- The device's events in `pollExecB` are exactly its listed ticks, touches, asks and answer. -/
theorem pollEvsB_eq : pollEvsB =
    [(3, .tick 0 1 false), (4, .touch 0 0 0), (5, .ask 0 7), (6, .tick 0 1 false), (7, .touch 0 0 0),
     (8, .recv 0 ⟨7, 0, 0⟩), (9, .tick 0 1 true), (10, .touch 0 0 0), (11, .ask 0 7),
     (12, .tick 0 1 false), (13, .touch 0 0 0)] := rfl

/-- `pollEvsB` lists exactly the events of context `0` in `pollExecB`, in happens-before order. -/
theorem pollExecB_eventsOf : pollExecB.EventsOf 0 pollEvsB := by
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hctx
    have hlt : i < pollExecB.size := (List.getElem?_eq_some_iff.mp hi).1
    unfold pollEvsB
    refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨i, List.mem_range.mpr hlt,
      by simp only [hi, Option.map_some]⟩, ?_⟩
    rcases hctx with ⟨h1, h2⟩ | hcrash
    · simp only [h1, h2, Bool.or_eq_true, Bool.and_eq_true]
      exact Or.inl ⟨rfl, rfl⟩
    · rcases hcrash with hcr | hcr
      · subst hcr
        rw [Bool.or_eq_true]
        exact Or.inr rfl
      · subst hcr
        exfalso
        rcases pollExecB_event_cases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          cases h
  · intro p hp
    unfold pollEvsB at hp
    rw [List.mem_filter] at hp
    obtain ⟨hp1, hp2⟩ := hp
    rw [List.mem_filterMap] at hp1
    obtain ⟨i, -, hip⟩ := hp1
    obtain ⟨e, hev, rfl⟩ := Option.map_eq_some_iff.mp hip
    refine ⟨hev, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq_true_eq, Bool.not_eq_true'] at hp2
    rcases hp2 with ⟨h1, h2⟩ | hmatch
    · exact Or.inl ⟨h1, h2⟩
    · cases e <;> first
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | cases hmatch
  · rw [pollEvsB_eq]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
      (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil))))))))))
    all_goals
      intro y hy
      fin_cases hy <;> exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Satisfiable: a poller waits in B on a device that itself waits at a take of a second question
    outstanding (more asks than answers since the last crash, the one answer taken), in its second
    round of the question. -/
theorem waitingB_pollAsked_erfuellbar :
    ∃ (x : Execution) (code : Code) (hw : Hw) (device : Ctx → Bool) (c : Ctx),
      x.WaitingB code hw device c := by
  have hnot1 : pollExecB.NotEnded 1 := by
    intro i shp hi
    rcases hi with hi | ⟨_, _, _, hi⟩ <;>
      (rcases pollExecB_event_cases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h)
  have hnot0 : pollExecB.NotEnded 0 := by
    intro i shp hi
    rcases hi with hi | ⟨_, _, _, hi⟩ <;>
      (rcases pollExecB_event_cases hi with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h)
  have hev1 : pollExecB.EventsOf 1 [] := by
    refine ⟨?_, ?_, List.Pairwise.nil⟩
    · intro i e hi hctx
      rcases pollExecB_event_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl <;>
        rcases hctx with ⟨h1, -⟩ | h2 | h2
      all_goals
        first
        | cases h1
        | cases h2
    · intro p hp
      cases hp
  have hheld1 : pollExecB.heldList 1 pollExecB.size = [⟨0, 0, false⟩] := rfl
  have hheld0 : pollExecB.heldList 0 pollExecB.size = [⟨0, 0, true⟩] := rfl
  have hrecv : ∀ k (msg' : Message), pollExecB.event k = some (.recv 0 msg') → k = 8 := by
    intro k msg' hk
    have hk' : ([.alloc 2 0 1 0 0 0 .data 0 0 (fun _ => none) 0, .share 2 0 ⟨0, 0, true⟩ 0,
        .share 2 1 ⟨0, 0, false⟩ 0, .tick 0 1 false, .touch 0 0 0, .ask 0 7, .tick 0 1 false, .touch 0 0 0,
        .recv 0 ⟨7, 0, 0⟩, .tick 0 1 true, .touch 0 0 0, .ask 0 7, .tick 0 1 false, .touch 0 0 0] : List Ev)[k]? =
        some (.recv 0 msg') := hk
    have hlt : k < 14 := (List.getElem?_eq_some_iff.mp hk).1
    interval_cases k <;> first | rfl | cases hk'
  have hnocash : ∀ k, pollExecB.event k ≠ some .crash ∧ pollExecB.event k ≠ some .crashWarm := by
    intro k
    constructor <;> intro hk <;>
      (rcases pollExecB_event_cases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> cases h)
  have hopen : ∀ n, pollExecB.OpenAsk n 0 7 ↔
      ((List.range n).countP fun k => evAnswers 0 7 (pollExecB.event k)) <
        (List.range n).countP fun k => evAsks 0 7 (pollExecB.event k) := fun n => by
    rw [Execution.OpenAsk, askCount_eq, recvCount_eq, picked_plain hnocash, picked_plain hnocash]
  refine ⟨pollExecB, pollCodeB, plainHw, fun c => c == 0, 1, ?_⟩
  refine Execution.WaitingB.pollAsked (c := 1) (d := 0) (evs := []) (evs' := pollEvsB)
    (u := TCtl.init pollCodeB 1)
    (u' := ({ (((TCtl.init pollCodeB 0).put 0 7 (TCtl.init pollCodeB 0).ctlLab).next).next with
      msg := fun r => if r = 0 then some (8, ⟨7, 0, 0⟩) else (TCtl.init pollCodeB 0).msg r,
      msgLab := fun r => if r = 0 then
        joinLabel ((((TCtl.init pollCodeB 0).put 0 7 (TCtl.init pollCodeB 0).ctlLab).next).next.lab 0)
          ((((TCtl.init pollCodeB 0).put 0 7 (TCtl.init pollCodeB 0).ctlLab).next).next.ctlLab)
        else (TCtl.init pollCodeB 0).msgLab r,
      pc := 3 }).next)
    (r := 0) (k := 0) (off := 0) (order := .na) (ty := 0) (width := 1)
    (tm := 0) (tq := 0) (h := ⟨0, 0, true⟩) hnot1 hev1 (Or.inr rfl) (.here (.done _)) rfl rfl (by decide) rfl
    (by rw [hheld1]; exact List.mem_cons_self) (by rw [hheld0]; exact List.mem_cons_self)
    rfl rfl rfl ?_ hnot0 (Or.inl rfl) pollExecB_eventsOf (Or.inr rfl) ?_ rfl rfl
    ((hopen _).mpr (Nat.le_of_ble_eq_true rfl))
  · refine ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨2, 0, fun _ => none, _, rfl⟩, by decide, ?_, ?_⟩
    · intro f hf
      rcases hf with ⟨_, _, _, _, hf, -, -⟩ | ⟨_, _, _, hf, -, -⟩ | ⟨_, _, _, hf, -, -⟩ <;>
        (rcases pollExecB_event_cases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          cases h)
    · intro k hk
      rcases hk with hk | hk <;>
        (rcases pollExecB_event_cases hk with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
          cases h)
  · rw [pollEvsB_eq]
    refine Visits.silent 0 0 rfl rfl (Silent.const 0 7) (pollExecB_domainAt _) rfl ?_
    refine Visits.tick (p := ⟨.const 0 7, _, _, 0, 0, false⟩) rfl rfl ?_
    refine Visits.touch (p := ⟨_, _, _, 0, 0, true⟩) rfl rfl ?_
    refine Visits.emit 0 0 rfl rfl (Emits.ask 0) (pollExecB_domainAt _) rfl ?_
    refine Visits.tick (p := ⟨.ask 0, _, _, 0, 0, false⟩) rfl rfl ?_
    refine Visits.touch (p := ⟨_, _, _, 0, 0, true⟩) rfl rfl ?_
    refine Visits.answer ?_
    refine Visits.silent 0 0 rfl rfl
      (Silent.take 0 0 8 ⟨7, 0, 0⟩ rfl rfl ?_ ?_ ?_ (fun h => Nat.lt_irrefl 1 ((hopen 9).mp h)) nofun)
        (pollExecB_domainAt _) rfl ?_
    · exact Hb.po ⟨by decide, _, _, rfl, rfl, rfl, rfl, rfl⟩
    · rintro ⟨k, hk, -, -⟩
      rcases hk with hk | hk
      · exact (hnocash k).1 hk
      · exact (hnocash k).2 hk
    · intro j' msg' hj' _ _ _
      exact Or.inl (hrecv j' msg' hj')
    refine Visits.tick (p := ⟨.take 0 0, _, _, 0, 0, false⟩) rfl rfl ?_
    refine Visits.touch (p := ⟨_, _, _, 0, 0, true⟩) rfl rfl ?_
    refine Visits.emit 0 0 rfl rfl (Emits.ask 0) (pollExecB_domainAt _) rfl ?_
    refine Visits.tick (p := ⟨.ask 0, _, _, 0, 0, false⟩) rfl rfl ?_
    refine Visits.touch (p := ⟨_, _, _, 0, 0, true⟩) rfl rfl ?_
    exact Visits.here (.done _)

end Gabbro.Core.Axiomatic
