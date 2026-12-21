module

public import Core.Trusted.Goal.Legs2
public import Core.Trusted.Axiomatic.Thread.Exec
public import Core.Trusted.Axiomatic.Timing
public import Core.Trusted.Proofs.Code.IsolatedHw

/- The clock prefix leg over machine B: a clock reading of a context whose deterministic domain
   (`domainAtDet`) the text declares isolated equals the sum of the durations of that domain's events
   strictly before the read. The pinned `Emits.clock` gives exactly this reading over tick and
   transient indices, and every clock read of an execution of B comes from an `Emits.clock` of its
   context's thread (an outside party emits none), so the leg needs no premise beyond the catalogue
   rows (`isolated_hw_of_rowsHold`): in particular no `noRestore` and no fault gate. -/

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- An event's duration is its tick's duration, and zero when it has no tick. -/
theorem Ev.duration_eq_tickOf_snd (e : Ev) : Ev.duration e = e.tickOf.elim 0 Prod.snd := by
  cases e <;> rfl

/-- The sum `filterMap` charges over a list is the sum of the charged values, zero where none. -/
theorem filterMap_sum_eq_map_sum (l : List Nat) (f : Nat → Option Nat) :
    (l.filterMap f).sum = (l.map fun k => (f k).elim 0 id).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, ih]
    cases f a with
    | none => simp only [Option.elim, Nat.zero_add]
    | some b => simp only [Option.elim, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- One index's charge agrees on both readings of the pinned clock: the tick reading of
    `elapsedWith` (ticks and transient runs, by the deterministic domain) and the duration reading
    of the clock prefix leg (`Ev.duration`). -/
theorem elapsedWith_term_eq (x : Execution) (dm i : Nat) :
    ((x.event i).bind Ev.tickOf).elim 0
        (fun p => if (match x.event i with | some e => x.domainAtDet e.ctx i | none => 0) = dm
          then p.2 else 0) =
      (((x.event i).bind fun e => if x.domainAtDet e.ctx i = dm then some (Ev.duration e) else none).elim
        0 id) := by
  cases hev : x.event i with
  | none => simp only [Option.bind_none, Option.elim]
  | some e =>
    cases htk : e.tickOf with
    | none =>
      have hdur : Ev.duration e = 0 := by
        have h := Ev.duration_eq_tickOf_snd e
        rw [htk] at h
        exact h
      show e.tickOf.elim 0 (fun p => if x.domainAtDet e.ctx i = dm then p.2 else 0) =
        (if x.domainAtDet e.ctx i = dm then some (Ev.duration e) else none).elim 0 id
      rw [htk, hdur]
      by_cases hd : x.domainAtDet e.ctx i = dm
      · simp only [if_pos hd, Option.elim]
      · simp only [if_neg hd, Option.elim]
    | some p =>
      have hdur : Ev.duration e = p.2 := by
        have h := Ev.duration_eq_tickOf_snd e
        rw [htk] at h
        exact h
      show e.tickOf.elim 0 (fun p => if x.domainAtDet e.ctx i = dm then p.2 else 0) =
        (if x.domainAtDet e.ctx i = dm then some (Ev.duration e) else none).elim 0 id
      rw [htk, hdur]
      by_cases hd : x.domainAtDet e.ctx i = dm
      · simp only [if_pos hd, Option.elim]
      · simp only [if_neg hd, Option.elim]

/-- The pinned clock's elapsed time is the clock prefix leg's duration sum. -/
theorem elapsedWith_domainAtDet (x : Execution) (dm : Nat) :
    ∀ i, x.elapsedWith (fun k => match x.event k with | some e => x.domainAtDet e.ctx k | none => 0) dm i =
      (((List.range i).filterMap fun j => (x.event j).bind fun e =>
        if x.domainAtDet e.ctx j = dm then some (Ev.duration e) else none)).sum := by
  intro i
  rw [filterMap_sum_eq_map_sum]
  induction i with
  | zero => rfl
  | succ i ih =>
    have hsucc : ∀ f' : Nat → Nat, x.elapsedWith f' dm (i + 1) =
        x.elapsedWith f' dm i + ((x.event i).bind Ev.tickOf).elim 0
          (fun p => if f' i = dm then p.2 else 0) := by
      intro f'
      unfold Execution.elapsedWith
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [hsucc, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [elapsedWith_term_eq]

/-- A clock read in a context's thread is an `Emits.clock` of that thread: the pinned premise is
    the thread's own. Every other thread step emits a different event, and what follows the end of
    a context (`StopTail`) is a tick, a touch or an answer. -/
theorem thread_clockRead {x : Execution} {code : Code} {hw : Hw} {c : Ctx} {t : TCtl}
    {evs : List (Nat × Ev)} {i : Nat} {v : Nat} (h : Thread x code hw c t evs)
    (hm : (i, .clockRead c v) ∈ evs) :
    (hw.isolated (x.domainAtDet c i) = false → v = hw.wall (x.timelineBefore i)) ∧
      (hw.isolated (x.domainAtDet c i) = true →
        v = x.elapsedWith (fun k => match x.event k with | some e => x.domainAtDet e.ctx k | none => 0)
          (x.domainAtDet c i) i) := by
  induction h with
  | done t => cases hm
  | silent t t' ins evs dm w _ _ _ _ _ ih => exact ih hm
  | emit t t' ins i₀ e evs dm w _ _ hem _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases hhead
      cases hem with
      | clock r v0 hprem => exact hprem
    · exact ih hm
  | tick t p i₀ evs _ _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | touch t p i₀ evs _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | spec t i₀ pc n w ds sc evs dm _ _ _ _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | stop t i₀ evs dm _ _ _ hend =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · obtain ⟨hend1, -, -⟩ := hend
      rcases hend1 (i, .clockRead c v) hm with h1 | h1 | h1 <;> cases h1
  | stopCrash t t' i₀ k evs rest dm _ _ _ hend _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hend1, -, -⟩ := hend
        rcases hend1 (i, .clockRead c v) hm with h1 | h1 | h1 <;> cases h1
      · rw [List.mem_cons] at hm
        rcases hm with hhead | hm
        · cases congrArg Prod.snd hhead
        · exact ih hm
  | answer t i₀ m evs _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | crash t t' i₀ evs _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | glitch t i₀ r v0 h0 evs _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | undSet t i₀ r v0 h0 npc evs _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | stopResetDev t i₀ k evs rest dm _ _ _ hend _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hend1, -, -⟩ := hend
        rcases hend1 (i, .clockRead c v) hm with h1 | h1 | h1 <;> cases h1
      · rw [List.mem_cons] at hm
        rcases hm with hhead | hm
        · cases congrArg Prod.snd hhead
        · exact ih hm
  | resetDev t i₀ evs _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | crashWarm t t' i₀ evs _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm
  | stopCrashWarm t t' i₀ k evs rest dm _ _ _ hend _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · rw [List.mem_append] at hm
      rcases hm with hm | hm
      · obtain ⟨hend1, -, -⟩ := hend
        rcases hend1 (i, .clockRead c v) hm with h1 | h1 | h1 <;> cases h1
      · rw [List.mem_cons] at hm
        rcases hm with hhead | hm
        · cases congrArg Prod.snd hhead
        · exact ih hm
  | glitchPc t i₀ r v0 h0 npc evs _ _ _ _ ih =>
    rw [List.mem_cons] at hm
    rcases hm with hhead | hm
    · cases congrArg Prod.snd hhead
    · exact ih hm

/-- The B clock prefix leg: every clock reading of a context whose deterministic domain the text
    declares isolated equals the sum of that domain's event durations strictly before the read.
    Under the same fault gates as the A leg (`clockPrefixA`); no `noRestore` premise is needed,
    because the pinned `Emits.clock` charges ticks and transient runs by `domainAtDet` and nothing
    else enters the reading. -/
theorem clockPrefixB {M : Gabbro.Core.Goal.CodeModel} {p : String} {h : Hw} (hp : M.accepts p)
    (hrows : Gabbro.Core.Goal.CodeModel.rowsHold M p h) (hfaults : h.faults = false)
    (hcpu : h.cpuFaults = false) :
    Gabbro.Core.Axiomatic.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) (M.execsB p h) := by
  intro x hx i c v hev hiso
  have hisoTrue : h.isolated (x.domainAtDet c i) = true := isolated_hw_of_rowsHold hrows _ hiso
  obtain ⟨hxE, _⟩ := hx
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hper, _⟩ := hxE
  obtain ⟨evs, ⟨hevOf, -, -⟩, hnonout, hout⟩ := hper c
  have hm : (i, .clockRead c v) ∈ evs := hevOf i (.clockRead c v) hev (Or.inl ⟨rfl, rfl⟩)
  by_cases houtc : (M.decl p).outside c = false
  · have hthread := (hnonout houtc).1
    exact ((thread_clockRead hthread hm).2 hisoTrue).trans
      (elapsedWith_domainAtDet x (x.domainAtDet c i) i)
  · have houtc' : (M.decl p).outside c = true := by
      cases hc' : (M.decl p).outside c with
      | false => exact absurd hc' houtc
      | true => rfl
    rcases hout houtc' (i, .clockRead c v) hm with
      (⟨_, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | h | h |
       ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ |
       ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩) <;> cases h

end Gabbro.Core.Ref
