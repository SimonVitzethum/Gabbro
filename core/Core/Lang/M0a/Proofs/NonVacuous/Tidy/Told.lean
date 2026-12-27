module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Base

/-
  What the marks of a computed run say about its threads, and how a run that breaks a guarantee refutes it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

section told

variable {img : S.SImage} {tr : S.STrace} {ms : List Foot}

theorem op_local (tr : S.STrace) (img : S.SImage) (i : Nat) :
    tr.op img i = (tr[i]?).bind fun q => S.STrace.op [q] img 0 := by
  unfold S.STrace.op
  cases tr[i]? <;> rfl

theorem Trodden.op (h : Trodden img tr ms) (i : Nat) : tr.op img i = (ms[i]?).bind Prod.snd := by
  rw [op_local, ← h.marks, List.getElem?_map]
  cases tr[i]? <;> rfl

theorem Trodden.length (h : Trodden img tr ms) : tr.length = ms.length := by
  rw [← h.marks, List.length_map]

/-- What the run shows at a step, and that the first thread runs before it. -/
theorem Trodden.at (h : Trodden img tr ms) {i : Nat} {e : S.SEv} {o : Option S.SOpV} (hi : ms[i]? = some (e, o)) :
    ∃ s t, tr[i]? = some (s, e) ∧ s.threads 0 = some t := by
  rw [← h.marks, List.getElem?_map] at hi
  obtain ⟨⟨s, e'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hi
  cases h2
  obtain ⟨t, h3, -⟩ := h.told _ (List.mem_of_getElem? h1)
  exact ⟨s, t, h1, h3⟩

/-- The marks with their steps. -/
def marksAt : Nat → List Foot → List (Nat × S.SOpV)
  | _, [] => []
  | n, (_, none) :: ms => marksAt (n + 1) ms
  | n, (_, some x) :: ms => (n, x) :: marksAt (n + 1) ms

theorem marks_mem {x : S.SOpV} : ∀ {n i : Nat} {ms : List Foot}, (ms[i]?).bind Prod.snd = some x →
    (n + i, x) ∈ marksAt n ms
  | _, _, [], h => by cases h
  | n, 0, (_, none) :: _, h => by cases h
  | n, 0, (_, some y) :: ms, h => by
    cases h
    exact .head _
  | n, i + 1, (_, none) :: ms, h => by
    have := marks_mem (n := n + 1) (i := i) (ms := ms) h
    rwa [Nat.add_right_comm] at this
  | n, i + 1, (_, some y) :: ms, h => by
    have := marks_mem (n := n + 1) (i := i) (ms := ms) h
    rw [Nat.add_right_comm] at this
    exact .tail _ this

/-- Every mark of the run is one of the list. -/
theorem Trodden.only (h : Trodden img tr ms) {i : Nat} {x : S.SOpV} (hi : tr.op img i = some x) :
    (i, x) ∈ marksAt 0 ms := by
  rw [h.op] at hi
  have := marks_mem (n := 0) hi
  rwa [Nat.zero_add] at this

theorem Trodden.inner (h : Trodden img tr ms) : (tr.all fun q => innerEv q.2) = true :=
  List.all_eq_true.mpr fun q hq => by
    have := h.plain q hq
    generalize q.2 = e at this
    cases e <;> first
      | rfl
      | cases this

theorem Trodden.within (h : Trodden img tr ms) {i : Nat} {x : S.SOpV} (hi : tr.op img i = some x) : i < tr.length := by
  rw [op_local] at hi
  obtain ⟨q, h1, -⟩ := Option.bind_eq_some_iff.mp hi
  exact (List.getElem?_eq_some_iff.mp h1).1

/-- A step with a mark is one of the first thread. -/
theorem Trodden.thread (h : Trodden img tr ms) {i : Nat} {x : S.SOpV} (hi : tr.op img i = some x) :
    tr.thread i = some 0 := by
  rw [op_local] at hi
  obtain ⟨⟨s, e⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp hi
  have h3 := h.plain _ (List.mem_of_getElem? h1)
  unfold S.STrace.thread
  rw [h1]
  show (match e with | _ => _) = _
  cases e with
  | exec k a => cases k with
    | zero => rfl
    | succ k => cases h3
  | call k n as r ps => cases k with
    | zero => rfl
    | succ k => cases h3
  | drain k q => cases h2
  | _ => cases h3

/-- What the list of marks says holds of the run. -/
theorem marks_at {i : Nat} {x : S.SOpV} : ∀ {n : Nat} {ms : List Foot}, (i, x) ∈ marksAt n ms →
    ∃ j, i = n + j ∧ (ms[j]?).bind Prod.snd = some x
  | n, (_, none) :: ms, h => by
    obtain ⟨j, h1, h2⟩ := marks_at (n := n + 1) (ms := ms) h
    exact ⟨j + 1, by omega, h2⟩
  | n, (_, some y) :: ms, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h
      exact ⟨0, rfl, rfl⟩
    · obtain ⟨j, h1, h2⟩ := marks_at (n := n + 1) (ms := ms) h
      exact ⟨j + 1, by omega, h2⟩

theorem Trodden.has (h : Trodden img tr ms) {i : Nat} {x : S.SOpV} (hi : (i, x) ∈ marksAt 0 ms) :
    tr.op img i = some x := by
  obtain ⟨j, rfl, h2⟩ := marks_at hi
  rw [h.op, Nat.zero_add]
  exact h2

/-- The first thread runs in the first context all the time. -/
theorem Trodden.ctx (h : Trodden img tr ms) (hc : img.decl.ctxOf (0, 0) = some 0) {i : Nat} (hi : i < tr.length) :
    tr.ctx img i 0 = some 0 := by
  have h1 := List.getElem?_eq_getElem hi
  obtain ⟨t, h2, h3⟩ := h.told _ (List.getElem_mem hi)
  have h4 : tr.threadAt i 0 = some t := by
    unfold S.STrace.threadAt
    rw [h1]
    exact h2
  unfold S.STrace.ctx
  rw [h4]
  exact (congrArg _ h3).trans hc

theorem Trodden.domain (h : Trodden img tr ms) (hc : img.decl.ctxOf (0, 0) = some 0) (hd : img.decl.domain0 0 = 0)
    (hs : ∀ i d, (i, S.SOpV.switchDomain d) ∉ marksAt 0 ms) {i : Nat} (hi : i < tr.length) : S.DomainAt tr img 0 i 0 :=
  .inr ⟨fun s d _ _ h1 => absurd (h.only h1) (hs s d), 0, h.ctx hc hi, hd⟩

/-- No crash. -/
theorem Trodden.calm (h : Trodden img tr ms) (i j : Nat) : ¬ S.CrashBetween tr i j := by
  rintro ⟨c, s, h1, h2, h3⟩
  cases h.plain _ (List.mem_of_getElem? h3)

end told

section refuted

/-- Leg `j` of the list of a run on S fails in a run of a text the checker refuses, on hardware that does nothing of its
    own. -/
def TidyRefuted (j : Nat) : Prop := ∃ p os hw tr s, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.hwOkS p hw ∧
  hw.faults = false ∧ hw.cpuFaults = false ∧ hw.noUndeclaredAccess = true ∧ hw.noRestore = true ∧
  hw.imageIntact = true ∧ S.OsOk (stage.scontract p) os ∧ S.Runs (stage.simage p) os hw tr ∧
  S.SRun (stage.simage p) os hw (S.SState.start os) tr s ∧ S.OutsideKeeps tr (stage.simage p) hw hw.confined ∧
  ¬ (sRunList tr (stage.simage p) hw s).getD j True

/-- What a text needs for its runs on this hardware. -/
structure Tidied (p : String) : Prop where
  well : WellFormedText p
  hw : stage.hwOkS p tidyHw
  faults : (stage.simage p).decl.faults = none

/-- A run that breaks a leg shows that its text is refused. -/
theorem TidyRefuted.of_run {p : String} (L : Tidied p) {tr : S.STrace} {s : S.SState} {j : Nat}
    (hs : S.SRun (stage.simage p) (textHost p) tidyHw (S.SState.start (textHost p)) tr s)
    (ho : S.OutsideKeeps tr (stage.simage p) tidyHw tidyHw.confined)
    (hn : ¬ (sRunList tr (stage.simage p) tidyHw s).getD j True) : TidyRefuted j := by
  refine ⟨p, textHost p, tidyHw, tr, s, fun ha => hn ?_, L.well, L.hw, rfl, rfl, rfl, rfl, rfl, host_ok stage p,
    ⟨⟨_, hs⟩, ho⟩, hs, ho, hn⟩
  have M := goal_machineS stage (fun _ => rfl) stage_srules stage_ownMemory stage_lockMemory
    (goal_system stage (fun _ => rfl) stage_srules stage_ownMemory)
  obtain ⟨G, H⟩ := (((M.1 p ha).2 tidyHw L.hw).2 _ (host_ok stage p)).1 tr s hs ho fun k pt h => by
    have h1 := L.faults
    rw [show (stage.simage p).decl.faults = some (k, pt) from h] at h1
    cases h1
  exact runs_list G H j

theorem TidyRefuted.of_inner {p : String} (L : Tidied p) {tr : S.STrace} {s : S.SState} {j : Nat} {m : Cells}
    {t : S.Thread} {ms : List Foot} (H : Stance p tr s m t) (T : Trodden (stage.simage p) tr ms)
    (hn : ¬ (sRunList tr (stage.simage p) tidyHw s).getD j True) : TidyRefuted j :=
  .of_run L H.run (inner_keeps T.inner) hn

end refuted

end Gabbro.Core.Lang.M0a
