module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.NV
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Counter
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.Bridge
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.Bridge
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn5.ReadRunIdx

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Occurrence facts over machine B at NV:488 for the spawn, the join and the forced
  exit: the A occurrences of NV:485 reach a state whose next step is the spawn, the
  join or the preempt; the run to there and that step, read by `AB.readRun`, is an
  execution of B by the bridge (`k3m1_spawnjoin_execsAB`, `k3m1_preempt_execsAB`), and
  the step is read at the index right after the steps before it
  (`readRun_get_spawn`, `readRun_get_join`, `readRun_get_preempt`).
-/

/-- An A run read to B at an index where the reading shows `e` is a B execution
    showing `e` there. -/
theorem nv488_execution {M : CodeModel} {p : String} {h : Hw}
    (hexecB : ∀ x, M.execsA p h x → M.execsB p h x)
    {es : List (Option CEv)} {u : CSys} (hr : ReachesBy (M.step p h) (M.init p) es u)
    {k : Nat} {e : Ev}
    (hk : (AB.readRun (M.start p) [] (emitted CEv.emit es))[k]? = some e) :
    ∃ x, M.execsB p h x ∧ x.event k = some e :=
  ⟨Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p),
    hexecB _ ⟨es, u, hr, rfl⟩, hk⟩

/-- The spawn of context `1` occurs in a B execution of `p_spawnjoin`. -/
theorem k3m1_nv488_spawnjoin_spawn {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_spawnjoin h ∧ ∃ x i, M.execsB p_spawnjoin h x ∧
      x.event i = some (.spawn 0 1 0) := by
  obtain ⟨h, hrows, s, t, d, cell, w, hreach, hstep⟩ := k3m1_nv485_spawnjoin_spawn hE
  obtain ⟨es1, hr1⟩ := reachesBy_of_reaches hreach
  have hr2 : ReachesBy (M.step p_spawnjoin h) (M.init p_spawnjoin)
      (es1 ++ [some (.act 0 (some (.spawn 0 1 0)) true d cell w false)]) t :=
    reachesBy_append hr1 (ReachesBy.cons _ hstep (ReachesBy.refl t))
  have hemit : CEv.emit (some (.act 0 (some (.spawn 0 1 0)) true d cell w false)) =
      [Step.spawn 0 1 0, Step.tick 0 d false, Step.touch 0 cell w] := by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append]
  have hkstep : (emitted CEv.emit
      (es1 ++ [some (.act 0 (some (.spawn 0 1 0)) true d cell w false)]))[(emitted
        CEv.emit es1).length]? = some (Step.spawn 0 1 0) := by
    simp only [emitted, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append, hemit]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.append_nil, List.getElem?_cons_zero]
  have hk := readRun_get_spawn (s := M.start p_spawnjoin) (evs := ([] : List Ev))
    (rs := emitted CEv.emit (es1 ++ [some (.act 0 (some (.spawn 0 1 0)) true d cell w false)]))
    (k := (emitted CEv.emit es1).length) hkstep
  simp only [List.length_nil, Nat.zero_add] at hk
  obtain ⟨x, hxB, hxev⟩ := nv488_execution (k3m1_spawnjoin_execsAB hE hrows) hr2 hk
  exact ⟨h, hrows, x, _, hxB, hxev⟩

/-- The join of context `1` occurs in a B execution of `p_spawnjoin`. -/
theorem k3m1_nv488_spawnjoin_join {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_spawnjoin h ∧ ∃ x i, M.execsB p_spawnjoin h x ∧
      x.event i = some (.join 0 1) := by
  obtain ⟨h, hrows, s, t, d, cell, w, hreach, hstep⟩ := k3m1_nv485_spawnjoin_join hE
  obtain ⟨es1, hr1⟩ := reachesBy_of_reaches hreach
  have hr2 : ReachesBy (M.step p_spawnjoin h) (M.init p_spawnjoin)
      (es1 ++ [some (.act 0 (some (.join 0 1)) true d cell w false)]) t :=
    reachesBy_append hr1 (ReachesBy.cons _ hstep (ReachesBy.refl t))
  have hemit : CEv.emit (some (.act 0 (some (.join 0 1)) true d cell w false)) =
      [Step.join 0 1, Step.tick 0 d false, Step.touch 0 cell w] := by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append]
  have hkstep : (emitted CEv.emit
      (es1 ++ [some (.act 0 (some (.join 0 1)) true d cell w false)]))[(emitted
        CEv.emit es1).length]? = some (Step.join 0 1) := by
    simp only [emitted, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append, hemit]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.append_nil, List.getElem?_cons_zero]
  have hk := readRun_get_join (s := M.start p_spawnjoin) (evs := ([] : List Ev))
    (rs := emitted CEv.emit (es1 ++ [some (.act 0 (some (.join 0 1)) true d cell w false)]))
    (k := (emitted CEv.emit es1).length) hkstep
  simp only [List.length_nil, Nat.zero_add] at hk
  obtain ⟨x, hxB, hxev⟩ := nv488_execution (k3m1_spawnjoin_execsAB hE hrows) hr2 hk
  exact ⟨h, hrows, x, _, hxB, hxev⟩

/-- The forced exit of context `2` occurs in a B execution of `p_preempt`. -/
theorem k3m1_nv488_preempt_preempt {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_preempt h ∧ ∃ x i hs shp, M.execsB p_preempt h x ∧
      x.event i = some (.preempt 0 2 hs shp) := by
  obtain ⟨h, hrows, s, t, d, cell, w, shp, hreach, hstep⟩ := k3m1_nv485_preempt_preempt hE
  obtain ⟨es1, hr1⟩ := reachesBy_of_reaches hreach
  have hr2 : ReachesBy (M.step p_preempt h) (M.init p_preempt)
      (es1 ++ [some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)]) t :=
    reachesBy_append hr1 (ReachesBy.cons _ hstep (ReachesBy.refl t))
  have hemit : CEv.emit (some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)) =
      [Step.preempt 0 2 shp, Step.tick 0 d false, Step.touch 0 cell w] := by
    simp only [CEv.emit, Option.toList_some, List.cons_append, List.nil_append]
  have hkstep : (emitted CEv.emit
      (es1 ++ [some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)]))[(emitted
        CEv.emit es1).length]? = some (Step.preempt 0 2 shp) := by
    simp only [emitted, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append, hemit]
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.append_nil, List.getElem?_cons_zero]
  obtain ⟨hs, hk⟩ := readRun_get_preempt (s := M.start p_preempt) (evs := ([] : List Ev))
    (rs := emitted CEv.emit (es1 ++ [some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)]))
    (k := (emitted CEv.emit es1).length) hkstep
  simp only [List.length_nil, Nat.zero_add] at hk
  obtain ⟨shp1, hk⟩ := hk
  obtain ⟨x, hxB, hxev⟩ := nv488_execution (k3m1_preempt_execsAB hE hrows) hr2 hk
  exact ⟨h, hrows, x, _, hs, shp1, hxB, hxev⟩

end Gabbro.Core.Goal.M1
