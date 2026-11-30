module

public import Core.Ast.LowLevel.Exec.FirstEntry.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

theorem firstEntry_print : FirstEntryPrintAussage := by
  intro form tree
  exact firstEntry_production_print tree

theorem firstEntry_elaborate : FirstEntryElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | firstEntry entry target elseHandler =>
      cases he : scope.entry entry with
      | none =>
          simp only [elaborateFirstEntry, he] at helab
          cases helab
      | some e =>
          cases ht : scope.target target with
          | none =>
              simp only [elaborateFirstEntry, he, ht] at helab
              cases helab
          | some t =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateFirstEntry, he, ht, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateFirstEntry, he, ht, hh] at helab
                  cases helab
                  exact ⟨e, t, h, he, ht, hh, rfl⟩

theorem firstEntry_admissible : FirstEntryAdmissibleAussage := by
  constructor
  · intro s entry target h
    exact (firstEntryAdmissible_iff s entry target).1 h
  · intro s entry target h
    exact (firstEntryAdmissible_iff s entry target).2 h

theorem firstEntry_else : FirstEntryElseAussage := by
  intro s entry target handler h
  unfold evaluateFirstEntry
  simp only [h, if_true]

theorem firstEntry_installed : FirstEntryInstalledAussage := by
  intro s entry target handler h
  unfold evaluateFirstEntry
  simp only [h, Bool.true_eq_false, if_false]
  rfl

theorem firstEntry_frame : FirstEntryFrameAussage := by
  intro s entry target handler outcome heval
  unfold evaluateFirstEntry at heval
  by_cases h : firstEntryAdmissible s entry target = false
  · simp only [h, if_true] at heval
    cases heval
    exact ⟨rfl, rfl⟩
  · simp only [h, if_false] at heval
    cases heval
    exact ⟨rfl, rfl⟩

theorem firstEntry_test_admissible :
    firstEntryAdmissible ({ entries := [0], targets := [0] } : FirstEntryState) 0 0 = true := by
  unfold firstEntryAdmissible
  simp only [decide_eq_true_eq]
  constructor
  · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
  constructor
  · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
  · simp only [List.contains_nil]

theorem firstEntry_satisfiable : FirstEntrySatisfiableAussage := by
  let s : FirstEntryState := { entries := [0], targets := [0] }
  let op : FirstEntryInstruction := .install 0 0 0
  let outcome : FirstEntryState × FirstEntryResult :=
    ({ s with pc := s.pc + 1, installed := 0 :: s.installed }, .frameInstalled)
  refine ⟨op, s, outcome, rfl, ?_, rfl⟩
  have hadm : firstEntryAdmissible s 0 0 = true := by
    simpa only [s] using firstEntry_test_admissible
  have hinstalled := firstEntry_installed s 0 0 0 hadm
  simpa only [FirstEntryInstruction.evaluate, op, outcome] using hinstalled

end Gabbro.Core.Ast.LowLevel.FirstEntry
