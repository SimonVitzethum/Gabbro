module

public import Core.Lang.M0a.Proofs.Refuted.Solo

/-
  What the refuting runs share: the hardware they run on, and the form of a refutation of a leg of machine A by a text
  of one context.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- The hardware of the refuting runs of the text `p`: the one of the witnesses, which may crash (`x`) and confines the
    outside to what it was given or not (`y`). -/
def refHw (p : String) (x y : Bool) : Hw :=
  { goodHw hwZero (((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false) (stage.decl p).level
      (stage.decl p).reveal with
    crashes := x, confined := fun _ => y }

theorem refHw_steady (p : String) (x y : Bool) : PlainHw (refHw p x y) := ⟨rfl, rfl, rfl⟩

/-- No declaration of the header selects a row. -/
def rowsNone (ds : List DeclLine) : Bool := ds.all fun d => match d with
  | .row _ | .constTime _ | .isolated _ => false
  | _ => true

/-- The rows every text selects hold on that hardware. -/
theorem refHw_rows (hr : refOk ds ss = true) (hn : rowsNone ds = true) (x y : Bool) :
    stage.rowsHold (refText ds ss) (refHw (refText ds ss) x y) := by
  refine ⟨fun i hi => ?_, ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl⟩
  have h1 : rowsOfText (refText ds ss) = [29, 30] := by
    unfold rowsOfText
    rw [(readable_of hr).declLines]
    refine congrArg (· ++ [29, 30]) (List.flatMap_eq_nil_iff.mpr fun d hd => ?_)
    have := List.all_eq_true.mp hn d hd
    cases d <;> first | rfl | cases this
  have hi : i ∈ rowsOfText (refText ds ss) := hi
  rw [h1] at hi
  rcases List.mem_cons.mp hi with rfl | hi
  · exact rfl
  · rcases List.mem_singleton.mp hi with rfl
    exact rfl

/-- Leg `j` of machine A is broken by a run of a text the checker refuses, on hardware without a fault. -/
def BrokenA (j : Nat) : Prop := ∃ p h, ¬ stage.accepts p ∧ WellFormedText p ∧ stage.rowsHold p h ∧ h.faults = false ∧
  h.cpuFaults = false ∧ h.noUndeclaredAccess = true ∧ h.noRestore = true ∧ h.imageIntact = true ∧
    ∃ es u, ReachesBy (stage.step p h) (stage.init p) es u ∧ ¬ (stage.AList p h es).getD j True

/-- What makes a text of one context a refused one the runs below take. -/
def testText (ds : List DeclLine) (ss : List Stmt) : Bool :=
  refOk ds ss && soloOk ds && rowsNone ds && ss.any fun s => !(stmtOperands s).isEmpty

theorem testText_iff (h : testText ds ss = true) :
    refOk ds ss = true ∧ soloOk ds = true ∧ rowsNone ds = true ∧ accepts (refText ds ss) = false := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  obtain ⟨s, hs, h4⟩ := List.any_eq_true.mp h1.2
  refine ⟨h3.1, h3.2, h2.2, refText_refused h3.1 hs fun h5 => ?_⟩
  rw [h5] at h4
  cases h4

theorem brokenA {j : Nat} (ds : List DeclLine) (ss : List Stmt) (x y : Bool) (ht : testText ds ss = true)
    (h : Solo ds ss → ∃ es u, ReachesBy (stage.step (refText ds ss) (refHw (refText ds ss) x y)) (beginAt ds) es u ∧
      ¬ (stage.AList (refText ds ss) (refHw (refText ds ss) x y) es).getD j True) : BrokenA j := by
  obtain ⟨h1, h2, h3, h4⟩ := testText_iff ht
  have S := solo_of h1 h2
  obtain ⟨es, u, h5, h6⟩ := h S
  refine ⟨_, _, fun h => ?_, refText_well h1, refHw_rows h1 h3 x y, rfl, rfl, rfl, rfl, rfl, es, u, ?_, h6⟩
  · have h : accepts (refText ds ss) = true := h
    rw [h4] at h
    cases h
  · rw [S.init]
    exact h5

end Gabbro.Core.Lang.M0a
