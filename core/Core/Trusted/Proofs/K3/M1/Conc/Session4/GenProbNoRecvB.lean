module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenProbStepB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.Goal.M1.FamB3

/-!
  Reached chains of valid adversaries over B for the generalised session body
  are answer-free (assignment K3-W5 r6): the body declares no random question,
  so every draw is drawable, and a pick whose new event is an answer would,
  filled with the draw `2 ^ 64`, cease to be an execution (its answer payload
  would not be a word). Hence no reached execution and no valid pick of the
  session body contains an answer at any index. This is what makes the
  coupling of `GenCoupleB` deterministic: every take is take-none.
-/

/-- A valid pick of a session adversary never adds an answer. -/
theorem valid_newEvent_no_recv_sessGen {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw}
    (hc : h.cpuFaults = false)
    (hrandom : ∀ q, (M.decl txt).random q = []) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB txt h) (M.decl txt) (M.initDom txt))
    {hs : List Execution} (hr : ReachedBF true (M.decl txt) (M.initDom txt) A hs) :
    ∀ c m, newEvent (M.initDom txt) hs (A hs) ≠ some (.recv c m) := by
  intro c m hne
  obtain ⟨hExt, hsize, -⟩ := valid_pick_execsB_f1 hrandom hvalid hr
  have hle : (lastExec (M.initDom txt) hs).size ≤ (A hs).size := hExt.1
  have hlt : (lastExec (M.initDom txt) hs).size < (A hs).size := by
    by_cases hlt : (lastExec (M.initDom txt) hs).size < (A hs).size
    · exact hlt
    · have heq : (lastExec (M.initDom txt) hs).size = (A hs).size := by omega
      simp only [newEvent, heq, Nat.lt_irrefl, ↓reduceIte, ↓reduceCtorEq] at hne
  have hevsize : (A hs).event ((A hs).size - 1) = some (.recv c m) := by
    have hne2 := hne
    simp only [newEvent, hlt, ↓reduceIte] at hne2
    exact hne2
  have hdraw : Drawable (rndB (M.decl txt) (M.initDom txt) hs (A hs)) (2 ^ 64) := by
    intro ws hw2
    rw [rndB_none_f1 hrandom] at hw2
    simp only [↓reduceCtorEq] at hw2
  obtain ⟨-, -, hxfill⟩ := hvalid hs (2 ^ 64) hr hdraw
  have hevfill : (fillB (M.initDom txt) hs (A hs) (2 ^ 64)).event ((A hs).size - 1) =
      some (.recv c { m with payload := 2 ^ 64 }) := by
    rw [fillB_event_last hlt, hevsize]
  obtain ⟨-, -, hrecvB, -, -, -⟩ := hxfill
  have hlt2 := (hrecvB ((A hs).size - 1) c { m with payload := 2 ^ 64 } hevfill).2
  have hp : ({ m with payload := 2 ^ 64 } : Message).payload = 2 ^ 64 := rfl
  rw [hp] at hlt2
  exact absurd hlt2 (by omega)

/-- No reached execution of a session adversary contains an answer. -/
theorem no_recv_lastExec_sessGen {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw}
    (hc : h.cpuFaults = false)
    (hrandom : ∀ q, (M.decl txt).random q = []) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB txt h) (M.decl txt) (M.initDom txt))
    {hs : List Execution} (hr : ReachedBF true (M.decl txt) (M.initDom txt) A hs) :
    ∀ i c m, (lastExec (M.initDom txt) hs).event i ≠ some (.recv c m) := by
  have hrG : ReachedG (rndB (M.decl txt) (M.initDom txt)) (fillB (M.initDom txt)) A hs :=
    hr
  clear hr
  induction hrG with
  | nil =>
      intro i c m hi
      simp only [lastExec, Execution.ofList, List.getLast?_nil, Option.getD_none,
        List.getElem?_nil, ↓reduceCtorEq] at hi
  | @step hs d hd hpre ih =>
      intro i c m hi
      have hlast : lastExec (M.initDom txt)
          (hs ++ [match rndB (M.decl txt) (M.initDom txt) hs (A hs) with
            | some _ => fillB (M.initDom txt) hs (A hs) d | none => A hs]) = A hs := by
        simp only [rndB_none_f1 hrandom, lastExec, List.getLast?_append,
          List.getLast?_singleton, Option.some_or, Option.getD_some]
      have hi2 : (A hs).event i = some (.recv c m) := by
        rw [← hlast]
        exact hi
      obtain ⟨hExt, hsize, hxE⟩ := valid_pick_execsB_f1 hrandom hvalid hpre
      by_cases hlt : i < (lastExec (M.initDom txt) hs).size
      · rw [hExt.2.2.1 i hlt] at hi2
        exact ih i c m hi2
      · by_cases heq : i = (lastExec (M.initDom txt) hs).size
        · subst heq
          have hlt' : (lastExec (M.initDom txt) hs).size < (A hs).size := by omega
          have hne : newEvent (M.initDom txt) hs (A hs) = some (.recv c m) := by
            simp only [newEvent, hlt', ↓reduceIte, show (A hs).size - 1 =
              (lastExec (M.initDom txt) hs).size by omega]
            exact hi2
          exact valid_newEvent_no_recv_sessGen F hc hrandom hvalid hpre c m hne
        · have hbig : (A hs).size ≤ i := by omega
          rw [event_none_of_le_size hxE.1.1 hbig] at hi2
          cases hi2

/-- A valid pick of a session adversary contains no answer at any index. -/
theorem valid_pick_no_recv_sessGen {M : CodeModel} {txt : String}
    {outFirst : Bool} (F : SessGenFacts outFirst M txt) {h : Hw}
    (hc : h.cpuFaults = false)
    (hrandom : ∀ q, (M.decl txt).random q = []) {A : AdversaryB}
    (hvalid : A.ValidF true (M.execsB txt h) (M.decl txt) (M.initDom txt))
    {hs : List Execution} (hr : ReachedBF true (M.decl txt) (M.initDom txt) A hs) :
    ∀ i c m, (A hs).event i ≠ some (.recv c m) := by
  obtain ⟨hExt, hsize, hxE⟩ := valid_pick_execsB_f1 hrandom hvalid hr
  intro i c m hi
  by_cases hlt : i < (lastExec (M.initDom txt) hs).size
  · rw [hExt.2.2.1 i hlt] at hi
    exact no_recv_lastExec_sessGen F hc hrandom hvalid hr i c m hi
  · by_cases heq : i = (lastExec (M.initDom txt) hs).size
    · subst heq
      have hlt' : (lastExec (M.initDom txt) hs).size < (A hs).size := by omega
      have hne : newEvent (M.initDom txt) hs (A hs) = some (.recv c m) := by
        simp only [newEvent, hlt', ↓reduceIte, show (A hs).size - 1 =
          (lastExec (M.initDom txt) hs).size by omega]
        exact hi
      exact valid_newEvent_no_recv_sessGen F hc hrandom hvalid hr c m hne
    · have hbig : (A hs).size ≤ i := by omega
      rw [event_none_of_le_size hxE.1.1 hbig] at hi
      cases hi

end Gabbro.Core.Goal.M1.Session4
