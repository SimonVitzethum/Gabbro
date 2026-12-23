module

public import Core.Lang.M0a.Proofs.Goal.Static
public import Core.Trusted.Goal.Statement
public import Core.Trusted.Proofs.Code.Compose.Unwired

/-
  The conjuncts of the goal about programs together (`goal_compose`, `goal_composeFree`): a text of the stage declares
  no session, so a wiring that connects dual sessions has no link, and no context waits at one.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
include ha

/-- A wiring between programs of the stage has no link. -/
theorem model_unwired {ps : List String} {w : Wiring} (hp : ∀ p ∈ ps, M.accepts p)
    (hd : DualSessions (fun k => M.decl (ps.getD k "")) ps.length w) : w = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun l hl => ?_
  obtain ⟨h1, -, -, -, -, ts, h2, -⟩ := hd.1 l hl
  have h3 : M.accepts (ps.getD l.a "") := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    exact hp _ (List.getElem_mem h1)
  obtain ⟨_, _, _, _, _, hc⟩ := model_headed M ha h3
  exact nomatch (hc.session l.ch₁).symm.trans h2

theorem goal_compose :
    ∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
      (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
      (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) →
      DualSessions (fun k => M.decl (ps.getD k "")) ps.length w → w.Ranked →
      SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
        (fun k => M.init (ps.getD k "")) ∧
      SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
        (fun k => M.decl (ps.getD k "")) hs ps.length w := by
  intro ps hs w hp _ _ hd _
  rw [model_unwired M ha hp hd]
  exact ⟨systemKept_unwired, systemKeptB_unwired⟩

theorem goal_composeFree :
    ∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
      (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
      (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) →
      DualSessions (fun k => M.decl (ps.getD k "")) ps.length w → w.Ranked →
      ∀ (ss : Nat → State) (ctls : Nat → Ctx → Ctl) (uas : Nat → Nat → Nat) (t0s : Nat → Ctx → TCtl)
        (imgs ua0s : Nat → Nat → Nat),
      (∀ k, k < ps.length → AdmissibleStart (ss k) ∧ (ss k).dom = M.initDom (ps.getD k "") ∧
        (ss k).durRegion = durableOfText (ps.getD k "") ∧
        AdmissibleCtl (M.code (ps.getD k "")) (ctls k) ∧ AdmissibleTCtl (M.code (ps.getD k "")) (t0s k)) →
      SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
        (fun k => ⟨ss k, ctls k, uas k, []⟩ : Nat → CSys) ∧
      SystemKeptB (fun k => M.execsBFrom (ps.getD k "") (hs k) (t0s k) (imgs k) (ua0s k))
        (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w := by
  intro ps hs w hp _ _ hd _ _ _ _ _ _ _ _
  rw [model_unwired M ha hp hd]
  exact ⟨systemKept_unwired, systemKeptB_unwired⟩

end Gabbro.Core.Lang.M0a
