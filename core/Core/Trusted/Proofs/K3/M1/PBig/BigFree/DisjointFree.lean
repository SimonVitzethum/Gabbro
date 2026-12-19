module

public import Core.Trusted.Proofs.K3.M1.PBig.BigFree.TransferFree
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Disjoint

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Disjointness of a `p_big` run from a free start: the canonical disjointness
  preservation (`pBigCellsOk_apply_formX`) over the free classification, with
  disjoint bounded cells at the admissible start state itself (no cell is
  allocated there).
-/

/-- An admissible start state has disjoint bounded cells: it has no cell. -/
theorem pBigCellsOk_free_init {s : State} (hs : AdmissibleStart s) : PBigCellsOk s := by
  refine ⟨?_, ?_⟩
  · intro b cell hb
    rw [congrFun hs.1 b] at hb
    cases hb
  · intro b b' cell cell' hb
    rw [congrFun hs.1 b] at hb
    cases hb

/-- Disjointness of a `p_big` run from a free start. -/
theorem pBig_disjointRun_free {M : CodeModel} {h : Hw}
    (hclass : PBigStepClassFree (M := M) h) (hE : M.elaborate = elaborateText)
    {sInit : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart sInit)
    (hdom : sInit.dom = M.initDom p_big) (hdurr : sInit.durRegion = durableOfText p_big)
    (hctl : AdmissibleCtl (M.code p_big) ctl)
    {es : List (Option CEv)} {u : CSys}
    (hr : ReachesBy (M.step p_big h) ⟨sInit, ctl, fun _ => 0, []⟩ es u) :
    DisjointRun sInit (emitted CEv.emit es) := by
  have hinv0 : PBigInvFree ⟨sInit, ctl, fun _ => 0, []⟩ :=
    pBigInvFree_init hE hs hdom hdurr hctl
  obtain ⟨-, hall⟩ := pBig_allSteps_reaches_free hclass
    (P := fun s r => PBigCellsOk s → PBigCellsOk (r.apply s))
    (fun hf hok => pBigCellsOk_apply_formX hok hf) hinv0 hr
  have hinit : PBigCellsOk sInit := pBigCellsOk_free_init hs
  have key : ∀ n, n ≤ (emitted CEv.emit es).length →
      PBigCellsOk (sInit.after ((emitted CEv.emit es).take n)) :=
    fun n hn => pBigCellsOk_after_take hall hinit n hn
  exact ⟨fun n hn b cell hb => (key n hn).1 b cell hb,
    fun n hn b b' cell cell' hb hb' hne h1 h2 =>
      (key n hn).2 b b' cell cell' hb hb' hne h1 h2⟩

end Gabbro.Core.Goal.M1
