module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold12

/-
  `HoldInv` together with the cell correspondence is kept by every admitted step and holds at the start.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

theorem holdInv_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d : Nat}
    {budget : Domain → Option Nat} (hh : HoldInv P rd) (hc : CellInv P rd k) (hb : BookInv budget rd.state k)
    (hg : stepGuarantees d budget rd.state r) (hadm : admitted k rd.state r = true) :
    HoldInv (P ++ [rd.event r]) (rd.next P.length r) := by
  cases r with
  | alloc c base size label kind purpose dur => exact holdInv_alloc hh hc hb hg hadm
  | grant c dd cp a => exact holdInv_grant hh hc hg hadm
  | protect c via rights => exact holdInv_protect hh hc hg hadm
  | free c via dur => exact holdInv_free hh hc hg hadm
  | quarantine c via => exact holdInv_quarantine hh hc hg hadm
  | revoke c via => exact holdInv_revoke hh hc hg hadm
  | takeBack c via => exact holdInv_takeBack hh hc hg hadm
  | endCtx c => exact holdInv_endCtx hh hc hg hadm
  | _ =>
      exact holdInv_neutral hh hc hg hadm
        (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hne <;> cases hne)

/-- The cell correspondence, the access facts and the handle facts together. -/
def HMInv : List Ev → Reader → Book → Prop := fun P rd k => MemInv P rd k ∧ HoldInv P rd

theorem hmInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget HMInv := by
  intro P rd k r hw ⟨hm, hh⟩ hb hg hadm
  exact ⟨memInv_kept P rd k r hw hm hb hg hadm, holdInv_step hh hm.1 hb hg hadm⟩

theorem holdInv_start (p : Program) : HoldInv [] (startReader p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c cap hm
    cases hm
  · intro c cap hm
    cases hm
  · intro c h hH
    obtain ⟨g, hg, _⟩ := hH
    exact absurd hg (Nat.not_lt_zero _)
  · intro b cell hcell
    cases hcell
  · intro f b gen hend
    rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;> cases hev
  · intro c h g hgv
    rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;> cases hev
  · intro i ev c h hi
    cases hi
  · intro i c key dest hi
    cases hi

theorem hmInv_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) :
    ∃ rd k, HMInv (readEvents (startReader p) 0 run) rd k :=
  kept_readB hmInv_kept ⟨memInv_start p, holdInv_start p⟩ h

end Gabbro.Core.Bridge
