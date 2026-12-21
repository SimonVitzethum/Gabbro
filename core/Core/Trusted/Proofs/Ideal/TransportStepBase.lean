module

public import Core.Trusted.Proofs.Ideal.TransportA

/-
  Application congruence for an access step between core-equivalent states, split out of
  `TransportStep` for size.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Application congruence for an access step whose two events differ only in `rf` (and the ignored
    duration and authority fields): the resulting states are core-equivalent. -/

theorem apply_access_coreEquiv {s s' : State} (h : coreEquivState s s') {c c' : Ctx} {via via' : Cap}
    {ev ev' : Event} {auth auth' : Option Msg} {dur dur' : Nat} (hc : c' = c) (hvia : via' = via)
    (hproj : { ev' with rf := none } = { ev with rf := none }) :
    coreEquivState ((Step.access c via ev auth dur).apply s) ((Step.access c' via' ev' auth' dur').apply s') := by
  obtain ⟨hcells, hword, hdurable, hheld, hdom, hstartDom, hended, hstarted, helapsed, harchElapsed, hlocks,
    hlockRank, hacquiredAt, hacquiredDom, hnextTicket, hserving, hticket, hdurRegion, hcreator,
    hspawner, hreceived, hprompted, hasked, haskedBy, hmarked, hevents, hnonces,
    hkeysUsed, hkeysOnce, hwritten, hdirty, hsecret, hbypass, hsince, hrevoked, hshared, hforced, hshapeLab, hdevPending, hdevCache, hfreshFree, hcapCtxs, haliases⟩ := h
  injection hproj with hc1 hc2 hloc hord hval hrf hw hty hlabel
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [hshapeLab, Step.apply, List.map_append, List.map_cons, List.map_nil,
      hc, hvia, hloc, hval, hc2, hlabel] <;>
    first
      | rfl
      | (exact True.intro)
      | (rw [hshapeLab])
      | exact List.Perm.refl _
      | assumption
      | exact ⟨hshared, hforced⟩
      | (simp only [List.map_append, List.map_cons, List.map_nil];
          apply List.Perm.append <;> first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
            | (apply List.singleton_perm_singleton.mpr; first | rfl | exact hproj | exact hproj.symm |
                simp only [hc1, hc2, hloc, hord, hval, hw, hty, hlabel]))
      | ((try simp only [hc, hloc, hval, hvia, ← hdom, ← hword]);
          apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption)
      | (rw [hfreshFree, hloc, hc2])
      | (apply upd_congr <;> first | rfl | assumption | exact hloc.symm | exact hval.symm)
      | (cases hw : ev.kind.writes <;>
          (try simp only [hw, hc2, hlabel, Bool.true_and, Bool.false_and, ↓reduceIte]) <;>
          (try split) <;>
          first
            | rfl
            | (exact True.intro)
            | exact List.Perm.refl _
            | assumption
            | (rw [hfreshFree, hloc, hc2])
            | (apply upd_congr <;> first | rfl | assumption | exact hloc.symm | exact hval.symm)
            | (simp only [List.map_append, List.map_cons, List.map_nil];
                apply List.Perm.append <;> first
                  | rfl
                  | (exact True.intro)
                  | exact List.Perm.refl _
                  | assumption
                  | (apply List.singleton_perm_singleton.mpr;
                      first | rfl | exact hproj | exact hproj.symm |
                        simp only [hc1, hc2, hloc, hord, hval, hw, hty, hlabel]))
            | ((try simp only [hc, hloc, hval, hvia, ← hdom, ← hword]);
                apply List.Perm.cons <;> first | rfl | exact List.Perm.refl _ | assumption))

end Gabbro.Core.IdealRun
