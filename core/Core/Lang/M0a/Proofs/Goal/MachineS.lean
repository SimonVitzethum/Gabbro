module

public import Core.Lang.M0a.Proofs.Bounds.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Compare.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Compare.Serial
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Going
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.Live.Program
public import Core.Lang.M0a.Proofs.Live.Finishes
public import Core.Lang.M0a.Proofs.Image.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Taint.Program
public import Core.Lang.M0a.Proofs.Image.Taint.Walked

/-
  The goal on machine S put together (`goal_machineS`): the image of the text of a program of one context keeps every
  guarantee (`Prog.Lone.imageKept`), that of a program that starts contexts or has a lock too (`Prog.Ok.crew_kept`), and
  every accepted text is one of the two.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

/-- The conjunct of the goal on S about accepted programs linked into a system. -/
def SystemLeg (M : CodeModel) : Prop :=
  ∀ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink), (∀ p ∈ ps, M.accepts p = true) →
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧ S.OsOk (M.scontract (ps.getD k "")) (oss k)) →
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) →
    S.SystemKept (fun k => M.simage (ps.getD k "")) oss hws ps.length w

theorem simage_qlabel (M : CodeModel) (t : String) : (M.simage t).decl.qlabel = labelOfText t := rfl
theorem simage_durable (M : CodeModel) (t : String) : (M.simage t).decl.durable = durableOfText t := rfl

section kept

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) {p : Prog} {hw : S.SHw}

include hr ho

/-- No answer has a label and no byte lasts, so the thread carries no label and leaves no secret behind. -/
theorem Prog.Lone.erasure (hp : p.Lone) {os : S.Os} (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    {tr : S.STrace} {s : S.SState} (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : S.Erasure tr (M.simage p.text) s := by
  obtain ⟨_, _, K⟩ := OnS.prog_traced M hr ho hp hos hh hrun hout
  have h0 := OnS.start_wiping p.code
  have hl : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_qlabel]
    exact hp.headed.label q
  have hD : ∀ x, S.Taint.inDurable (M.simage p.text) x = false := fun x => by
    rw [S.Taint.inDurable, simage_durable, hp.headed.durable]
  exact K.erasure (fun i _ _ _ => K.writeLabel h0 hl hD i) (fun hq => K.call_blank h0 hl hD hq)

variable (hk : M.lockMemory = lockMemory)

include hk

/-- The image of the text of a program of one context keeps every guarantee of the goal on S. -/
theorem Prog.Lone.imageKept (hp : p.Lone) (hh : M.hwOkS p.text hw) :
    S.ImageKept (M.simage p.text) (M.scontract p.text) (M.hwOkS p.text) hw := by
  obtain ⟨h1, h2⟩ := OnS.image_kept M hr ho hp hh
  refine ⟨h1, fun os hos => ?_⟩
  have c9 := OnS.image_finishes M hr ho hp hos hh
  have h3 := hp.toOk.probGuaranteesS M hr ho hos hh
  obtain ⟨h4, h5, h6, h7⟩ := h2 os hos
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := OnS.image_compared M hr ho hp hos hh
  obtain ⟨c7, c8⟩ := OnS.image_goes_on M hr ho hp hos hh
  refine ⟨fun tr s hs hout hin => ?_, fun _ l => ⟨c1 l, c2 l, c3 l⟩, h3, fun os' hw' _ _ => h4 os' hw', c4, c5, c7,
      h5, c8, c6, h6, h7, c9⟩
  have R := OnS.image_run M hr ho hp hos hh hs hout
  have W := OnS.image_walked M hr ho hk hp hos hh hs hout
  have T := OnS.image_taint M hr ho hp hos hh hs hout
  exact ⟨⟨W.memSafe, W.disjoint, R.raceFree, R.lockDiscipline, R.lockExclusive, W.confined, W.noLeak,
      hp.erasure M hr ho hos hh hs hout, W.memoryWithin, T.noDownFlow, R.clausesKept, R.required, R.askProvenance,
      R.ctxKnown, W.typed⟩,
    ⟨R.current, R.cryptoHygiene, R.constTime, R.budgetsMet, R.holdWithin, R.crashConsistent, R.protocolsKept,
      W.reachKept, R.releasesDeclared, R.oncePerStart, R.switchesDeclared, T.storesWithinLabel, T.answersCurrent,
      R.sharedMarked⟩⟩

/-- The image of the text of a program that starts contexts or has a lock keeps every guarantee of the goal on S. -/
theorem Prog.Ok.crew_kept (hp : p.Ok) (hc : p.code.alone = false) (hh : M.hwOkS p.text hw) :
    S.ImageKept (M.simage p.text) (M.scontract p.text) (M.hwOkS p.text) hw := by
  have b : OnS.Bare (M.simage p.text).decl := by
    rw [OnS.simage_decl]
    exact OnS.sdecl_bare M hp.headed
  refine ⟨fun x => ?_, fun os hos => ?_⟩
  · rw [b.persistent]
    simp only [CodeModel.scontract, hp.headed.durable]
  have h3 := hp.probGuaranteesS M hr ho hos hh
  obtain ⟨h4, h5, h6, h7⟩ := OnS.Prog.Ok.crew_image hp hc M hr ho hos hh
  obtain ⟨c1, c2, c3⟩ := OnS.Prog.Ok.crew_secure hp hc M hr ho hos hh
  obtain ⟨c4, c5⟩ := OnS.Prog.Ok.crew_serial hp hc M hr ho hk hos hh
  obtain ⟨c7, c8⟩ := OnS.Prog.Ok.crew_goes_on hp hc M hr ho hos hh
  have c9 := OnS.Prog.Ok.crew_finishes M hr ho hp hc hos hh
  have c6 := OnS.Prog.Ok.crew_refines hp hc M hr ho hk hos hh
  refine ⟨fun tr s hs hout hin => ?_, fun _ l => ⟨c1 l, c2 l, c3 l⟩, h3, fun os' hw' _ _ => h4 os' hw', c4, c5, c7,
      h5, c8, c6, h6, h7, c9⟩
  have R := OnS.Prog.Ok.crew_run hp hc M hr ho hk hos hh hs hout
  have E := (OnS.Prog.Ok.crew_labels hp hc M hr ho hos hh hs hout).2
  exact ⟨⟨R.memSafe, R.disjoint, R.raceFree, R.lockDiscipline, R.lockExclusive, R.confined, R.noLeak, E,
      R.memoryWithin, R.noDownFlow, R.clausesKept, R.required, R.askProvenance, R.ctxKnown, R.typed⟩,
    ⟨R.current, R.cryptoHygiene, R.constTime, R.budgetsMet, R.holdWithin, R.crashConsistent, R.protocolsKept,
      R.reachKept, R.releasesDeclared, R.oncePerStart, R.switchesDeclared, R.storesWithinLabel, R.answersCurrent,
      R.sharedMarked⟩⟩

omit ho hk in
/-- The image of every accepted text is short enough and goes on inside itself. -/
theorem Prog.Ok.image_whole (hp : p.Ok) :
    (M.srules.code p.text).length ≤ 2 ^ 32 ∧ S.codeClosed (M.simage p.text).code := by
  cases hc : p.code.alone with
  | true => exact image_conjuncts M hr ⟨hp, hc⟩
  | false =>
    refine ⟨by rw [hr]; exact hp.code_length hc, ?_⟩
    rw [CodeModel.simage, hr]
    exact hp.crew_closed hc _ _

end kept

theorem goal_image (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) :
    ∀ t, M.accepts t → (M.srules.code t).length ≤ 2 ^ 32 ∧ S.codeClosed (M.simage t).code := by
  intro t ht
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  exact hp.image_whole M hr

/-- The goal on S for a model with the checker, the rules, the private memory and the locks of the stage. -/
theorem goal_machineS (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules)
    (ho : M.ownMemory = ownMemory) (hk : M.lockMemory = lockMemory) (system : SystemLeg M) :
    S.SGoal M.srules M.sdeclOf M.scontract (fun p => M.accepts p = true) M.hwOkS := by
  refine ⟨fun t ht => ⟨image_splits M hr t, fun hw hh => ?_⟩, system⟩
  replace ht : M.accepts t = true := ht
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  cases hc : p.code.alone with
  | true => exact Prog.Lone.imageKept M hr ho hk ⟨hp, hc⟩ hh
  | false => exact hp.crew_kept M hr ho hk hc hh

end Gabbro.Core.Lang.M0a
