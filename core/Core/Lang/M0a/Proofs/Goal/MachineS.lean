module

public import Core.Lang.M0a.Image.Model
public import Core.Lang.M0a.Proofs.Image.Compare.Program
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.Image.Live.Program
public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Taint.Walked

/-
  The goal on machine S put together (`goal_machineS`): the guarantees of a run that are proved for the image of every
  accepted text (`OnS.image_run`, `OnS.image_walked`, `onS_erasure`), the statements about its runs that are proved
  (`OnS.image_kept`), and each open one as a premise in the wording of `S.ImageKept`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

/-- `P` holds of every run of the image of every accepted text the goal on S speaks of: under every operating system
    that keeps the contract, on all admitted hardware, among outside parties that keep to theirs. -/
def OnRuns (M : CodeModel) (P : S.STrace → S.SImage → S.SHw → S.SState → Prop) : Prop :=
  ∀ p, M.accepts p → ∀ hw, M.hwOkS p hw → ∀ os, S.OsOk (M.scontract p) os → ∀ tr s,
    S.SRun (M.simage p) os hw (S.SState.start os) tr s → S.OutsideKeeps tr (M.simage p) hw hw.confined →
      S.InEnvelope (M.simage p) tr → P tr (M.simage p) hw s

/-- `P` holds of the image of every accepted text, under every operating system and on all hardware as in `OnRuns`. -/
def OnImages (M : CodeModel) (P : S.SImage → S.Os → S.SHw → Prop) : Prop :=
  ∀ p, M.accepts p → ∀ hw, M.hwOkS p hw → ∀ os, S.OsOk (M.scontract p) os → P (M.simage p) os hw

/-- The conjunct of the goal on S about accepted programs linked into a system. -/
def SystemLeg (M : CodeModel) : Prop :=
  ∀ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink), (∀ p ∈ ps, M.accepts p = true) →
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧ S.OsOk (M.scontract (ps.getD k "")) (oss k)) →
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) →
    S.SystemKept (fun k => M.simage (ps.getD k "")) oss hws ps.length w

/-- The second part of `SRealises`: every run of A of an accepted text is one of its image, under some operating system
    that keeps the contract. -/
def ForwardLeg (M : CodeModel) : Prop :=
  ∀ p, M.accepts p →
    ∀ w h es u, (∀ l, w l < 2 ^ 64) → M.rowsHold p h → ReachesBy (M.step p h) (M.initFrom p w) es u →
    WithinEnvelope (M.decl p) es →
    M.AnswersAsked p h (M.initFrom p w) es u →
    (∀ c d cap a shp, (M.decl p).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) →
    (∀ c d cap shp, (M.decl p).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) →
    h.cpuFaults = false →
    ∀ hw : S.SHw, M.hwOkS p hw → hw.keyOf = h.keyOf →
    hw.hash = h.hash → hw.mac = h.mac → hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    hw.pageBytes = 8 * h.pageWords →
    ∃ os tr s, S.OsOk (M.scontract p) os ∧ M.initOn p (S.SState.start os) = M.initFrom p w ∧
      S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p) hw hw.confined ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      (∀ party, (M.decl p).outside party = true ∨ (M.sdeclOf p).device party = true →
        sOutsideBytes tr party = (aOutsideWrites (emitted CEv.emit es) party).flatMap wordBytes) ∧
      (∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p tr s u

theorem simage_qlabel (M : CodeModel) (t : String) : (M.simage t).decl.qlabel = labelOfText t := rfl
theorem simage_durable (M : CodeModel) (t : String) : (M.simage t).decl.durable = durableOfText t := rfl

/-- No answer has a label and no byte lasts, so the thread carries no label and leaves no secret behind. -/
theorem onS_erasure (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules)
    (ho : M.ownMemory = ownMemory) : OnRuns M fun tr img _ s => S.Erasure tr img s := by
  intro t ht hw hh os hos tr s hrun hout _
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  obtain ⟨_, _, K⟩ := OnS.prog_traced M hr ho hp hos hh hrun hout
  have h0 := OnS.start_wiping p.code
  have hl : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_qlabel]
    exact hp.headed.label q
  have hD : ∀ x, S.Taint.inDurable (M.simage p.text) x = false := fun x => by
    rw [S.Taint.inDurable, simage_durable, hp.headed.durable]
  exact K.erasure (fun i _ _ _ => K.writeLabel h0 hl hD i) (fun hq => K.call_blank h0 hl hD hq)

/-- The goal on S for a model with the checker, the rules and the private memory of the stage, which keeps no lock,
    from the statements that are open. -/
theorem goal_machineS (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules)
    (ho : M.ownMemory = ownMemory) (hk : ∀ t, M.lockMemory t = [])
    (noDownFlow : OnRuns M fun tr img _ _ => S.NoDownFlow tr img)
    (storesWithinLabel : OnRuns M fun tr img _ _ => S.StoresWithinLabel tr img)
    (answersCurrent : OnRuns M fun tr img _ _ => S.AnswersCurrent tr img)
    (system : SystemLeg M) :
    S.SGoal M.srules M.sdeclOf M.scontract (fun p => M.accepts p = true) M.hwOkS := by
  refine ⟨fun p hp => ⟨image_splits M hr p, fun hw hh => ?_⟩, system⟩
  obtain ⟨h1, h2⟩ := OnS.image_kept M ha hr ho hp hh
  refine ⟨h1, fun os hos => ?_⟩
  obtain ⟨h3, h4, h5, h6, h7⟩ := h2 os hos
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := OnS.image_compared M ha hr ho hp hos hh
  obtain ⟨c7, c8⟩ := OnS.image_goes_on M ha hr ho hp hos hh
  refine ⟨fun tr s hs hout hin => ?_, fun _ l => ⟨c1 l, c2 l, c3 l⟩, h3, h4, c4, c5, c7, h5, c8, c6, h6, h7⟩
  have R := OnS.image_run M ha hr ho hp hos hh hs hout
  have W := OnS.image_walked M hr ho ha hk hp hos hh hs hout
  have E := onS_erasure M ha hr ho p hp hw hh os hos tr s hs hout hin
  have on : ∀ {P}, OnRuns M P → P tr (M.simage p) hw s := fun h => h p hp hw hh os hos tr s hs hout hin
  exact ⟨⟨W.memSafe, W.disjoint, R.raceFree, R.lockDiscipline, R.lockExclusive, W.confined, W.noLeak, E,
      W.memoryWithin, on noDownFlow, R.clausesKept, R.required, R.askProvenance, R.ctxKnown, W.typed⟩,
    ⟨R.current, R.cryptoHygiene, R.constTime, R.budgetsMet, R.holdWithin, R.crashConsistent, R.protocolsKept,
      W.reachKept, R.releasesDeclared, R.oncePerStart, R.switchesDeclared, on storesWithinLabel, on answersCurrent,
      R.sharedMarked⟩⟩

end Gabbro.Core.Lang.M0a
