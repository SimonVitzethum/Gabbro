module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Crowd
public import Core.Lang.M0a.Proofs.Image.Cast.Back.Calls

/-
  The guarantees on machine S proved so far for the image of a program that starts contexts, in the wording of
  `S.ImageKept`: those of a run (`Prog.Ok.crew_run`), and those of the image (`Prog.Ok.crew_image`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The guarantees of a run on S of a program that starts contexts that are proved. -/
structure CrewKept (tr : S.STrace) (img : S.SImage) : Prop where
  raceFree : S.RaceFree tr img
  lockDiscipline : S.LockDiscipline tr img
  lockExclusive : S.LockExclusive tr img
  clausesKept : S.ClausesKept tr img
  askProvenance : S.AskProvenance tr img
  ctxKnown : S.CtxKnown tr img
  current : S.Current tr img
  cryptoHygiene : S.CryptoHygiene tr img
  constTime : S.ConstTime tr img
  budgetsMet : S.BudgetsMet tr img
  holdWithin : S.HoldWithin tr img
  crashConsistent : S.CrashConsistent tr img
  protocolsKept : S.ProtocolsKept tr img
  releasesDeclared : S.ReleasesDeclared tr img
  oncePerStart : S.OncePerStart tr img
  switchesDeclared : S.SwitchesDeclared tr img

theorem Crowded.kept {tr : S.STrace} {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} (h : Crowded img tr)
    (b : Bare img.decl) (hl : ∀ l, img.decl.holdLimit l = none) (hr : S.SRun img os hw (S.SState.start os) tr s)
    (hs : S.RaceFree tr img ∧ S.LockExclusive tr img ∧ S.LockDiscipline tr img) : CrewKept tr img :=
  ⟨hs.1, hs.2.2, hs.2.1, h.clausesKept, h.askProvenance, h.ctxKnown, h.current, h.cryptoHygiene, h.constTime,
    h.budgetsMet b, h.holdWithin hl, h.crashConsistent b, h.protocolsKept b, h.releasesDeclared b, h.oncePerStart hr,
    h.switchesDeclared⟩

theorem sdecl_hold (M : CodeModel) {limit parties : Nat} {links questions starts : List Nat} {text : String}
    (cls : Headed limit parties links questions starts text) (l : Nat) : (M.sdeclOf text).holdLimit l = none :=
  cls.holdLimit l

variable {p : Prog} (hp : p.Ok) (hc : p.crew ≠ []) (M : CodeModel) (hr : M.srules = srules)
  (ho : M.ownMemory = ownMemory) {os : S.Os} {hw : S.SHw}

include hp hc hr ho

/-- **Every run of the image of a program that starts contexts keeps the guarantees above.** -/
theorem Prog.Ok.crew_run (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : CrewKept tr (M.simage p.text) := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hl : ∀ l, (M.simage p.text).decl.holdLimit l = none := by
    rw [simage_decl]
    exact sdecl_hold M hp.headed
  exact (Prog.Ok.crowded M hr ho hp hc hos hh hrun hout).kept b hl hrun
    (Prog.Ok.crew_legs hp hc M hr ho hos hh hrun hout)

/-- **The guarantees of the image of a program that starts contexts that are proved.** -/
theorem Prog.Ok.crew_image (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.ProbGuaranteesS (M.simage p.text) os hw ∧ S.Deterministic (M.simage p.text) os hw ∧
      S.SharesKept (M.simage p.text) os hw ∧ S.EffectsFaithful (M.simage p.text) os hw ∧
      S.FaultsMasked (M.simage p.text) os hw := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  have O := Prog.Ok.cast hp hc M hr ho hos hh
  refine ⟨b.probGuarantees, b.deterministic', b.sharesKept, fun tr hrun i s k n args r ps hq => ?_, b.faultsMasked⟩
  obtain ⟨⟨⟨s', h1⟩, h2⟩, _⟩ := hrun
  obtain ⟨_, _, _, h3, _⟩ := Cast.history O (entry_main hp) (firm_crew hp hc M hr ho hos hh) h1 h2
    (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.disjointMaps
  exact .imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right
    (.imp_right .inl)))))))) (Cast.named O h3 hq)

end Gabbro.Core.Lang.M0a.OnS
