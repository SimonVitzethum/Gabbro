module

public import Core.Lang.M0a.Proofs.Image.Legs.Bare

/-
  The guarantees on machine S proved so far, for the image of every accepted text, in the wording of `S.ImageKept`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- What S reads of the declarations of a text is what the text declares. -/
theorem simage_decl (M : CodeModel) (t : String) : (M.simage t).decl = M.sdeclOf t := rfl

section headed

variable {limit parties : Nat} {links questions starts : List Nat} {text : String}

theorem sdecl_bare (M : CodeModel) (cls : Headed limit parties links questions starts text) : Bare (M.sdeclOf text)
    where
  durable := cls.durable
  budget := cls.budget
  protocol _ := foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
  share _ := foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
  recover w := List.all_eq_true.mpr fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
  deterministic := List.any_eq_false.mpr fun d hd h => by
    have := cls d hd
    cases d <;> first | exact this.elim | cases h
  faults := cls.faults
  random := cls.random
  ends := List.filterMap_eq_nil_iff.mpr fun d hd => by
    have := cls d hd
    cases d <;> first | exact this.elim | rfl
  terminates _ := List.any_eq_false.mpr fun d hd h => by
    have := cls d hd
    cases d <;> first | exact this.elim | cases h
  expected _ := foldl_keep fun d hd => by have := cls d hd; cases d <;> first | exact this.elim | rfl
  privacy := cls.privacy
  guess := cls.guess

end headed

/-- The guarantees of a run on S that are proved. -/
structure RunKept (tr : S.STrace) (img : S.SImage) (hw : S.SHw) : Prop where
  raceFree : S.RaceFree tr img
  lockDiscipline : S.LockDiscipline tr img
  lockExclusive : S.LockExclusive tr img
  clausesKept : S.ClausesKept tr img
  required : S.Required tr img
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
  sharedMarked : S.SharedMarked tr img hw

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ha hr ho

/-- Every run of the image of an accepted text keeps the guarantees above. -/
theorem image_run {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) {tr : S.STrace} {s : S.SState} (hrun : S.SRun (M.simage t) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage t) hw hw.confined) : RunKept tr (M.simage t) hw := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have h := prog_seen M hr ho hp hos hh hrun hout
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  exact ⟨h.raceFree, h.lockDiscipline, h.lockExclusive, h.clausesKept, h.required, h.askProvenance, h.ctxKnown,
    h.current, h.cryptoHygiene, h.constTime, h.budgetsMet b, h.holdWithin, h.crashConsistent b, h.protocolsKept b,
    h.releasesDeclared b, h.oncePerStart, h.switchesDeclared, h.sharedMarked⟩

/-- No run of the image of an accepted text traps. -/
theorem image_whole {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) {tr : S.STrace} {s : S.SState} (hrun : S.SRun (M.simage t) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage t) hw hw.confined) : ∀ q ∈ tr, ∀ k, q.2 ≠ .trap k := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  obtain ⟨T, _, h⟩ := prog_tells M hr ho hp
  exact (h hos hh hrun hout).1.whole

/-- The statements about the image of an accepted text that are proved. -/
theorem image_kept {t : String} (ht : M.accepts t) {hw : S.SHw} (hh : M.hwOkS t hw) :
    (∀ x, (M.scontract t).persistent x = S.Taint.inDurable (M.simage t) x) ∧ ∀ os, S.OsOk (M.scontract t) os →
      S.ProbGuaranteesS (M.simage t) os hw ∧ S.Deterministic (M.simage t) os hw ∧ S.SharesKept (M.simage t) os hw ∧
      S.EffectsFaithful (M.simage t) os hw ∧ S.FaultsMasked (M.simage t) os hw := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  refine ⟨fun x => ?_, fun os hos => ⟨b.probGuarantees, b.deterministic', b.sharesKept,
    fun tr hrun i s k n args r ps hq => ?_, b.faultsMasked⟩⟩
  · rw [b.persistent]
    simp only [CodeModel.scontract, hp.headed.durable]
  · obtain ⟨⟨⟨s', h1⟩, h2⟩, _⟩ := hrun
    have h := (prog_seen M hr ho hp hos hh h1 h2).effect (prog_host M hr ho hp hos hh).exits hq
    exact .imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right
      (.imp_right (.imp_right .inl))))))))) h

end Gabbro.Core.Lang.M0a.OnS
