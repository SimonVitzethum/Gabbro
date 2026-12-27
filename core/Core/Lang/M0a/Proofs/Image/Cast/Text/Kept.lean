module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Labels.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Memory.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Answers.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Leaks.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Speaks
public import Core.Lang.M0a.Proofs.Image.Several.Text.Again

/-
  The guarantees on machine S proved so far for the image of a program that starts contexts, in the wording of
  `S.ImageKept`: those of a run (`Prog.Ok.crew_run`), and those of the image (`Prog.Ok.crew_image`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- The guarantees of a run on S of a program that starts contexts that are proved. Ten of them say nothing about
    today's programs beyond that their text has no form they speak of: no mark shows it (`askProvenance`, `current`,
    `cryptoHygiene`, `constTime`, `switchesDeclared`), or no header declares it (`budgetsMet`, `holdWithin`,
    `crashConsistent`, `protocolsKept`, `releasesDeclared`). A form that brings one of these needs its own proof. -/
structure CrewKept (tr : S.STrace) (img : S.SImage) (hw : S.SHw) (s : S.SState) : Prop where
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
  required : S.Required tr img
  reachKept : S.ReachKept tr img
  disjoint : S.Disjoint tr img
  noDownFlow : S.NoDownFlow tr img
  storesWithinLabel : S.StoresWithinLabel tr img
  answersCurrent : S.AnswersCurrent tr img
  memoryWithin : S.MemoryWithin tr img
  noLeak : S.NoLeak tr img s
  memSafe : S.MemSafe tr img
  typed : S.Typed tr img
  confined : S.Confined tr img hw
  sharedMarked : S.SharedMarked tr img hw

theorem Crowded.kept {tr : S.STrace} {img : S.SImage} {os : S.Os} {hw : S.SHw} {s : S.SState} (h : Crowded img tr)
    (b : Bare img.decl) (hl : ∀ l, img.decl.holdLimit l = none) (hr : S.SRun img os hw (S.SState.start os) tr s)
    (hs : S.RaceFree tr img ∧ S.LockExclusive tr img ∧ S.LockDiscipline tr img)
    (hq : S.Required tr img) (hk : S.ReachKept tr img) (hd : S.Disjoint tr img)
    (hf : S.NoDownFlow tr img ∧ S.StoresWithinLabel tr img) (ha : S.AnswersCurrent tr img)
    (hm : S.MemoryWithin tr img) (hn : S.NoLeak tr img s)
    (hsafe : S.MemSafe tr img ∧ S.Typed tr img ∧ S.Confined tr img hw ∧ S.SharedMarked tr img hw) :
    CrewKept tr img hw s :=
  ⟨hs.1, hs.2.2, hs.2.1, h.clausesKept, h.askProvenance, h.ctxKnown, h.current, h.cryptoHygiene, h.constTime,
    h.budgetsMet b, h.holdWithin hl, h.crashConsistent b, h.protocolsKept b, h.releasesDeclared b, h.oncePerStart hr,
    h.switchesDeclared, hq, hk, hd, hf.1, hf.2, ha, hm, hn, hsafe.1, hsafe.2.1, hsafe.2.2.1, hsafe.2.2.2⟩

theorem sdecl_hold (M : CodeModel) {limit parties : Nat} {links questions starts : List Nat} {text : String}
    (cls : Headed limit parties links questions starts text) (l : Nat) : (M.sdeclOf text).holdLimit l = none :=
  cls.holdLimit l

variable {p : Prog} (hp : p.Ok) (hc : p.code.alone = false) (M : CodeModel) (hr : M.srules = srules)
  (ho : M.ownMemory = ownMemory) {os : S.Os} {hw : S.SHw}

/-- The lines of a program in order keep the order of the points. -/
theorem Prog.Ok.orders : (p.cast hp).Orders p.needsOf where
  main := if_pos rfl
  require h hs := hp.dueAt h (Regs.begin_new _) (hs.cut (.more .require))
  spawn {t s x d on S} hs := by
    have h := hp.dueAt p.zero_context (Regs.begin_new _) (hs.cut (.more .started))
    have h0 : p.needsOf 0 = [] := if_pos rfl
    rwa [h0, List.append_nil] at h

include hp hc hr ho

/-- A run of the image of a program that starts contexts has one history. -/
theorem Prog.Ok.crew_history (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) {tr : S.STrace}
    {s : S.SState} (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) :
    ∃ γ K V, S.Ledger.Annals ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp)) tr (M.simage p.text) os hw
      (p.lockSites hp) ((p.cast hp).start 0) tr.length γ K V ∧ V tr.length = s ∧ s.stopping = [] ∧
        ∃ D, S.Ledger.Tales ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp)).shut tr (M.simage p.text) os hw
          (p.lockSites hp) (γ tr.length) D tr.length (K tr.length) s := by
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  exact Cast.history (Prog.Ok.cast hp hc M hr ho hos hh) (entry_main hp) (firm_crew hp hc M hr ho hos hh) hrun hout
    (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) hos.disjointMaps

omit hr ho in
/-- **The regions of a program that starts contexts are disjoint**, also over time and across its threads. -/
theorem Prog.Ok.crew_disjoint (hm : M.lockMemory = lockMemory) {tr : S.STrace} {γ : Nat → Nat → Tale}
    {K : Nat → S.Ledger.Book} {V : Nat → S.SState}
    (O : (p.cast hp).Ok (M.simage p.text) os hw (p.lockSites hp)) (hap : S.Ledger.Apart os)
    (h : S.Ledger.Annals ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp)) tr (M.simage p.text) os hw
      (p.lockSites hp) ((p.cast hp).start 0) tr.length γ K V) : S.Disjoint tr (M.simage p.text) :=
  Cast.disjoint O (Prog.Ok.orders hp) (Prog.Ok.plots hp hc) (Prog.Ok.racked hp) hap h (congrFun hm _).symm

omit hc hr ho in
/-- **A program that starts contexts stays within its declared reach**: every context has the reach of the program. -/
theorem Prog.Ok.crew_reach {tr : S.STrace} {γ : Nat → Nat → Tale} {K : Nat → S.Ledger.Book} {V : Nat → S.SState}
    (O : (p.cast hp).Ok (M.simage p.text) os hw (p.lockSites hp))
    (h : S.Ledger.Annals ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp)) tr (M.simage p.text) os hw
      (p.lockSites hp) ((p.cast hp).start 0) tr.length γ K V) : S.ReachKept tr (M.simage p.text) :=
  Cast.reachKept O (Prog.Ok.orders hp) h (Prog.Ok.speaks hp M) (fun _ => Prog.Ok.link_known hp M)
    (fun _ => question_in) (fun _ _ => Prog.Ok.reach_one hp M) fun _ => Prog.Ok.reach_all hp M

/-- **What the labels of a run say**: no label flows down, what is stored stays within the label of its region, and no
    thread leaves a secret behind, at the end of a region, at its own end or in memory. No text of today gives a label
    to an answer or a region, so the labels are those a start leaves in the registers. -/
theorem Prog.Ok.crew_labels (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) {tr : S.STrace}
    {s : S.SState} (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) :
    (S.NoDownFlow tr (M.simage p.text) ∧ S.StoresWithinLabel tr (M.simage p.text)) ∧
      S.Erasure tr (M.simage p.text) s := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hl : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  have C := Prog.Ok.crowded M hr ho hp hc hos hh hrun hout
  have H : Standing (p.part 0) (M.simage p.text) := (Prog.Ok.cast hp hc M hr ho hos hh).code 0 p.zero_context
  have h0 := main_wiping hp hc
  exact ⟨⟨C.noDownFlow H hl h0 b.persistent hrun, C.storesWithinLabel H hl h0 b.persistent hrun⟩,
    C.erasure H hl h0 b.persistent hrun⟩

omit hr ho in
/-- **A thread of a program that starts contexts leaves no region and no lock behind**; the place of a lock that context
    `0` gives up is free. -/
theorem Prog.Ok.crew_leaks (hos : S.OsOk (M.scontract p.text) os) {tr : S.STrace} {s : S.SState}
    {γ : Nat → Nat → Tale} {K : Nat → S.Ledger.Book} {V : Nat → S.SState}
    (O : (p.cast hp).Ok (M.simage p.text) os hw (p.lockSites hp)) (hF : S.Ledger.Firm (M.simage p.text) os hw)
    (C : Crowded (M.simage p.text) tr) (hE : S.LockExclusive tr (M.simage p.text))
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (h : S.Ledger.Annals ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp)) tr (M.simage p.text) os hw
      (p.lockSites hp) ((p.cast hp).start 0) tr.length γ K V) (hs : V tr.length = s) :
    S.NoLeak tr (M.simage p.text) s := by
  have hio : (M.simage p.text).io = (M.scontract p.text).io := by rw [CodeModel.simage, image_io]
  exact Cast.noLeak O (Prog.Ok.orders hp) (Prog.Ok.plots hp hc) (Prog.Ok.racked hp) (Prog.Ok.gives hp)
    hos.disjointMaps h (entry_main hp) C.first hE (fun _ _ => C.not_op rfl) (S.Ledger.run_cold hF hrun)
    (fun n args r => (hos.mapsAgree n args r).trans (by rw [hio]))
    (fun n args => (hos.unmapsAgree n args).trans (by rw [hio])) (fun _ _ => C.not_op rfl) hs

/-- **A program that starts contexts is safe in memory**: each access of its threads lies in a live and mapped region
    its thread holds, on one word of its layout, or works on a lock in the words of that lock. What a context gives is
    the place of a lock, live and held, and it goes to a context that runs; its private memory stays its own.
    What another thread can see it marks. -/
theorem Prog.Ok.crew_safe (hm : M.lockMemory = lockMemory) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) {γ : Nat → Nat → Tale} {K : Nat → S.Ledger.Book}
    {V : Nat → S.SState} (h : S.Ledger.Annals ((p.cast hp).trail (M.simage p.text) os (p.lockSites hp)) tr
      (M.simage p.text) os hw (p.lockSites hp) ((p.cast hp).start 0) tr.length γ K V) :
    S.MemSafe tr (M.simage p.text) ∧ S.Typed tr (M.simage p.text) ∧ S.Confined tr (M.simage p.text) hw ∧
      S.SharedMarked tr (M.simage p.text) hw := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hl : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  have C := Prog.Ok.crowded M hr ho hp hc hos hh hrun hout
  have O := Prog.Ok.cast hp hc M hr ho hos hh
  have H : Standing (p.part 0) (M.simage p.text) := O.code 0 p.zero_context
  have hls : lockMemory p.text = (M.simage p.text).decl.locks := (congrFun hm _).symm
  have P := hls ▸ Prog.Ok.plots hp hc
  have F := reticent_simage M hr p.text
  have B := hls ▸ Prog.Ok.grounds hp hc
  have hE := (Prog.Ok.crew_legs hp hc M hr ho hos hh hrun hout).2.1
  have hW := fun i => lflows_zero (b := 0) (C.writeLabel H hl (main_wiping hp hc) b.persistent hrun i)
  have R := Prog.Ok.orders hp
  have N := Prog.Ok.racked hp
  have G := Prog.Ok.gives hp
  have hp' : ∀ i a, tr.op (M.simage p.text) i ≠ some (.protect a) := fun _ _ => C.not_op rfl
  have hw' : ∀ i a, tr.op (M.simage p.text) i ≠ some (.switchDomain a) := fun _ _ => C.not_op rfl
  exact ⟨Cast.memSafe O R P N G hos.disjointMaps (entry_main hp) C.first h hp' hw' F B hE hos.loads.symm
      b.persistent hW b,
    Cast.typed O R P N G hos.disjointMaps (entry_main hp) C.first h hp' hw' F B hE hos.loads.symm b.persistent hW,
    Cast.confined O R P N G hos.disjointMaps (entry_main hp) C.first h hp' hw' hE b.durable (fun _ _ => C.not_op rfl)
      fun c hc => Prog.Ok.inside hp M hc,
    Cast.sharedMarked O R P N G hos.disjointMaps (entry_main hp) C.first h hp' hw' F B hE hos.loads.symm b.persistent hW
      (Prog.Ok.crew_disjoint hp hc M hm O hos.disjointMaps h) fun _ _ => C.not_op rfl⟩

/-- **Every run of the image of a program that starts contexts keeps the guarantees above.** -/
theorem Prog.Ok.crew_run (hm : M.lockMemory = lockMemory) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) : CrewKept tr (M.simage p.text) hw s := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have hl : ∀ l, (M.simage p.text).decl.holdLimit l = none := by
    rw [simage_decl]
    exact sdecl_hold M hp.headed
  obtain ⟨_, _, _, h, hs, _⟩ := Prog.Ok.crew_history hp hc M hr ho hos hh hrun hout
  exact (Prog.Ok.crowded M hr ho hp hc hos hh hrun hout).kept b hl hrun
    (Prog.Ok.crew_legs hp hc M hr ho hos hh hrun hout)
    (Cast.required (Prog.Ok.cast hp hc M hr ho hos hh) (Prog.Ok.orders hp) h)
    (Prog.Ok.crew_reach hp M (Prog.Ok.cast hp hc M hr ho hos hh) h)
    (Prog.Ok.crew_disjoint hp hc M hm (Prog.Ok.cast hp hc M hr ho hos hh) hos.disjointMaps h)
    (Prog.Ok.crew_labels hp hc M hr ho hos hh hrun hout).1
    (Cast.answersCurrent (Prog.Ok.crowded M hr ho hp hc hos hh hrun hout) (Prog.Ok.cast hp hc M hr ho hos hh)
      (Prog.Ok.orders hp) (Prog.Ok.fresh hp) h b.durable)
    (Cast.memoryWithin (Prog.Ok.cast hp hc M hr ho hos hh) (Prog.Ok.orders hp) (Prog.Ok.plots hp hc)
      (Prog.Ok.racked hp) hos.disjointMaps (Prog.Ok.budget hp hc M ho) h
      (Prog.Ok.crew_disjoint hp hc M hm (Prog.Ok.cast hp hc M hr ho hos hh) hos.disjointMaps h))
    (Prog.Ok.crew_leaks hp hc M hos (Prog.Ok.cast hp hc M hr ho hos hh) (firm_crew hp hc M hr ho hos hh)
      (Prog.Ok.crowded M hr ho hp hc hos hh hrun hout) (Prog.Ok.crew_legs hp hc M hr ho hos hh hrun hout).2.1 hrun h hs)
    (Prog.Ok.crew_safe hp hc M hr ho hm hos hh hrun hout h)

/-- **The guarantees of the image of a program that starts contexts that are proved.** Only `EffectsFaithful` speaks of
    what its runs do; the others hold because no header of today declares what they speak of. -/
theorem Prog.Ok.crew_image (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.ProbGuaranteesS (M.simage p.text) os hw ∧
      (∀ os' hw', S.Deterministic (M.simage p.text) os os' hw hw') ∧
      S.SharesKept (M.simage p.text) os hw ∧ S.EffectsFaithful (M.simage p.text) os hw ∧
      S.FaultsMasked (M.simage p.text) os hw := by
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  refine ⟨b.probGuarantees, b.deterministic', b.sharesKept, fun tr hrun i s k n args r ps hq => ?_, b.faultsMasked⟩
  obtain ⟨⟨⟨s', h1⟩, h2⟩, _⟩ := hrun
  obtain ⟨_, _, _, h3, _⟩ := Prog.Ok.crew_history hp hc M hr ho hos hh h1 h2
  exact .imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right (.imp_right
    (.imp_right (.imp_right .inl))))))))) (Cast.named (Prog.Ok.cast hp hc M hr ho hos hh) h3 hq)

end Gabbro.Core.Lang.M0a.OnS
