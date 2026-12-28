module

public import Core.Lang.M0a.Proofs.Live.OnA
public import Core.Lang.M0a.Proofs.Live.OnB
public import Core.Lang.M0a.Proofs.Image.OnA.Ends
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Going

/-
  Every context of an accepted text ends in each fair run, on A, on B and on S: whatever it waits for comes, since no
  loop runs for ever and no context waits for one that never ends.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

section A

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) {u0 : CSys}

/-- Every started context ends in each fair run of A from a start of a program in order. -/
theorem finishes_from {p : Prog} {h : Hw} (hp : p.Ok) (hw' : Selected p.text h)
    (hcode : M.code p.text = elaborateText p.text) (hs : Starts p h u0) {state : Nat → CSys} {label : Nat → Option CEv}
    (hr : IsInfRun (M.code p.text) (M.decl p.text) h u0 state label)
    (hf : FairRun (M.code p.text) (M.decl p.text) h state label) : M.Finishes p.text state label := by
  have hG := hp.rig hw'
  have h0 := hs.rig hp hw'
  rw [hcode] at hr hf
  intro _ N hN n c hn h1 _ _ _
  have hsn : ∀ n, ∃ see, p.rig.Alive (elaborateText p.text) (Decl.ofText p.text) h see (state n) := by
    intro n
    induction n with
    | zero => rw [hr.1]; exact ⟨_, h0⟩
    | succ n ih =>
      rcases hr.2 n with h1 | ⟨_, h1⟩
      · obtain ⟨_, h2⟩ := ih
        exact h2.next hG h1
      · rw [h1]
        exact ih
  obtain ⟨m, hm, h3⟩ := Rig.ends hG hr.2 (fun m hm hc => by
    obtain ⟨_, _, _, h3, h4⟩ := hN m hm
    exact hc.elim h3 h4) hsn hf hn h1
  exact ⟨m, hm, .inl h3⟩

include ha he in
/-- Every started context of an accepted text ends in each fair run of A. -/
theorem goal_finishesA : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Finishes p state label := by
  intro t h hp hr _ state label
  obtain ⟨p, h1, rfl, h2, h3, h4⟩ := starts_init M ha he hp hr
  exact finishes_from M h1 h2 h3 h4

include ha he in
/-- The same from every start the goal admits. -/
theorem goal_finishesAFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
    s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    ∀ state label, IsInfRun (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ state label →
      FairRun (M.code p) (M.decl p) h state label → M.Finishes p state label := by
  intro t h hp hr _ s ctl ua h1 h2 h3 h4 state label
  obtain ⟨p, h5, rfl, h6, h7, h8⟩ := starts_free M ha he hp hr h1 h2 h3 h4 (ua := ua)
  exact finishes_from M h5 h6 h7 h8

end A

/-- In a set of executions as those of a program in order every started context ends in each fair chain. -/
theorem OpenEnded.finishes {p : Prog} {hw : Hw} {t0 : Ctx → TCtl} {img ua : Nat → Nat} {E : Execution → Prop}
    (C : OpenEnded p hw t0 img ua E) (hp : p.Ok) (hs : Selected p.text hw) {outside device endless delivers : Ctx → Bool}
    {delivered : Bool} (hd : ∀ c, delivers c = false)
    (ho : ∀ c, outside c = false → (Decl.ofText p.text).outside c = false) :
    FinishesB E (elaborateText p.text) hw outside device endless delivers delivered := by
  obtain ⟨h1, h2, h3, B, h4⟩ := C.lively hp hs
  intro xs hc hf N hN n c hn hout _ hst
  obtain ⟨m, h5, h6⟩ := ends_crew h1 h2 h3 h4 hc (fun c => hf.2.2 c (.inl (hd c))) (ho c hout) hst
  obtain ⟨_, _, _, h7, h8⟩ := hN m (Nat.le_trans hn h5)
  exact ⟨m, h5, .inl (h6.elim id fun h => h.elim (absurd · h7) (absurd · h8))⟩

section B

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include he

theorem Prog.Ok.finishesB {p : Prog} {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h) :
    FinishesB (InEnvelopeB (M.decl p.text) (M.execsB p.text h)) (M.code p.text) h
      (fun c => (M.decl p.text).outside c || deviceCtx p.text c) (deviceCtx p.text) (M.decl p.text).endless
      (M.decl p.text).delivers h.lineDelivered := by
  have hs : Selected p.text h := selected he hr
  rw [hp.model_code M he]
  exact (hp.openEndedB M he hr).finishes hp hs (fun c => congrFun (hp.calm hs).delivers c)
    fun c h => (Bool.or_eq_false_iff.mp h).1

theorem Prog.Ok.finishesBFree {p : Prog} {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h) (t0 : Ctx → TCtl)
    (img ua0 : Nat → Nat) : FinishesB (InEnvelopeB (M.decl p.text) (M.execsBFrom p.text h t0 img ua0))
      (M.code p.text) h (fun c => (M.decl p.text).outside c || deviceCtx p.text c) (deviceCtx p.text)
      (M.decl p.text).endless (M.decl p.text).delivers h.lineDelivered := by
  have hs : Selected p.text h := selected he hr
  rw [hp.model_code M he]
  exact (hp.openEndedBFree M he hr t0 img ua0).finishes hp hs (fun c => congrFun (hp.calm hs).delivers c)
    fun c h => (Bool.or_eq_false_iff.mp h).1

include ha

/-- Every started context of an accepted text ends in each fair chain of B. -/
theorem goal_finishesB : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    FinishesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).endless (M.decl p).delivers h.lineDelivered := by
  intro t h hac hr _
  obtain ⟨p, hp, rfl, -⟩ := on_text M ha he hac hr
  exact hp.finishesB M he hr

/-- The same from every free start. -/
theorem goal_finishesBFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    FinishesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c) (deviceCtx p) (M.decl p).endless (M.decl p).delivers
      h.lineDelivered := by
  intro t h hac hr _ t0 img ua0
  obtain ⟨p, hp, rfl, -⟩ := on_text M ha he hac hr
  exact hp.finishesBFree M he hr t0 img ua0

end B

end Gabbro.Core.Lang.M0a

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) {p : Prog} {os : S.Os} {hw : S.SHw}
include hr ho

/-- Every thread of the image of a program in order that starts contexts ends on each fair run. -/
theorem Prog.Ok.crew_finishes (hp : p.Ok) (hc : p.code.alone = false) (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) : S.Finishes (M.simage p.text) os hw := by
  intro st lb hrun _ hf N hN n k t hn hk _
  have H := Prog.Ok.crew_going hp hc M hr ho hos hh
  by_cases hd : t.done = true
  · exact ⟨n, Nat.le_refl _, .inl ⟨t, hk, hd⟩⟩
  obtain ⟨m, h1, h2⟩ := H.finishes hrun hf hk (Bool.eq_false_iff.mpr hd)
  exact ⟨m, h1, .inl (h2.resolve_left (hN m (Nat.le_trans hn h1)).2.2.2.1)⟩

/-- The thread of the image of a program in order of one context ends on each fair run. -/
theorem image_finishes (hp : p.Lone) (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw) :
    S.Finishes (M.simage p.text) os hw := by
  intro st lb h _ hf N hN n k t hn hk _
  obtain ⟨i, h1, u, h2, h3⟩ := image_ends M hr ho hp hos hh h hf fun m hm => (hN m (Nat.le_trans hn hm)).2.2.2.1
  have H := prog_host M hr ho hp hos hh
  have R := prog_ends hp
  have run : ∀ m, S.SRun (M.simage p.text) os hw (S.SState.start os) (S.prefixOf st lb m) (st m) := fun m => by
    induction m with
    | zero => rw [h.1]; exact .nil _
    | succ m ih => rw [S.prefixOf_succ]; exact ih.snoc (h.2.1 m)
  obtain ⟨_, _, _, h4, _⟩ := (tells_run R.toRuns H (run n) (tells_start R.toRuns H) (h.2.2 n)).1.on
  obtain ⟨rfl, rfl⟩ := h4.unique hk
  exact ⟨i, h1, .inl ⟨u, h2, h3⟩⟩

end Gabbro.Core.Lang.M0a.OnS
