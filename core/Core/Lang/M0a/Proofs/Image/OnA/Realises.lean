module

public import Core.Lang.M0a.Proofs.A.Model
public import Core.Lang.M0a.Proofs.Image.OnA.Booked
public import Core.Lang.M0a.Proofs.Image.OnA.Back

/-
  The parts of `SRealises` about the runs of S, in the wording of the goal: every run of the image of a text of one
  context is one of machine A, and no plain store of the image is marked atomic.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hr ho

/-- **Every run of the image of a program on S is explained by a run of A.** -/
theorem prog_explained {p : Prog} (hp : p.Lone) {os : S.Os} {hw : S.SHw} {tr : S.STrace} {s : S.SState} {h : Hw}
    {w : Loc → Nat}
    (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) (hsel : Selected p.text h) (hpw : h.pageWords = 512)
    (hcr : h.crashes = hw.crashes) :
    ∃ es u, ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
        (startA (elaborateText p.text) (domainsOfText p.text) w) es u ∧
      M.Matches p.text tr s (startA (elaborateText p.text) (domainsOfText p.text) w) es u := by
  obtain ⟨T, R, hT⟩ := prog_tells M hr ho hp
  have hquiet := (hT hos hh hrun hout).1.quiet
  have H := prog_host M hr ho hp hos hh
  have hseen := prog_seen M hr ho hp hos hh hrun hout
  obtain ⟨l, hl⟩ := tracks_run R H hrun (tracks_start R H (alive_start R H)) hquiet
  rw [List.nil_append] at hl
  obtain ⟨u, d, t, h1, v, h2, h3⟩ := hl.on
  have hdev := no_device M hp.toOk
  have hfil : ∀ x : List Shown, x.filter (fun e => !(M.sdeclOf p.text).device e.1) = x := fun x =>
    List.filter_eq_self.mpr fun e _ => by rw [hdev]; rfl
  obtain ⟨es, b, h4, h5, h6, h7⟩ := story_onA (hp.calm hsel) Prog.Ok.names hpw rfl (prog_lies hp)
    (start_stands hp.meek.main (prog_lies hp)) h2 (fun hn => hcr.trans (hl.crashes hn))
    (fun l₁ u v q _ hu hs => (hu.look hp hs).1) fun l₁ u v q _ hu hs => hu.first hp hs
  refine ⟨es, b, h4, ?_, ?_, ?_, fun c _ _ => ?_, fun c _ _ => ?_, fun i c q ha => ?_,
    fun c hc => ?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (no_faults h5.shows.sound))) (Nat.zero_le _)
  · exact (no_glitches h5.sound).trans hseen.no_glitch.symm
  · rw [hfil, h5.shows.ex, hl.shown]
  · by_cases hc : c = 0
    · subst hc
      rw [h5.shows.marks, hl.marks]
    · rw [h5.shows.other c hc]
      exact hseen.marks_other hc
  · refine ⟨fun k t' ht hc => ?_, fun hc hst => ?_⟩
    · obtain ⟨rfl, rfl⟩ := h1.unique ht
      rw [h1.entry, H.ctx] at hc
      cases hc
      refine ⟨by rw [h6.world.started]; rfl, ?_, .inr ⟨fun _ _ _ _ ho => absurd ho (hseen.not_op rfl), 0, ?_, ?_⟩⟩
      · rw [h1.still, h1.ended R h3]
        show (v.over || false) = _
        rw [Bool.or_false]
        cases hv : v.over with
        | true => exact (h6.over hv).symm
        | false => exact (h6.on hv).carries.ended.symm
      · rw [h1.entry]
        exact H.ctx
      · rw [sdecl_domain]
        exact h6.dom.1.symm
    · rw [h6.world.started] at hst
      exact absurd ((decide_eq_true_iff (p := c = 0)).mp hst) hc
  · obtain ⟨rfl, l₁, v₁, v₂, h8, h9, h10, h11⟩ := hl.asks i c q ha
    obtain ⟨es₁, es₂, rfl, h12⟩ := h7 l₁ h8
    refine ⟨es₁.length, ?_⟩
    rw [List.take_left' rfl]
    show List.filter _ (aExchangesAll (emitted CEv.emit es₁)) <+: _ ∧ _
    rw [hfil, h12.shows.ex, h11]
    refine ⟨List.prefix_refl _, rfl, ?_⟩
    rw [asksOpen_eq, h12.shows.asks, ← h11]
    exact (h9.look hp h10).2
  · rw [Forward.sees_own hseen.own, Forward.prog_sees hp.toOk hsel h4 h5.sound
      (hc.resolve_right fun h => by rw [hdev] at h; cases h)]
    exact .nil

/-- The first part of `SRealises`: S only does what A does, and asks only what A asks. -/
theorem realises_back (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) {p : Prog} (hp : p.Lone) :
    ∀ os hw tr s, S.OsOk (M.scontract p.text) os → M.hwOkS p.text hw →
      S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined → S.InEnvelope (M.simage p.text) tr →
      (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) → st.threads k = some t →
        (M.simage p.text).decl.ctxOf t.entry = some c → (M.sdeclOf p.text).device c = false) ∧
      ∃ h es u, M.rowsHold p.text h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes ∧
        h.faults = hw.faults ∧
        h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
        ReachesBy (M.step p.text h) (M.initOn p.text (S.SState.start os)) es u ∧
        M.Matches p.text tr s (M.initOn p.text (S.SState.start os)) es u := by
  intro os hw tr s hos hh hrun hout _
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  refine ⟨fun _ _ _ _ _ c _ _ _ => no_device M hp c, ?_⟩
  have H := prog_host M hr ho hp hos hh
  obtain ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hardware M hp hh H.faults H.cpuFaults
  obtain ⟨es, u, h10, h11⟩ := prog_explained M hr ho hp
    (w := fun l => S.read64 (S.SState.start os).durable (8 * l)) hos hh hrun hout h1.1 h9 h5
  have h0 : M.initOn p.text (S.SState.start os) = startA (elaborateText p.text) (domainsOfText p.text)
      fun l => S.read64 (S.SState.start os).durable (8 * l) := by
    rw [CodeModel.initOn, CodeModel.initFrom, CodeModel.init, hcode, hp.headed.durable]
    rfl
  refine ⟨h, es, u, h1.2 (he _).2, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · rw [h0, CodeModel.step, hcode]
    exact h10
  · rw [h0]
    exact h11

/-- The third part of `SRealises`: no plain store of the image is marked atomic. -/
theorem realises_stores {p : Prog} (hp : p.Lone) : Axiomatic.Code.ScOnly (M.code p.text) → ∀ os hw tr s,
    S.OsOk (M.scontract p.text) os → M.hwOkS p.text hw → S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
    ∀ (i : Nat) (st : S.SState) k rip o r, tr[i]? = some (st, S.SEv.exec k rip) →
      (M.simage p.text).code rip = some (.store o r) → (M.simage p.text).ann rip ≠ some .atomic := by
  intro _ os hw tr s hos hh _ i st k rip o r _ _
  rw [(prog_host M hr ho hp hos hh).ann]
  cases hx : (treeImg p.code).code rip with
  | none => exact nofun
  | some x =>
    intro h
    have := (marked_full p.code x (List.mem_of_getElem? hx)).2
    rw [show x.2 = some .atomic from h] at this
    rcases this with h | h | h | h | h | h <;> cases h

end Gabbro.Core.Lang.M0a.OnS
