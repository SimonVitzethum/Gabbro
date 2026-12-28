module

public import Core.Lang.M0a.Proofs.Decls.Accepted
public import Core.Lang.M0a.Proofs.Image.Forward.Realises
public import Core.Lang.M0a.Proofs.Run.Preserve
public import Core.Trusted.Proofs.Code.FairAfter
public import Core.Trusted.Proofs.Platform.S.Satisfiable.Settled

/-
  The premises of the legs hold together of a run that says something (`answered_erfuellbar`): an accepted program asks,
  gets its answer, sends it on and ends, on A and on S, on hardware with all its rows, under an operating system that
  keeps the contract, and both runs go on for ever on fair hardware.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Goal Gabbro.Core.Ref

/-- The program asks its question with 1, is answered 1, sends 1 on, and comes to its end. -/
theorem Prog.asker_runs : asker.Runs asker.number [.send 1 1, .ask 1, .look 1 (some 1), .send 2 1]
    (.fin [(['x'], .word 1), (['a'], .gone)]) :=
  (Prog.runs_iff rfl).mpr <| .ask (w := 1) rfl <| .answered (q := 1) (j := 0) (w := 1)
      rfl Nat.one_pos (Nat.le_of_ble_eq_true rfl) <|
    .send (w := 1) rfl <| .done _

/-- In a run with the exchanges of this one, every answer comes after its question and is the first to it. -/
theorem asker_split {t₁ t₂ : List Exchange} {q x : Nat}
    (h : [.send 1 1, .ask 1, .look 1 (some 1), .send 2 1] = t₁ ++ Exchange.look q (some x) :: t₂) :
    t₁ = [.send 1 1, .ask 1] ∧ q = 1 := by
  rcases t₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> cases h
  exact ⟨rfl, rfl⟩

namespace OnS

variable (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
  (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include he hr ho

omit he in
/-- A run of a text of one context whose program has ended goes on for ever, fairly. -/
theorem goes_on_ended {p : Prog} (hp : p.Lone) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract p.text) os)
    (hh : M.hwOkS p.text hw) {tr : S.STrace} {s : S.SState}
    (hrun : S.SRun (M.simage p.text) os hw (S.SState.start os) tr s)
    (hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined) (hend : ∀ k u, s.threads k = some u → u.done = true) :
    ∃ st lb, S.InfRun (M.simage p.text) os hw st lb ∧ S.Fair (M.simage p.text) os hw st lb ∧
      ∀ i x, tr[i]? = some x → (st i, lb i) = x := by
  have hs := prog_seen M hr ho hp hos hh hrun hout
  obtain ⟨u, h1, _, h2⟩ := hs.last
  have h3 : u.done = true := hend 0 u (by rw [h1]; rfl)
  obtain ⟨tr', s', u', h4, h5, h6, h7, h8, h9, _⟩ := S.empties (img := M.simage p.text) (os := os) (hw := hw) _ rfl h1
  have hall : ∀ q ∈ tr ++ tr', Own q.2 := fun q hq => (List.mem_append.mp hq).elim (hs.own q) fun hq => by
    obtain ⟨_, h⟩ := h5 q hq
    rw [h]
    rfl
  have hfl := (S.no_flushing (hrun.append h4) rfl fun q hq =>
    ⟨fun _ _ h => by have := hall q hq; rw [h] at this; exact this,
      fun h => by have := hall q hq; rw [h] at this; exact this⟩).2
  obtain ⟨h10, h11⟩ := S.ends_for_ever (hrun.append h4) (fun q hq => by
    have := hall q hq
    obtain ⟨_, e⟩ := q
    cases e <;> first | exact trivial | exact this.elim) h6 (h8.trans h3) h7 (h9.trans h2) hfl
  refine ⟨_, _, h10, h11, fun i x hx => ?_⟩
  have h : (tr ++ tr')[i]? = some x := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  unfold S.idleState S.idleEvent
  rw [h]
  rfl

/-- An answered run under all premises of the legs together: an accepted text with hardware of A and of S on which the
    selected rows hold, an operating system that keeps the contract, and a run on each machine in which the outside
    answers what was asked and nothing else happens outside; the two runs exchange the same, and each is the start of an
    infinite run on fair hardware. -/
def _root_.Gabbro.Core.Lang.M0a.AnsweredRun (M : CodeModel) : Prop :=
  ∃ (t : String) (h : Hw) (es : List (Option CEv)) (u : CSys) (os : S.Os) (hw : S.SHw)
    (tr : S.STrace) (s : S.SState), M.accepts t ∧ M.rowsHold t h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    (ReachesBy (M.step t h) (M.init t) es u ∧ WithinEnvelope (M.decl t) es ∧ M.AnswersAsked t h (M.init t) es u ∧
      (∃ (i : Nat) (c : Ctx) (m : Msg), (emitted CEv.emit es)[i]? = some (Step.recv c m)) ∧
      (∀ c d cap a shp, (M.decl t).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) ∧
      (∀ c d cap shp, (M.decl t).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) ∧
      ∃ state label, IsInfRun (M.code t) (M.decl t) h (M.init t) state label ∧
        FairRun (M.code t) (M.decl t) h state label ∧ state es.length = u ∧ ∀ i e, es[i]? = some e → label i = e) ∧
    M.hwOkS t hw ∧ S.OsOk (M.scontract t) os ∧ S.SRun (M.simage t) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (M.simage t) hw hw.confined ∧ S.InEnvelope (M.simage t) tr ∧
    S.exchangesAll (M.simage t) tr =
      (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf t).device e.1) ∧
    ∃ st lb, S.InfRun (M.simage t) os hw st lb ∧ S.Fair (M.simage t) os hw st lb ∧
      ∀ i x, tr[i]? = some x → (st i, lb i) = x

/-- **The premises of the legs hold together of a run with an answer.** -/
theorem answered_erfuellbar (ha : ∀ t, M.accepts t = accepts t) : AnsweredRun M := by
  unfold AnsweredRun
  have hp := Prog.asker_ok
  have ht : M.accepts Prog.asker.text := (ha _).trans hp.accepts
  obtain ⟨h, hw, hrows, hcpu, hh, h1, h2, h3, h4, h5, h6, h7, _⟩ := realises_forth_erfuellbar M hr he Prog.asker_ok
    false
  generalize hR : ([.send 1 1, .ask 1, .look 1 (some 1), .send 2 1] : List Exchange) = R
  have hruns := hR ▸ Prog.asker_runs
  obtain ⟨n, u, hplay, hend⟩ := hp.played (selected he hrows) hruns (by rw [← hR]; exact Nat.zero_le _)
  have hover := hend trivial
  have hcode : M.code Prog.asker.text = elaborateText Prog.asker.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  have hinit : start Prog.asker.text = M.init Prog.asker.text := by
    rw [CodeModel.init, hcode]
    rfl
  have hstep : CStep (elaborateText Prog.asker.text) (Decl.ofText Prog.asker.text) h = M.step Prog.asker.text h := by
    rw [CodeModel.step, hcode]
    rfl
  obtain ⟨es, h8, h9, h10, h11⟩ := hplay.2.split
  rw [hinit, hstep] at h8
  have hfaults : (M.decl Prog.asker.text).faults = none := hp.headed.faults
  have hrecv : ∃ m, Step.recv 0 m ∈ emitted CEv.emit es := by
    obtain ⟨m, _, _, h⟩ := h10 1 1 (by rw [← hR]; exact .tail _ (.tail _ (.head _)))
    exact ⟨m, h⟩
  have hasked : M.AnswersAsked Prog.asker.text h (M.init Prog.asker.text) es u := by
    intro es₁ c m es₂ hs
    obtain ⟨rfl, t₁, t₂, v, x, q, h12, h13, h14, h15, h16, h17, h18⟩ := h11 es₁ c m es₂ hs
    rw [← hR] at h12
    obtain ⟨rfl, hq⟩ := asker_split h12
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (h13 1 (.tail _ (.head _)))
    rw [hinit, hstep] at h15
    rw [hstep] at h16
    refine ⟨j, by rw [hj, hq], fun k st _ hk => ?_, v, _, q, h15, h16, by rw [hcode]; exact h17, rfl, h18⟩
    have hm := List.mem_of_getElem? hk
    have h19 := h9 st (by
      rw [hs]
      show st ∈ List.flatMap _ _
      rw [List.flatMap_append]
      exact List.mem_append_left _ hm)
    refine ⟨h19.1, h19.2.1, fun m' he => ?_⟩
    rw [he] at hm
    have := h14 _ _ hm
    rcases List.mem_cons.mp this with h | h
    · cases h
    · cases List.mem_singleton.mp h
  have hmain : (M.decl Prog.asker.text).outside 0 = false := (hp.calm (selected he hrows)).main
  have hgrant : ∀ c d cap a shp, (M.decl Prog.asker.text).outside c = true →
      Step.grant c d cap a shp ∉ emitted CEv.emit es := fun c d cap a shp hc hm =>
    (h9 _ hm).2.2.1 c d cap a shp (fun h => by rw [h] at hc; rw [hmain] at hc; cases hc) rfl
  have hshare : ∀ c d cap shp, (M.decl Prog.asker.text).outside c = true →
      Step.share c d cap shp ∉ emitted CEv.emit es := fun c d cap shp hc hm =>
    (h9 _ hm).2.2.2 c d cap shp (fun h => by rw [h] at hc; rw [hmain] at hc; cases hc) rfl
  have hfrom : M.init Prog.asker.text = M.initFrom Prog.asker.text fun _ => 0 := by
    rw [CodeModel.initFrom, CodeModel.init, hp.headed.durable]
    rfl
  have henv : WithinEnvelope (M.decl Prog.asker.text) es := fun _ _ h => by rw [hfaults] at h; cases h
  obtain ⟨os, tr, s, h20, _, h21, h22, h23, _, _, h24⟩ := realises_forth M hr ho he Prog.asker_ok (fun _ => 0) h es u
    (fun _ => Nat.two_pow_pos 64) hrows (hfrom ▸ h8) henv (hfrom ▸ hasked) hgrant hshare hcpu hw hh h1 h2 h3 h4 h5 h6 h7
  have hdone : ∀ k x, s.threads k = some x → x.done = true := fun k x hx => by
    have hseen := prog_seen M hr ho hp h20 hh h21 h22
    obtain ⟨y, h25, h26, h27⟩ := hseen.last
    have h28 := congrFun h25 k
    rw [hx] at h28
    by_cases hk : k = 0
    · subst hk
      cases h28
      have h29 := ((h24 0 hmain (by rw [no_device M hp])).1 0 x hx (by rw [h26]; exact hseen.ctx)).2.1
      rw [h27, hover] at h29
      rw [← h29]
      exact (Bool.or_false _).symm
    · cases h28.trans (if_neg hk)
  obtain ⟨m, hm⟩ := hrecv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  refine ⟨_, h, es, u, os, hw, tr, s, ht, hrows, ?_, hcpu, ⟨h8, henv, hasked, ⟨i, 0, m, hi⟩, hgrant, hshare,
    fairRun_after h8 fun _ c _ hc => absurd
      ((congrFun (hp.calm (selected he hrows)).delivers c).symm.trans hc) Bool.false_ne_true⟩, hh, h20, h21, h22, fun
          _ _ h => ?_, h23, goes_on_ended M hr ho Prog.asker_ok h20 hh h21 h22 hdone⟩
  · exact (hp.calm (selected he hrows)).faults
  · have h' : (M.decl Prog.asker.text).faults = _ := h
    rw [hfaults] at h'
    cases h'

end OnS

end Gabbro.Core.Lang.M0a
