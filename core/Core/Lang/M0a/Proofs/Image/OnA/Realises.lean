module

public import Core.Lang.M0a.Proofs.A.Model
public import Core.Lang.M0a.Proofs.Image.OnA.Back

/-
  The parts of `SRealises` about the runs of S, in the wording of the goal: every run of the image of an accepted text
  is one of machine A, and no plain store of the image is marked atomic.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ha hr ho

/-- The first part of `SRealises`: S only does what A does, and asks only what A asks. -/
theorem realises_back (he : ∀ t, M.elaborate t = elaborateText t) {p : String} (ht : M.accepts p) :
    ∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw → S.SRun (M.simage p) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p) hw hw.confined → S.InEnvelope (M.simage p) tr →
      (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) → st.threads k = some t →
        (M.simage p).decl.ctxOf t.entry = some c → (M.sdeclOf p).device c = false) ∧
      ∃ h es u, M.rowsHold p h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes ∧
        h.faults = hw.faults ∧
        h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
        ReachesBy (M.step p h) (M.initOn p (S.SState.start os)) es u ∧
        M.Matches p tr s es u := by
  intro os hw tr s hos hh hrun hout _
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  refine ⟨fun _ _ _ _ _ c _ _ _ => no_device M hp c, ?_⟩
  have H := prog_host M hr ho hp hos hh
  obtain ⟨h, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hardware M hp hh H.faults H.cpuFaults
  obtain ⟨es, u, h10, h11⟩ := prog_explained M hr ho hp
    (w := fun l => S.read64 (S.SState.start os).durable (8 * l)) hos hh hrun hout ⟨h1.1, h1.2.1⟩ h9 h5
  refine ⟨h, es, u, h1, h2, h3, h4, h5, h6, h7, h8, ?_, h11⟩
  have h0 : M.initOn p.text (S.SState.start os) = startA (elaborateText p.text) (domainsOfText p.text)
      fun l => S.read64 (S.SState.start os).durable (8 * l) := by
    rw [CodeModel.initOn, CodeModel.initFrom, CodeModel.init, hcode, hp.headed.durable]
    rfl
  rw [h0, CodeModel.step, hcode]
  exact h10

/-- The third part of `SRealises`: no plain store of the image is marked atomic. -/
theorem realises_stores {p : String} (ht : M.accepts p) : Axiomatic.Code.ScOnly (M.code p) → ∀ os hw tr s,
    S.OsOk (M.scontract p) os → M.hwOkS p hw → S.SRun (M.simage p) os hw (S.SState.start os) tr s →
    ∀ (i : Nat) (st : S.SState) k rip o r, tr[i]? = some (st, S.SEv.exec k rip) →
      (M.simage p).code rip = some (.store o r) → (M.simage p).ann rip ≠ some .atomic := by
  intro _ os hw tr s hos hh _ i st k rip o r _ _
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  rw [(prog_host M hr ho hp hos hh).ann]
  cases hx : (treeImg p.code).code rip with
  | none => exact nofun
  | some x =>
    intro h
    have := (marked_full p.code x (List.mem_of_getElem? hx)).2
    rw [show x.2 = some .atomic from h] at this
    rcases this with h | h | h | h | h | h <;> cases h

end Gabbro.Core.Lang.M0a.OnS
