module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Follows
public import Core.Lang.M0a.Proofs.Image.Forward.Script.Ready
public import Core.Lang.M0a.Proofs.Image.Forward.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Kept

/-
  **Every run of machine A of a program that starts contexts is one of its image on machine S**
  (`Prog.Ok.crew_forth`): the same exchanges with the outside in one order, the same marks of each context, the same
  contexts started and ended, on a host that starts a thread where the run of A started a context.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

/-- In a run whose steps are crashes and those of the threads no party sees memory. -/
theorem tame_sees {img : S.SImage} {tr : S.STrace} (h : ∀ q ∈ tr, q.2 = .crash ∨ S.Ledger.Tame q.2) (c : Nat) :
    sPartySees img tr c = [] :=
  sees_nothing (fun q hq => by
    have := h q hq
    obtain ⟨s, e⟩ := q
    cases e <;> first | (rcases this with h1 | h1 <;> cases h1 <;> done) | exact ⟨nofun, nofun⟩) c

section

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {r : Ref.Run}
  {w u : CSys} {X Y : Ctx → List Exchange} {Z : Posture} {c : Ctx}

/-- A context has ended on A where it is over in the script. -/
theorem Runs.ended (h : Runs G code decl hw ρ t W r w X Y Z u) (hs : u.ref.started c = true) :
    u.ref.ended c = (Z.lines c).over := by
  by_cases hg : G.AtGate X c
  · obtain ⟨see, hc⟩ := h.crew
    rw [(h.first c (.inr hg)).1, ((hc.idle c (.inr hg)).2 (hc.member c hs)).1.ended]
    rfl
  · exact (h.here c hs hg).ended

end

variable {p : Prog} (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include hr ho

/-- **Every run of A of a program that starts contexts, its questions answered as they are asked, is one of its image
    on S.** -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.Ok.crew_forth (hp : p.Ok) (hc : p.code.alone = false) {h : Hw} {w : Loc → Nat}
    {es : List (Option CEv)} {u : CSys} (hsel : Selected p.text h)
    (hrun : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (startA (elaborateText p.text) (domainsOfText p.text) w) es u)
    (hask : Asked (elaborateText p.text) (Decl.ofText p.text) h
      (startA (elaborateText p.text) (domainsOfText p.text) w) es)
    (hg : ∀ c d cap a shp, (Decl.ofText p.text).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es)
    (hs : ∀ c d cap shp, (Decl.ofText p.text).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es)
    {hw : S.SHw} (hh : M.hwOkS p.text hw) (hcr : hw.crashes = h.crashes) :
    ∃ os tr s, S.OsOk (M.scontract p.text) os ∧ S.SRun (M.simage p.text) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined ∧
      S.exchangesAll (M.simage p.text) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p.text).device e.1) ∧
      (∀ party, (M.decl p.text).outside party = true ∨ (M.sdeclOf p.text).device party = true →
        sPartySees (M.simage p.text) tr party = (aPartySees (startA (elaborateText p.text) (domainsOfText p.text)
          w).ref (emitted CEv.emit es) party).flatMap PartyAccess.bytes) ∧
      (∀ c, (M.decl p.text).outside c = false → (M.sdeclOf p.text).device c = false →
        sMarksOf (M.simage p.text) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p.text tr s u := by
  have A : Able p.rig (elaborateText p.text) (Decl.ofText p.text) h (wordReg p.text) (tempBase p.text)
      p.whole.regs := ⟨hp.rig hsel, fun c h => hp.codeFed h, hp.once, fun c _ => code_closes p c⟩
  obtain ⟨a, X, Y, Z, H, T, K, P, hK⟩ := script_run A hask hrun
  have G := hp.ready M hr ho hc hh (plan := fun i => T[i]?.getD false) ⟨T.length, by
    show T[T.length]?.getD false = false
    rw [List.getElem?_eq_none (Nat.le_refl _)]
    rfl⟩
  obtain ⟨tr, R, V, D, B, s, L, h1, h2, _⟩ := Plays.played G (cr := h.crashes) (fun h => hcr.trans h) P
    fun i b h => by
      show T[i]?.getD false = b
      rw [h]
      rfl
  obtain ⟨hbook, hdom⟩ := prog_booked hp hsel hrun hg hs
  have hos := planOs_ok M hp fun i => T[i]?.getD false
  have hout : S.OutsideKeeps tr (M.simage p.text) hw hw.confined := S.Ledger.quiet_keeps h1.quiet
  obtain ⟨_, _, _, _, _, still, _⟩ := Prog.Ok.crew_history hp hc M hr ho hos hh h1.run hout
  have hdev := no_device M hp
  have same : ∀ k t, s.threads k = some t → u.ref.started (R.tale k).ctx = true ∧
      (t.done || (s.stopping.map Prod.fst).contains k) = u.ref.ended (R.tale k).ctx ∧
        S.DomainAtEnd tr (M.simage p.text) k t (u.ref.dom (R.tale k).ctx) := fun k t ht => by
    have g1 := (H.live _).symm.trans (h2.mate.live k t ht)
    refine ⟨g1, ?_, .inr ⟨fun _ _ _ _ ho => absurd ho (wide_domain (wide_simage M hr _)), _, (h2.mate.mem k t ht).2,
      ?_⟩⟩
    · rw [still, H.ended g1, h2.mate.over k t ht, (h2.mate.alike _).over]
      exact Bool.or_false _
    · rw [sdecl_domain, hdom]
  refine ⟨_, tr, s, hos, h1.run, hout, ?_, fun c hc => ?_, fun c hc _ => ?_, fun c _ _ =>
    ⟨fun k t ht hk => ?_, fun _ hst => ?_⟩⟩
  · rw [h2.mate.shown]
    exact (List.filter_eq_self.mpr fun e _ => by rw [hdev]; rfl).symm
  · rw [tame_sees h1.quiet, hbook.sees (hc.resolve_right fun h => by rw [hdev] at h; cases h)]
    rfl
  · rw [← hK c hc]
    by_cases hl : Z.live c = true
    · obtain ⟨k, t, h8, rfl⟩ := h2.mate.each c hl
      rw [← h2.mate.told k t h8, (h2.calm k t h8).1.owes, List.append_nil]
    · exact h2.mate.marks c (Bool.eq_false_iff.mpr hl)
  · cases (h2.mate.mem k t ht).2.symm.trans hk
    exact same k t ht
  · obtain ⟨k, t, h3, rfl⟩ := h2.mate.each c ((H.live c).trans hst)
    exact ⟨k, t, h3, (h2.mate.mem k t h3).2, (same k t h3).2⟩

end Gabbro.Core.Lang.M0a.OnS.Script
