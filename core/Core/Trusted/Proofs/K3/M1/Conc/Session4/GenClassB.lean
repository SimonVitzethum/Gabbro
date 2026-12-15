module

public import Core.Trusted.Proofs.K3.M1.Conc.Session4.GenThreadB
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.Rows

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.Session2
open Gabbro.Core.Goal.M1.Session

/-!
  Execution classification for the generalised session body over B
  (`sessGen_b_class`, the W5b pattern of `Conc/Session3/RunsBClass`
  generalised over `outFirst`): every event of every execution of any of the
  three session texts under hardware satisfying its rows has the classified
  form `SessBEventForm` (context `0` asks, sends, ticks, touches, receives,
  crashes or runs transiently at a body address; the hardware adds faults,
  noise and write-backs). No spawn occurs, so no other context acts.
-/

/-- Execution classification for the generalised session body over B. -/
theorem sessGen_b_class {M : CodeModel} {txt : String} {outFirst : Bool}
    (F : SessGenFacts outFirst M txt)
    {h : Hw} (hc : h.cpuFaults = false)
    {x : Execution} (hx : M.execsB txt h x) :
    ∀ i e, x.event i = some e → SessBEventForm e := by
  obtain ⟨hexec, -, hrecvB, -, -, -⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, hctxs, -⟩ := hexec
  have hrecv : ∀ (c : Ctx) (j : Nat) (m : Message), x.event j = some (.recv c m) →
      m.label = 0 ∧ m.payload < 2 ^ 64 := by
    intro c j m hj
    obtain ⟨h1, h2⟩ := hrecvB j c m hj
    rw [labelOfText_eq_qlabel, F.qlabelF] at h1
    exact ⟨h1, h2⟩
  have hspawn : ∀ (s : Nat) (c₀ c' d : Nat), x.event s ≠ some (.spawn c₀ c' d) := by
    intro s c₀ c' d hs
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs c₀
    have hmem : (s, .spawn c₀ c' d) ∈ evs :=
      hevOf.1 s (.spawn c₀ c' d) hs (Or.inl ⟨rfl, rfl⟩)
    have hform := thread_sessGen_class F hc hrecv (hcInfo.1 (F.outsideF c₀)).1
      (sessGenBInv_init F c₀) (s, .spawn c₀ c' d) hmem
    rcases hform with hh | ⟨v, hh, -⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ | hh |
      ⟨pc, n, cell, w, sc, ds, hh, -⟩ <;> cases hh
  intro i e hi
  by_cases hof : e.ofHw = true
  · cases e <;> simp only [Ev.ofHw, Bool.false_eq_true, reduceCtorEq] at hof
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, rfl⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨_, _, rfl⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨_, rfl⟩))))))))
  · have hofF : e.ofHw = false := by
      cases h2 : e.ofHw with
      | false => rfl
      | true => exact absurd h2 hof
    obtain ⟨evs, hevOf, hcInfo⟩ := hctxs e.ctx
    have hmem : (i, e) ∈ evs := hevOf.1 i e hi (Or.inl ⟨rfl, hofF⟩)
    have hform := thread_sessGen_class F hc hrecv (hcInfo.1 (F.outsideF e.ctx)).1
      (sessGenBInv_init F e.ctx) (i, e) hmem
    by_cases hc0 : e.ctx = 0
    · rcases hform with hh | ⟨v, hh, hv⟩ | ⟨dd, _rd, hh⟩ | ⟨cell, w, hh⟩ | ⟨m, hh⟩ |
        hh | ⟨pc, n, cell, w, sc, ds, hh, hpc⟩
      · have hh' : e = .ask e.ctx 0 := hh
        rw [hh', hc0]
        exact Or.inl rfl
      · have hh' : e = .send e.ctx ⟨0, 0, v⟩ 0 false none := hh
        rw [hh', hc0]
        exact Or.inr (Or.inl ⟨v, rfl, hv⟩)
      · have hh' : e = .tick e.ctx dd _rd := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inl ⟨dd, _rd, rfl⟩))
      · have hh' : e = .touch e.ctx cell w := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
      · have hh' : e = .recv e.ctx m := hh
        obtain ⟨h1, h2⟩ := hrecvB i e.ctx m (by rw [← hh']; exact hi)
        rw [labelOfText_eq_qlabel, F.qlabelF] at h1
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, h1, h2⟩))))
      · have hh' : e = .crash := hh
        rw [hh']
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · have hh' : e = .spec e.ctx pc n cell w sc ds := hh
        rw [hh', hc0]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩))))))
    · by_cases hcr : e = .crash
      · rw [hcr]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · obtain ⟨s, c₀, d, hs, -, -⟩ :=
          (hcInfo.1 (F.outsideF e.ctx)).2.1 hc0 (i, e) hmem (fun hcontra => hcr hcontra)
        exact absurd hs (hspawn s c₀ e.ctx d)

/-- Execution classification at `p_sessC` (send first). -/
theorem sessGenB_class_pSessC {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessC h) {x : Execution} (hx : M.execsB p_sessC h x) :
    ∀ i e, x.event i = some e → SessBEventForm e :=
  sessGen_b_class (sessGenFacts_p_sessC hE) (pSessC_rowsHold_faultfree hE hr).2 hx

/-- Execution classification at `p_sessA` (ask first). -/
theorem sessGenB_class_pSessA {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessA h) {x : Execution} (hx : M.execsB p_sessA h x) :
    ∀ i e, x.event i = some e → SessBEventForm e :=
  sessGen_b_class (sessGenFacts_p_sessA hE) (pSessA_rowsHold_faultfree hE hr).2 hx

/-- The generalised facts at `p_sessB` (ask first) from its `SessFacts`. -/
theorem sessGenFacts_p_sessB {M : CodeModel} (hE : M.elaborate = elaborateText) :
    SessGenFacts false M p_sessB := by
  have F := Session.sessFacts_p_sessB hE
  refine ⟨F.codeEq, F.entryEq, F.instrAsk, F.instrTake, F.instrMsg, F.instrSend,
    F.instrJump, ?_, F.instrNoneAbove, F.instrNoneBelow, F.outsideF, F.qlabelF,
    F.protocolF, F.reachF, F.budgetF, F.memLimitF, F.holdLimitF, F.recoverF,
    F.constDurationF, F.deterministicF, F.faultsF, F.randomF, F.endsF, F.terminatesF,
    F.expectedF, F.privacyF, F.guessF, F.shareF, F.clearanceF, F.levelF, F.releaseF,
    F.switchesF, F.deviceF, F.domainsF, F.durableF⟩
  intro pc i hi
  rcases F.instrCases pc i hi with h | h | h | h | h
  · exact Or.inl ⟨h.1, by rw [h.2]; rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- Execution classification at `p_sessB` (ask first). -/
theorem sessGenB_class_pSessB {M : CodeModel} (hE : M.elaborate = elaborateText)
    {h : Hw} (hr : M.rowsHold p_sessB h) {x : Execution} (hx : M.execsB p_sessB h x) :
    ∀ i e, x.event i = some e → SessBEventForm e :=
  sessGen_b_class (sessGenFacts_p_sessB hE) (pSessB_rowsHold_faultfree hE hr).2 hx

end Gabbro.Core.Goal.M1.Session4
