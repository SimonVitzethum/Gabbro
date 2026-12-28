module

public import Core.Lang.M0a.Proofs.Image.Forward.Script.Realises
public import Core.Lang.M0a.Proofs.Image.Forward.Realises
public import Core.Lang.M0a.Proofs.Image.OnA.Ends

/-
  **The image of a program that starts contexts realises it on machine S**: all of `SRealises` (`crew_srealises`). Every
  thread comes to its end, so none stands still for ever, and no mark of the image is that of an atomic access.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Script

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Forward

variable {p : Prog} (M : CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

/-- **No thread of a program that starts contexts stands still for ever**: a fair scheduler brings each to its end, and
    a crash shows or leaves only the thread of context `0`. -/
theorem _root_.Gabbro.Core.Lang.M0a.Prog.Ok.crew_never_still (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)
    (hp : p.Ok) (hc : p.code.alone = false) {os : S.Os} {hw : S.SHw} {st : Nat → S.SState} {lb : Nat → S.SEv} {k c n : Nat} :
    ¬ M.StandsStillS p.text os hw st lb k c n := by
  rintro ⟨hos, hh, h, _, hf, hs⟩
  have H := Prog.Ok.crew_going hp hc M hr ho hos hh
  obtain ⟨⟨t, h1, h2, _⟩, _⟩ := hs n (Nat.le_refl _)
  obtain ⟨m, hm, h3 | ⟨t', h3, h4⟩⟩ := H.finishes h hf h1 h2
  · have run : S.SRun (M.simage p.text) os hw (S.SState.start os) (S.prefixOf st lb m) (st m) := by
      clear hm h3
      induction m with
      | zero => rw [h.1]; exact .nil _
      | succ m ih => rw [S.prefixOf_succ]; exact S.Ledger.run_snoc ih (h.2.1 m)
    obtain ⟨_, _, _, _, g⟩ := H.reached run (h.2.2 m)
    obtain ⟨_, _, _, _, _, _, _, _, a⟩ := g.fell H (h3 ▸ h.2.1 m)
    obtain ⟨⟨u, g1, _, _, g2⟩, g3⟩ := hs (m + 1) (Nat.le_succ_of_le hm)
    obtain ⟨_, rfl⟩ := a.only k u g1
    cases H.entry.symm.trans g2
    have g4 := g3.trans (hs m hm).2.symm
    rw [S.prefixOf_succ, h3] at g4
    exact crash_new g4
  · obtain ⟨⟨u, g1, g2, _⟩, _⟩ := hs m hm
    cases h3.symm.trans g1
    cases g2.symm.trans h4

include hr

/-- No mark of the image is that of an atomic access. -/
theorem no_atomic (t : String) (l : Nat) : (M.simage t).ann l ≠ some .atomic := fun h => by
  have := wide_simage M hr t l
  rw [h] at this
  cases this

include ho

/-- **The image of a program that starts contexts realises it**: machine S does what machine A does, and nothing else;
    no plain store is marked atomic; and no thread stands still for ever. -/
theorem crew_srealises (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    (hp : p.Ok) (hc : p.code.alone = false) :
    M.SRealises p.text := by
  refine ⟨crew_realises M hr ho he hp hc, ?_, fun _ _ _ _ _ _ _ _ _ _ _ rip _ _ _ _ => no_atomic M hr p.text rip,
    fun _ _ _ _ _ _ _ h => (Prog.Ok.crew_never_still M hr ho hp hc h).elim⟩
  intro w h es u _ hrows hrun _ hask hg hs _ hw hh _ _ _ hcr _ _ _
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, (he _).1]
    rfl
  have h0 : ∀ w, M.initFrom p.text w = startA (elaborateText p.text) (domainsOfText p.text) w := fun w => by
    rw [CodeModel.initFrom, CodeModel.init, hcode, hp.headed.durable]
    rfl
  have h1 := asked_of hask
  rw [h0, CodeModel.step, hcode] at hrun
  rw [h0, hcode] at h1
  obtain ⟨os, tr, s, hos, h2⟩ := Prog.Ok.crew_forth M hr ho hp hc (selected he hrows) hrun h1 hg hs hh hcr
  refine ⟨os, tr, s, hos, ?_, ?_⟩
  · rw [CodeModel.initOn, h0, h0]
    exact startA_eq ..
  · rw [h0]
    exact h2

end Gabbro.Core.Lang.M0a.OnS.Script
