module
public import Core.Trusted.Proofs.K3.M1.PBig.Big5.Steps
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-!
  Memory safety at `p_big` (assignment K3-BA2) from the bundle lemmas of
  `Big5/Steps.lean`: memory safety holds at classified steps.
-/

/-- Memory safety at a classified step of `p_big`. -/
theorem pBig_memorySafeAt_formX {h : Hw} {s : State} {r : Step} (hf : PBigFormX h s r) :
    memorySafeAt s r := by
  cases r with
  | alloc c base size label kind purpose dur layout exec shp =>
    obtain ⟨hc, hlabel, hexec, hsize, hlayout, hfit, hkindord, hdisj, hfree, hdur, hwidth⟩ :=
      pBig_alloc_formX hf
    subst hc
    refine ⟨hdisj, hfree, ?_, hsize.1, hfit, ?_, ?_⟩
    · intro he
      rw [hexec] at he
      cases he
    · intro off ty w hoff hlay
      have h01 := hlayout off hoff
      have hw1 : w = 1 := (congrArg Prod.snd (Option.some.inj (h01.symm.trans hlay))).symm
      exact ⟨hwidth off ty w hlay, by omega⟩
    · intro b n hdn
      rw [hdur] at hdn
      cases hdn
  | free c cap dur shp =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_free_formX hf
    subst hc
    exact ⟨hUs, hwrite⟩
  | access c via ev a d =>
    obtain ⟨hc, ha, hUs, hcellEx, hwrite, hbound⟩ := pBig_access_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlabel, hexec, hlayout, hloc, hty, hwidth, horder,
      hevlab, hval, hdur⟩ := hcellEx
    subst hc
    refine ⟨hUs, ?_, cell, hcell, le_of_eq hloc.symm, ?_, hwrite, ?_, fun _ => hexec, ?_⟩
    · have hb := hbound cell hcell
      have hs := hsize.1
      rw [hloc]
      exact lt_of_lt_of_le (Nat.lt_add_of_pos_right hs) hb
    · have hs := hsize.1
      rw [hloc]
      exact Nat.lt_add_of_pos_right hs
    · rw [hty, hwidth]
      exact hlayout
    · have hs := hsize.1
      rw [hloc, hwidth]
      simp only [Nat.sub_self, Nat.zero_add]
      exact hs
  | grant c dst cap a shp =>
    rcases pBig_grant_formX hf with ⟨hc, -, -, hUs⟩ | ⟨hc, -, -, hUs⟩ <;> subst hc
    · exact hUs
    · exact hUs
  | quarantine c cap =>
    obtain ⟨hc, hUs⟩ := pBig_usable_formX hf
    subst hc
    exact hUs
  | crypto c key nonce purpose alg d =>
    obtain ⟨hc, hpurp, halg, hUsK, hnonce, hkeysOnce, hkeysUsed, hkeycell⟩ :=
      pBig_crypto_formX hf
    subst hc
    exact ⟨hUsK, fun n hn => (hnonce n hn).2.1⟩
  | wrap c key dest =>
    obtain ⟨hc, hUsK, hkeyex, hdestEx, hdurD, hdcapEx⟩ := pBig_wrap_formX hf
    obtain ⟨cell, hcell, hkind, hsize, hlive, hexec⟩ := hdestEx
    obtain ⟨dcap, hUsD, hlocD, hwriteD⟩ := hdcapEx
    subst hc
    exact ⟨hUsK, cell, hcell, hlive, hsize.1, hexec, dcap, hUsD, hlocD, hwriteD⟩
  | erase c via =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_erase_formX hf
    subst hc
    exact ⟨hUs, hwrite⟩
  | ctEq c a b d =>
    obtain ⟨hc, hUsA, hUsB, hA, hB, hwa, hwb⟩ := pBig_ctEq_formX hf
    obtain ⟨cellA, hcA, -, hsA⟩ := hA
    obtain ⟨cellB, hcB, -, hsB⟩ := hB
    subst hc
    exact ⟨hUsA, hUsB, ⟨cellA, hcA, hsA.1⟩, ⟨cellB, hcB, hsB.1⟩⟩
  | protect c via =>
    obtain ⟨hc, hUs, hwrite⟩ := pBig_protect_formX hf
    subst hc
    exact hUs
  | persist c via =>
    obtain ⟨hc, hUs⟩ := pBig_persist_formX hf
    subst hc
    exact hUs
  | revoke c via =>
    obtain ⟨hc, hUs⟩ := pBig_revoke_formX hf
    subst hc
    exact hUs
  | share c dst cap shp =>
    rcases pBig_share_formX hf with ⟨hc, -, hUs⟩ | ⟨hc, -, hUs⟩ <;> subst hc
    · exact hUs
    · exact hUs
  | send x1 x2 x3 x4 x5 => exact True.intro
  | recv x1 x2 => exact True.intro
  | endCtx x1 => exact True.intro
  | spawn x1 x2 x3 => exact True.intro
  | join x1 x2 => exact True.intro
  | switchDomain x1 x2 => exact True.intro
  | clockRead x1 x2 => exact True.intro
  | lockAcquire x1 x2 x3 => exact True.intro
  | ask x1 x2 => exact True.intro
  | fence x1 x2 => exact True.intro
  | mark x1 x2 => exact True.intro
  | require x1 x2 => exact True.intro
  | crash => exact True.intro
  | clause x1 x2 => exact True.intro
  | fault x1 x2 => exact True.intro
  | lockWait x1 x2 => exact True.intro
  | lockRelease x1 x2 => exact True.intro
  | tick x1 x2 x3 => exact True.intro
  | touch x1 x2 x3 => exact True.intro
  | spec x1 x2 x3 x4 x5 x6 x7 => exact True.intro
  | noise x1 x2 => exact True.intro
  | writeBack x1 => exact True.intro
  | glitch x1 x2 x3 x4 x5 => exact True.intro
  | preempt x1 x2 => exact True.intro
  | allocFail x1 x2 x3 x4 x5 x6 x7 x8 => exact True.intro
  | devWrite c via ev =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | drainDev l =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1
  | flushDev c loc gen =>
    have h1 := hf.1
    simp only [PBigForm, reduceCtorEq, false_or, exists_false, false_and, or_false] at h1

end Gabbro.Core.Goal.M1
