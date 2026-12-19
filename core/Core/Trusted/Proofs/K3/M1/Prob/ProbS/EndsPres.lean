module

public import Core.Trusted.Proofs.K3.M1.Prob.ProbA.EndsGuarantees
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresBase
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresExec
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresCallDraw
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresCallNoDraw
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresWait
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresBad
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresSpecOutside
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresSample
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresOffer
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresTail1
public import Core.Trusted.Proofs.K3.M1.Prob.ProbS3.PresTail2

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic


/-!
  Preservation of the history invariant of `p_ends` (assignment K3-W9) along a valid
  adversary's filled pick: the drawn answer and saved registers, the step bound off the long
  loop, and the absence of a stopped context.
-/

/-- One filled pick of a valid adversary preserves the history invariant of `p_ends`. -/
theorem endsHistInv_preserved {M : CodeModel} {os : S.Os} {hw : S.SHw}
    (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_ends = [p_ends]) (ht : M.srules.template p_ends = endsTemplate)
    (hos : S.OsOk S.genericContract os) (hos0 : S.OsOk (M.scontract p_ends) os)
    (hhw : M.hwOkS p_ends hw) {A : S.SAdversary} (hvalid : S.ValidSF (M.simage p_ends) os hw A)
    {h : List S.SChoice} {d : Nat}
    (hinv : endsHistInv (M := M) (os := os) (hw := hw) A h)
    (hd : Ref.Drawable (S.drawS (M.simage p_ends) (A h)) d) :
    endsHistInv (M := M) (os := os) (hw := hw) A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) := by
  obtain ⟨hreach, hinv0, hcomp, hstop⟩ := hinv
  obtain ⟨t, ht0⟩ := hinv0.2.1
  obtain ⟨hentry, hbuf, hrip16, hblocked, hdonei, hrdi, hrax2, hrax8, hrax15, hr12i,
    hraxlt, hrbx, hflags6, hloopi⟩ := hinv0.2.2.1 t ht0
  obtain ⟨haiff, hav, harax, har12, haloop, hsteps⟩ := hcomp t ht0
  have hio : (M.simage p_ends).io = S.genericContract.io := by
    have h := (scontract_generic (M := M) pEnds_text.2.2.1 pEnds_text.2.2.2.2).1
    exact h
  have h7mem : 7 ∈ M.rowsOfS p_ends := by
    rw [CodeModel.rowsOfS, ends_rowsOf hE]
    exact List.mem_cons_self
  have h3mem : 3 ∈ M.rowsOfS p_ends := by
    rw [CodeModel.rowsOfS, ends_rowsOf hE]
    exact List.mem_cons_of_mem 7 List.mem_cons_self
  have hcpu : hw.cpuFaults = false :=
    (hwOkS_facts (M := M) (p := p_ends) h7mem h3mem hhw).1
  have hctx0 : (M.simage p_ends).decl.ctxOf 0 = some 0 := by
    rw [show (M.simage p_ends).decl = M.sdeclOf p_ends from rfl]
    simp only [sdeclOf_ctxOf_single (M := M) pEnds_text.2.2.2.1, ↓reduceIte]
  have hsys := ends_syscall_rax hf ht hrax2 hrax8 hrax15 hrip16
  have hstops_ne : ∀ {n : Nat}, n ≠ 8 → ∀ args j, os.stops n args ≠ some j := by
    intro n hn args j hstop
    have h1 := ((hos.stops n args j).mp hstop).1
    exact hn (beq_iff_eq.mp h1)
  have hspawn_none : ∀ {n : Nat}, n ≠ 3 → ∀ args, os.spawn n args = none := by
    intro n hn args
    cases hsp : os.spawn n args with
    | none => rfl
    | some e =>
        have h1 := (hos.spawns n args e.1 e.2 (by rw [hsp])).1
        exact absurd h1 hn
  have hblocks0 : os.blocks 0 t.args = true := by
    rw [hos.blocksAgree]
    rfl
  have hdf : Ref.Drawable (S.drawSF (M.simage p_ends) os (A h)) d := by
    intro ws hw2
    cases hosf : os.freshRandom with
    | false =>
      simp only [S.drawSF, hosf] at hw2
      cases hw2
    | true =>
      simp only [S.drawSF, hosf] at hw2
      exact hd ws hw2
  have hreach' : S.ReachedSF (M.simage p_ends) os hw A
      (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) :=
    ReachedG.step d hdf hreach
  have hlast : S.lastS os (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
      (S.pickSF (M.simage p_ends) os hw A h d).2 := by
    simp only [S.lastS, List.getLast?_append, List.getLast?_singleton, Option.map_some,
      Option.getD_some] <;> rfl
  by_cases hfrozen : S.beforeHwS h = h
  · have hinv0' : endsInv (S.lastS os h) := by
      rw [← hfrozen]
      exact hinv0
    have ht0' : (S.lastS os h).threads 0 = some t := by
      rw [← hfrozen]
      exact ht0
    rw [hfrozen] at haiff hav harax har12 haloop hsteps
    have hnotbad : ∀ c ∈ h, c.1 ≠ some .crash ∧ ∀ a v, c.1 ≠ some (.fault a v) :=
      notbad_of_beforeHwS_eq_self hfrozen
    have hlt : t.rip < endsTemplate.length := by
      rw [endsTemplate_length]
      omega
    obtain ⟨icode, hicode⟩ : ∃ i, (M.simage p_ends).code t.rip = some i :=
      ⟨(endsTemplate[t.rip]'hlt).1, by
        rw [ends_image_code hf ht]
        simp only [List.getElem?_eq_getElem hlt, Option.map_some]⟩
    have hreg : ∀ {a i}, (M.simage p_ends).code a = some i → RegInstr i := by
      intro a i hi
      rw [ends_image_code hf ht] at hi
      cases hget : endsTemplate[a]? with
      | none =>
          simp only [hget, Option.map_none] at hi
          cases hi
      | some x =>
          simp only [hget, Option.map_some, Option.some.injEq] at hi
          apply endsTemplate_kind
          rw [← hi]
          exact List.mem_map.mpr ⟨x, List.mem_iff_getElem?.2 ⟨a, hget⟩, rfl⟩
    have hctx_of_t : (M.simage p_ends).decl.ctxOf t.entry = some 0 := by
      rw [hentry]
      exact hctx0
    have hstepvalid := hvalid.2 h d hreach hdf
    rcases hstepvalid with ⟨h1none, h2last⟩ | ⟨e, he1, hstep⟩
    · exact endsHistInv_preserved_none (st' := S.lastS os h) (e := .crash) hE hf ht hos hos0 hhw hinv0' ht0' hentry
        hbuf hrip16 hdonei hctx0 hctx_of_t hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12
          haloop hsteps (by
            have hp : S.pickSF (M.simage p_ends) os hw A h d = (none, S.lastS os h) :=
              Prod.ext h1none h2last
            rw [hp]) hio hcpu hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode,
            hicode⟩
        hreg h1none h2last
    · generalize hgen2 : (S.pickSF (M.simage p_ends) os hw A h d).2 = st' at hstep
      cases hstep with
      | exec hk hdonex hblockedx hcodei henc hexec hbl hmf hsp hstopn =>
          · exact endsHistInv_preserved_exec hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hk hdonex hblockedx
                  hcodei henc
              hexec hbl hmf hsp (S.SStep.exec hk hdonex hblockedx hcodei henc hexec hbl hmf hsp hstopn) rfl rfl
      | call hk hdonex hcodei hstops hspawn hbuflim hblocks hrbound hbytes hans _ =>
          by_cases hdraw : S.drawS (M.simage p_ends) (A h) = some [1, 1]
          · exact endsHistInv_preserved_call_draw hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t
              hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu
              hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hk hdonex hcodei
                  hstops
              hspawn hbuflim hblocks hrbound hbytes hans hdraw rfl rfl
          · exact endsHistInv_preserved_call_nodraw hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t
              hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu
              hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hk hdonex hcodei
                  hstops
              hspawn hbuflim hblocks hrbound hbytes hans hdraw rfl rfl
      | wait hk hdonex hcodei hblocks hblockedf _ =>
          · exact endsHistInv_preserved_wait hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hk hdonex hcodei hblocks
                  hblockedf
              rfl rfl
      | crash _ =>
          · exact endsHistInv_preserved_crash hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg rfl
      | fault h1 h2 =>
          rename_i a v
          · exact endsHistInv_preserved_fault hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg h1 h2 rfl
      | spec hk hdonex hblockedx htrans _ =>
          · exact endsHistInv_preserved_spec hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hk hdonex hblockedx
                  htrans rfl rfl
      | @outside party a v hvlt =>
          · exact endsHistInv_preserved_outside (party := party) (a := a) hE hf ht hos hos0 hhw hinv0' ht0' hentry
              hbuf hrip16 hdonei hctx0 hctx_of_t hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12
                  haloop hsteps
              hgen2 he1 hio hcpu hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg
                  hvlt rfl rfl
      | @outsideRead party a =>
          · exact endsHistInv_preserved_outsideRead (party := party) (a := a) hE hf ht hos hos0 hhw hinv0' ht0' hentry
              hbuf hrip16 hdonei hctx0 hctx_of_t hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12
                  haloop hsteps
              hgen2 he1 hio hcpu hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg
                  rfl rfl
      | sampled h1 h2 h3 h4 =>
          · exact endsHistInv_preserved_sampled hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg h1 h2 h3 h4 rfl rfl
      | evict =>
          rename_i w
          · exact endsHistInv_preserved_evict (w := w) hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei
              hctx0 hctx_of_t
              hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu
              hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg rfl rfl
      | flushDone hmem =>
          · exact endsHistInv_preserved_flushDone hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t
              hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu
              hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hmem rfl rfl
      | outsideOffer hk hdonex hcodei hblocks _ =>
          · exact endsHistInv_preserved_outsideOffer hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t
              hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu
              hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 ⟨icode, hicode⟩ hreg hk hdonex hcodei
                  hblocks rfl
                  rfl
      | drain hk hbufk =>
          · exact endsHistInv_preserved_drain hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 hicode hreg hk hbufk
      | @flush k tt o hk hdonef hblockedf hcodef henc =>
          · exact endsHistInv_preserved_flush hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 hicode hreg hk hdonef hblockedf hcodef henc
      | @glitch k tt r v hgl hv hk hdonef hblockedf =>
          · exact endsHistInv_preserved_glitch (r := r) hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei
              hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 hicode hreg hgl hv hk hdonef hblockedf
      | @trap k tt rdiv hk hdonef hblockedf hcodef hnd =>
          · exact endsHistInv_preserved_trap hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 hicode hreg hk hdonef hblockedf hcodef hnd
      | @splitTrap k tt o rreg hk hdonef hblockedf henc hsplit hcodef hlt =>
          · exact endsHistInv_preserved_splitTrap hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t
              hreach' hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu
              hsys hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 hicode hreg hk hdonef hblockedf henc
              hsplit hcodef hlt
      | @udTrap k tt hk hdonef hblockedf hbad =>
          · exact endsHistInv_preserved_udTrap hE hf ht hos hos0 hhw hinv0' ht0' hentry hbuf hrip16 hdonei hctx0
              hctx_of_t hreach'
              hlast hnotbad hfrozen hstop hinv0 hcomp haiff hav harax har12 haloop hsteps hgen2 he1 hio hcpu hsys
              hstops_ne hspawn_none hblocks0 hd hrdi hrax2 hrax8 hrax15 hicode hreg hk hdonef hblockedf hbad
      | stopNow _ _ hstopin _ =>
          rw [hinv0'.2.2.2] at hstopin
          exact absurd hstopin List.not_mem_nil
  · have hbad : ∃ ch ∈ h, ch.1 = some .crash ∨ ∃ a v, ch.1 = some (.fault a v) := by
      by_contra hcon
      apply hfrozen
      apply beforeHwS_of_not_bad
      intro c hc
      by_contra hc2
      push_neg at hc2
      exact hcon ⟨c, hc, by
        by_cases hc1 : c.1 = some .crash
        · exact Or.inl hc1
        · exact Or.inr (hc2 hc1)⟩
    have hbefore : S.beforeHwS (h ++ [S.pickSF (M.simage p_ends) os hw A h d]) =
        S.beforeHwS h :=
      beforeHwS_append_of_bad (l := [S.pickSF (M.simage p_ends) os hw A h d]) (by
        obtain ⟨ch, hch, hb⟩ := hbad
        exact ⟨ch, hch, hb⟩)
    refine ⟨hreach', ?_, ?_, ?_⟩ <;> rw [hbefore]
    · exact hinv0
    · intro tt htt
      exact hcomp tt htt
    · exact hstop

end Gabbro.Core.Goal.M1
