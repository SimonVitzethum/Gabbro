module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows
public import Core.Trusted.Proofs.K3.M1.Conc.Session.Pair
public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Platform.S.Contract
public import Core.Trusted.Proofs.K3.M1.Conc.Session.SessionS.SessionS2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A system run of the session pair over the two-move traces, with no deliveries. -/
theorem sessSysRun {M : CodeModel}
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    {hw : S.SHw} (hbuf : hw.bufLimit = some 0) :
    S.SysRun (fun k => M.simage (sessPair.getD k "")) (fun _ => S.genericOs) (fun _ => hw)
      2 [sessSLink] sessPairTrace (fun _ _ => none) := by
  obtain ⟨hA0, hA1, -⟩ := sessA_simage_code012 hfA htA
  obtain ⟨hB0, hB1, -⟩ := sessB_simage_code012 hfB htB
  refine ⟨fun k hk => ?_, fun k hk => ⟨?_, fun i => rfl⟩, fun l hl e he => ⟨?_, ?_, ?_⟩,
    ⟨fun k i => i, fun k i j _ hij _ => hij, fun l _ e _ i j _ hd _ => by cases hd⟩⟩
  · have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨⟨sessState2, sess_run hbuf hA0 hA1⟩, sessOutsideKeeps⟩
    · exact ⟨⟨sessState2, sess_run hbuf hB0 hB1⟩, sessOutsideKeeps⟩
  · simp only [sessPairTrace]
    have h2 : ¬ (k < 2) := by omega
    simp only [h2, ↓reduceIte, if_false]
  · intro i j v hd
    cases hd
  · intro i i' j' v v' _ _ _ hd
    cases hd
  · intro j v hrec
    rw [List.mem_singleton] at hl
    subst hl
    simp only [sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at he
    rcases he with rfl | rfl
    · exact absurd hrec (sessTrace_noRecvs j _ v)
    · exact absurd hrec (sessTrace_noRecvs j _ v)

/-- Each end of the session pair waits on the other at the end of the two-move traces. -/
theorem sessWaitsOnS {M : CodeModel}
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    {hw : S.SHw} (hbuf : hw.bufLimit = some 0) {k k' : Nat}
    (hk : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0)) :
    S.WaitsOnS (fun k => M.simage (sessPair.getD k "")) (fun _ => S.genericOs) (fun _ => hw)
      [sessSLink] sessPairTrace (fun _ _ => none) k k' 0 := by
  obtain ⟨hA0, hA1, hA2⟩ := sessA_simage_code012 hfA htA
  obtain ⟨hB0, hB1, hB2⟩ := sessB_simage_code012 hfB htB
  have hrun : ∀ img : S.SImage, img.code 0 = some (.movRI .rax 0) →
      img.code 1 = some (.movRI .rdi 0) →
      S.SRun img S.genericOs hw (S.SState.start S.genericOs) sessTrace sessState2 :=
    fun img h0 h1 => sess_run hbuf h0 h1
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨sessThread2, 0, ⟨sessState2, hrun _ hA0 hA1, rfl⟩, rfl, ?_, ?_, sessSLink,
      List.mem_singleton_self _, ⟨0, 0, 1, 0⟩, by
        show (⟨0, 0, 1, 0⟩ : Nat × Nat × Nat × Nat) ∈ S.SLink.ends sessSLink
        exact List.mem_cons_self, rfl, rfl, rfl, fun i v hs =>
        absurd hs (sessTrace_noSends i 0 v)⟩
    · show (M.simage p_sessA).code sessThread2.rip = some .syscall
      rw [sessThread2_facts.1]
      exact hA2
    · show ((M.simage p_sessA).io.input (sessThread2.reg .rax) sessThread2.args) = some 0
      simp only [CodeModel.simage, pSessA_scontract, sessThread2_facts.2.2.1]
      rfl
  · refine ⟨sessThread2, 0, ⟨sessState2, hrun _ hB0 hB1, rfl⟩, rfl, ?_, ?_, sessSLink,
      List.mem_singleton_self _, ⟨1, 0, 0, 0⟩, by
        show (⟨1, 0, 0, 0⟩ : Nat × Nat × Nat × Nat) ∈ S.SLink.ends sessSLink
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, rfl, rfl,
        fun i v hs => absurd hs (sessTrace_noSends i 0 v)⟩
    · show (M.simage p_sessB).code sessThread2.rip = some .syscall
      rw [sessThread2_facts.1]
      exact hB2
    · show ((M.simage p_sessB).io.input (sessThread2.reg .rax) sessThread2.args) = some 0
      simp only [CodeModel.simage, pSessB_scontract, sessThread2_facts.2.2.1]
      rfl

/-- Satisfiable over S (NV:171, third conjunct): a waiting group on S — both threads
    stand at the input call after two moves, every peer send (none) delivered. -/
theorem sessWaitsGroupWitnessS {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessS := by
  obtain ⟨hw, hwA, hwB, hbuf, -, -, -⟩ := sess_hwOkS_exists hE hfA htA hfB htB
  obtain ⟨hosA, hosB⟩ := sess_osOk (M := M)
  have hdual : ∀ l ∈ ([sessSLink] : List S.SLink),
      S.DualLink (fun k => M.simage (sessPair.getD k "")) l := by
    intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨0, 0, false, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessA).decl.session 0 = _
      rw [sess_simage_decl_session, pSessA_sessionIf]
      simp only [↓reduceIte, if_true]
    · show (M.simage p_sessB).decl.session 0 = _
      rw [sess_simage_decl_session, pSessB_sessionIf]
      simp only [↓reduceIte, if_true, Bool.not_false]
  have hcallers : S.CallersBelow (fun k => M.simage (sessPair.getD k "")) [sessSLink] := by
    intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨by show (0 : Nat) < 1; omega, 0, 0, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessA).decl.session 0 = _
      rw [sess_simage_decl_session, pSessA_sessionIf]
      simp only [↓reduceIte, if_true]
    · show (M.simage p_sessB).decl.session 0 = _
      rw [sess_simage_decl_session, pSessB_sessionIf]
      simp only [↓reduceIte, if_true]
  refine ⟨sessPair, fun _ => S.genericOs, fun _ => hw, [sessSLink], sessPairTrace,
    fun _ _ => none, [(0, 0), (1, 0)], ?_, ?_, ?_, hdual, sessSysRun hfA htA hfB htB hbuf,
    ?_, hcallers, ?_, ?_⟩
  · intro hh
    cases hh
  · intro p hp
    simp only [sessPair, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · intro k hk
    have hk2 : k < 2 := hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨hwA, hosA⟩
    · exact ⟨hwB, hosB⟩
  · intro k i s hcrash
    by_cases hk2 : k < 2
    · have htr : sessPairTrace k = sessTrace := by
        simp only [sessPairTrace, hk2, ↓reduceIte, if_true]
      rw [htr] at hcrash
      by_cases hi0 : i = 0
      · subst hi0
        simp only [sessTrace, List.getElem?_cons_zero] at hcrash
        cases hcrash
      · by_cases hi1 : i = 1
        · subst hi1
          simp only [sessTrace, List.getElem?_cons_succ, List.getElem?_cons_zero] at hcrash
          cases hcrash
        · have hnone : sessTrace[i]? = none :=
            List.getElem?_eq_none_iff.mpr (by
              simp only [sessTrace, List.length_cons, List.length_nil]; omega)
          rw [hnone] at hcrash
          cases hcrash
    · have htr : sessPairTrace k = [] := by
        simp only [sessPairTrace, hk2, ↓reduceIte, if_false]
      rw [htr] at hcrash
      simp only [List.getElem?_nil] at hcrash
      cases hcrash
  · intro hh
    cases hh
  · have hnotpend : ∀ k, k < 2 →
        ¬ S.PendingAtEndS (fun k => M.simage (sessPair.getD k "")) (fun _ => S.genericOs)
          (fun _ => hw) sessPairTrace k 0 := by
      intro k hk hpend
      obtain ⟨s, hrun, hmem⟩ := hpend
      have htr : sessPairTrace k = sessTrace := by
        simp only [sessPairTrace, hk, ↓reduceIte, if_true]
      rw [htr] at hrun
      have hexecStop : ∀ {img : S.SImage} {s0 s1 : S.SState} {k rip : Nat},
          S.SStep img.code S.genericOs hw s0 (.exec k rip) s1 → s1.stopping = s0.stopping := by
        intro img s0 s1 k rip hstep
        cases hstep with
        | exec _ _ _ _ _ _ _ _ _ _ => rfl
      cases hrun with
      | cons hstep1 hrest =>
          cases hrest with
          | cons hstep2 hrest2 =>
              cases hrest2 with
              | nil =>
                  have hstop : s.stopping = sessState1.stopping := hexecStop hstep2
                  rw [hstop] at hmem
                  exact List.not_mem_nil hmem
    intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨by show (0 : Nat) < 2; omega, hnotpend 0 (by omega), (1, 0),
        List.mem_cons_of_mem _ (List.mem_singleton_self _),
        sessWaitsOnS hfA htA hfB htB hbuf (Or.inl ⟨rfl, rfl⟩)⟩
    · refine ⟨by show (1 : Nat) < 2; omega, hnotpend 1 (by omega), (0, 0), List.mem_cons_self,
        sessWaitsOnS hfA htA hfB htB hbuf (Or.inr ⟨rfl, rfl⟩)⟩

/-- NV:171 over S for the session pair, under elaboration pinning, the session template
    hypotheses and acceptance of both texts. -/
theorem k3m1_sess_waitsGroupS {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfA : M.srules.forms p_sessA = [p_sessA]) (htA : M.srules.template p_sessA = sessTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB]) (htB : M.srules.template p_sessB = sessTemplate)
    (ha : M.accepts p_sessA = true) (hb : M.accepts p_sessB = true) :
    M.WaitsGroupWitnessS :=
  sessWaitsGroupWitnessS hE hfA htA hfB htB ha hb

end Gabbro.Core.Goal.M1.Session
