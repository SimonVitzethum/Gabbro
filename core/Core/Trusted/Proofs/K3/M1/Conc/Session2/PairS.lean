module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.IoS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.EventsS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2.SessionS2

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The S system run of the output-first pair `p_sessC`/`p_sessB` (assignment
  K3-W5, NV:144): one ping-pong round on machine S. `p_sessC` sends first,
  `p_sessB` takes that answer at its input call and sends back, and
  `p_sessC` takes the reply at its loop input call.
-/

/-- One S hardware choice admitted by the rows `[7,7,3]` of `p_sessB`, with a
    one-store buffer bound and no faults, crashes or cpu faults. -/
theorem sessB_hwOkS_exists {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hf : M.srules.forms p_sessB = [p_sessB])
    (ht : M.srules.template p_sessB = Session.sessTemplate) :
    ∃ hw, M.hwOkS p_sessB hw ∧ hw.bufLimit = some 0 ∧
      hw.crashes = false ∧ hw.faults = false ∧ hw.cpuFaults = false := by
  obtain ⟨h, hplat, -, -, -, -, hpage, -, -, -, -, -, -, -, -, -, hholds⟩ :=
    Gabbro.Core.Goal.M1.RefNamed.refHwExists
  set hw : S.SHw := { S.shwZero with
    hash := h.hash, mac := h.mac, keyOf := h.keyOf,
    retAddr := fun i => i % 2 ^ 32, doit := true, fixedFreq := true, valPrefetch := false,
    specBarrier := true, specFollowsCode := true, sampling := false, bufLimit := some 0,
    pageBytes := 4096, confined := fun _ => false, imageIntact := true } with hwdef
  have key : M.rowsOfS p_sessB = [7, 3, 18] →
      (∀ a, 11 ≤ a → (M.simage p_sessB).code a = none) → M.hwOkS p_sessB hw := by
    intro hrowsS hcode11
    refine ⟨h, fun i hi => ?_, hplat, rfl, rfl, rfl, ?_, rfl, (fun hc => by cases hc),
      (fun hc => by cases hc), (fun hc => by cases hc),
      fun i => Nat.mod_lt i (by omega), fun i j hi hj hij => ?_,
      fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, fun hcon => ?_, (fun _ => rfl),
      fun hcon => ?_, fun hcon => ?_, ⟨0, rfl⟩,
      fun c => ?_, rfl⟩
    · rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact hholds 3 List.mem_cons_self
      · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · show (4096 : Nat) = 8 * h.pageWords
      rw [hpage]
    · have hi11 : i < 11 := by
        by_contra hcon
        rw [hcode11 i (by omega)] at hi
        cases hi
      have hj11 : j < 11 := by
        by_contra hcon
        rw [hcode11 j (by omega)] at hj
        cases hj
      show i % 2 ^ 32 < j % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32), Nat.mod_eq_of_lt (by omega : j < 2 ^ 32)]
      omega
    · obtain ⟨i, hi, hi5⟩ := hcon
      rw [hrowsS] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi10⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi15⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hi12⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> omega
    · obtain ⟨i, hi, hm⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> first | rfl | exact absurd hm (by omega)
    · obtain ⟨i, hi, hm⟩ := hcon
      have hi' : i ∈ ([7, 3, 18] : List Nat) := hrowsS ▸ hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi'
      rcases hi' with rfl | rfl | rfl <;> exact absurd hm (by omega)
    · constructor
      · intro hc
        cases hc
      · intro hcon
        obtain ⟨i, hi, hi0, -⟩ := hcon
        rw [hrowsS] at hi
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> omega
  refine ⟨hw, key (Session.pSessB_rowsOfS hE) (fun a ha => Session.sess_simage_code_none hf ht ha),
    rfl, rfl, rfl, rfl⟩

/-- The program list of the output-first pair. -/
def sessCPair : List String := [p_sessC, p_sessB]

/-- The traces of the output-first pair: `p_sessC`'s trace at `0`, `p_sessB`'s
    at `1`, empty outside. -/
def pairSTrace (hwC hwB : S.SHw) (k : Nat) : S.STrace :=
  if k = 0 then cTrace hwC else if k = 1 then bTrace hwB else []

/-- The deliveries of the ping-pong round: `p_sessC`'s send at step `5` to
    `p_sessB`'s input at step `4`, and `p_sessB`'s send at step `11` to
    `p_sessC`'s input at step `10`. -/
def pairDlv (k i : Nat) : Option Nat :=
  if k = 0 ∧ i = 5 then some 4 else if k = 1 ∧ i = 11 then some 10 else none

theorem pairDlv0_5 : pairDlv 0 5 = some 4 := rfl

theorem pairDlv1_11 : pairDlv 1 11 = some 10 := rfl

/-- A delivery out of `p_sessC` is only its send at step `5` to step `4`. -/
theorem pairDlv0_eq {i j : Nat} (hd : pairDlv 0 i = some j) : i = 5 ∧ j = 4 := by
  by_cases hi : i = 5
  · subst hi
    rw [pairDlv0_5] at hd
    injection hd with hj
    exact ⟨rfl, hj.symm⟩
  · have hn : pairDlv 0 i = none := by
      simp only [pairDlv, hi, reduceCtorEq, and_false, false_and, ↓reduceIte]
    rw [hn] at hd
    cases hd

/-- A delivery out of `p_sessB` is only its send at step `11` to step `10`. -/
theorem pairDlv1_eq {i j : Nat} (hd : pairDlv 1 i = some j) : i = 11 ∧ j = 10 := by
  by_cases hi : i = 11
  · subst hi
    rw [pairDlv1_11] at hd
    injection hd with hj
    exact ⟨rfl, hj.symm⟩
  · have hn : pairDlv 1 i = none := by
      simp only [pairDlv, hi, reduceCtorEq, and_false, false_and, ↓reduceIte]
    rw [hn] at hd
    cases hd

/-- No delivery out of a program outside the pair. -/
theorem pairDlv_of_ge {k i : Nat} (hk : 2 ≤ k) : pairDlv k i = none := by
  simp only [pairDlv, show ¬ (k = 0 ∧ i = 5) by omega,
    show ¬ (k = 1 ∧ i = 11) by omega, ↓reduceIte]

/-- The ping-pong traces are a system run on S over the one link. -/
theorem sessPair_sysRunS {M : CodeModel} {hwC hwB : S.SHw}
    (hbufC : hwC.bufLimit = some 0) (hbufB : hwB.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    S.SysRun (fun k => M.simage (sessCPair.getD k "")) (fun _ => S.genericOs)
      (fun k => if k = 0 then hwC else hwB) 2 [Session.sessSLink]
      (pairSTrace hwC hwB) pairDlv := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨⟨cS12 hwC, cS_run hbufC hfC htC⟩, cTrace_outsideKeeps⟩
    · exact ⟨⟨bS11 hwB, bS_run hbufB hfB htB⟩, bTrace_outsideKeeps⟩
  · intro k hk
    have hk0 : ¬ k = 0 := by omega
    have hk1 : ¬ k = 1 := by omega
    refine ⟨by simp only [pairSTrace, hk0, hk1, ↓reduceIte],
      fun i => pairDlv_of_ge (by omega)⟩
  · intro l hl e he
    rw [List.mem_singleton] at hl
    subst hl
    simp only [Session.sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro i j v hd hs
        obtain ⟨rfl, rfl⟩ := pairDlv0_eq hd
        obtain ⟨-, -, rfl⟩ := sendsOn_c hs
        exact ⟨0, recvsOn_b4, fun _ => rfl⟩
      · intro i i' j' v v' hii' hs hs' hd _
        obtain ⟨rfl, rfl⟩ := pairDlv0_eq hd
        obtain ⟨rfl, -, -⟩ := sendsOn_c hs
        exact absurd hii' (by omega)
      · intro j v hrec _ k ps _ _
        obtain ⟨rfl, -, rfl⟩ := recvsOn_b hrec
        exact ⟨5, pairDlv0_5, sendsOn_c5⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j v hd hs
        obtain ⟨rfl, rfl⟩ := pairDlv1_eq hd
        obtain ⟨-, -, rfl⟩ := sendsOn_b hs
        exact ⟨0, recvsOn_c10, fun _ => rfl⟩
      · intro i i' j' v v' hii' hs hs' hd _
        obtain ⟨rfl, rfl⟩ := pairDlv1_eq hd
        obtain ⟨rfl, -, -⟩ := sendsOn_b hs
        exact absurd hii' (by omega)
      · intro j v hrec _ k ps _ _
        obtain ⟨rfl, -, rfl⟩ := recvsOn_c hrec
        exact ⟨11, pairDlv1_11, sendsOn_b11⟩
  · refine ⟨fun k i => if k = 0 then (if i ≤ 5 then i else i + 12) else i + 6, ?_, ?_⟩
    · intro k i j hk hij hjlen
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
      · by_cases hi5 : i ≤ 5 <;> by_cases hj5 : j ≤ 5 <;>
          simp only [hi5, hj5, ↓reduceIte] <;> omega
      · simp only [show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte]
        omega
      · have hlen : (pairSTrace hwC hwB k).length = 0 := by
          simp only [pairSTrace, show ¬ k = 0 by omega, show ¬ k = 1 by omega,
            ↓reduceIte, List.length_nil]
        omega
    · intro l hl e he i j v hd hs
      rw [List.mem_singleton] at hl
      subst hl
      simp only [Session.sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · obtain ⟨rfl, rfl⟩ := pairDlv0_eq hd
        show (if (5 : Nat) ≤ 5 then 5 else 5 + 12) < 4 + 6
        rw [if_pos (by omega)]
        omega
      · obtain ⟨rfl, rfl⟩ := pairDlv1_eq hd
        show 11 + 6 < (if (10 : Nat) ≤ 5 then 10 else 10 + 12)
        rw [if_neg (by omega)]
        omega

/-- NV:144: a system run on S of the output-first pair `p_sessC`/`p_sessB`
    over the one link, with a delivered send, a thread of `p_sessB` not
    finished at the end, and no crash in either trace. -/
theorem k3m1_nv144 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate)
    (haC : M.accepts p_sessC = true) (haB : M.accepts p_sessB = true) :
    (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink)
      (trs : Nat → S.STrace) (dlv : Nat → Nat → Option Nat), w ≠ [] ∧
      (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
        S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
      S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧
      (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
      S.SysRun (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlv ∧
      ∃ l ∈ w, ∃ e ∈ l.ends, ∃ i j v, dlv e.1 i = some j ∧
        S.SendsOn (M.simage (ps.getD e.1 "")) (trs e.1) i e.2.1 v ∧
      ∃ kk tt th, S.AtEndS (fun k => M.simage (ps.getD k "")) oss hws trs kk tt th ∧
        th.done = false ∧
        ∀ k, k < ps.length → ∀ (i : Nat) (s : S.SState), (trs k)[i]? ≠ some (s, S.SEv.crash)) := by
  obtain ⟨hwC, hwOkC, hbufC, -, -, -⟩ := sessC_hwOkS_exists hE hfC htC
  obtain ⟨hwB, hwOkB, hbufB, -, -, -⟩ := sessB_hwOkS_exists hE hfB htB
  refine ⟨sessCPair, fun _ => S.genericOs, fun k => if k = 0 then hwC else hwB,
    [Session.sessSLink], pairSTrace hwC hwB, pairDlv, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.cons_ne_nil _ _
  · intro p hp
    simp only [sessCPair, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact haC
    · exact haB
  · intro k hk
    have hlen : sessCPair.length = 2 := rfl
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact ⟨hwOkC, sessC_osOk⟩
    · exact ⟨hwOkB, Session.sess_osOk.2⟩
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨by show (0 : Nat) < 1; omega, 0, 0, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessC).decl.session 0 =
        some (0, false, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessC_decl
    · show (M.simage p_sessB).decl.session 0 =
        some (0, true, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessB_decl
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨0, 0, false, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessC).decl.session 0 =
        some (0, false, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessC_decl
    · show (M.simage p_sessB).decl.session 0 =
        some (0, true, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessB_decl
  · exact sessPair_sysRunS hbufC hbufB hfC htC hfB htB
  · refine ⟨Session.sessSLink, List.mem_singleton_self _,
      (⟨0, 0, 1, 0⟩ : Nat × Nat × Nat × Nat), ?_, 5, 4, 0, pairDlv0_5, sendsOn_c5,
      1, 0, bT10 hwB, ⟨bS11 hwB, bS_run hbufB hfB htB,
      (bS_threads0 hwB).2.2.2.2.2.2.2.2.2.2.2⟩, (bT10_facts hwB).2.1, ?_⟩
    · exact List.mem_cons_self
    · intro k hk i s hi
      have hlen : sessCPair.length = 2 := rfl
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact cTrace_no_crash hwC i s hi
      · exact bTrace_no_crash hwB i s hi


end Gabbro.Core.Goal.M1.Session2
