module

public import Core.Trusted.Proofs.K3.M1.F1.FamA2.SecureAPair
public import Core.Trusted.Proofs.Axiomatic.SecrecyRefutable

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The low observations of paired traces agree. -/
theorem f1_pairTrace_lowObs {M : CodeModel} {p : String} {K Ls Ch : Nat} {ψ φ : Msg → Msg}
    {ℓ : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false)
    (hφflows : ∀ m, Flows m.label ℓ → (φ m).payload = m.payload)
    (hφlabel : ∀ m, (φ m).label = m.label) (hφqid : ∀ m, (φ m).qid = m.qid)
    (hφpay : ∀ m, m.payload < 2 ^ 64 → (φ m).payload < 2 ^ 64)
    {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ (M.code p) (M.decl p) h K (M.init p) (M.init p) tr tr') :
    M.lowObs p h ℓ tr = M.lowObs p h ℓ tr' := by
  have hcorrEvList : F1EvCorrList φ
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) :=
    f1_readRun_corr hF hc hφlabel hφqid hφpay hp (M.start p) (M.start p) [] []
      F1EvCorrList.nil
  obtain ⟨hsize, htick, hhas, hctx, hcorrEv⟩ := f1_ofList_corr hcorrEvList
  have hallow : ∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed (M.decl p) Ls Ch st :=
    hp.emitted_allowed hF hc
  have hformx : ∀ i a, (M.readOf p tr).event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hi
    exact f1_readRun_form hallow _ _ (fun ev hev => by cases hev) hmem
  have hallow' : ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed (M.decl p) Ls Ch st := by
    intro st hst
    have heq := f1_emitted_corr hF hc hp
    rw [heq] at hst
    simp only [List.mem_map] at hst
    obtain ⟨s, hs, rfl⟩ := hst
    exact f1_allowed_zeroStep hφlabel hφqid hφpay (hallow s hs)
  have hformy : ∀ i a, (M.readOf p tr').event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)) :=
      List.mem_of_getElem? hi
    exact f1_readRun_form hallow' _ _ (fun ev hev => by cases hev) hmem
  have hxev : ∀ i, i < (M.readOf p tr).size →
      ∃ a, (M.readOf p tr).event i = some a := by
    intro i hi
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hyev : ∀ i, i < (M.readOf p tr').size →
      ∃ a, (M.readOf p tr').event i = some a := by
    intro i hi
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hobs := f1_obs_corr hφflows hφqid hφlabel hsize htick hhas hctx hxev hyev hformx
    hformy hcorrEv h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated
  have hshared : sharedSeen h tr' = sharedSeen h tr := f1_sharedSeen_corr hp
  have henabled : enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr =
      enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr' :=
    f1_enabledChanges_corr hF hc hp ℓ
  simp only [CodeModel.lowObs]
  exact Prod.ext hobs.1 (Prod.ext hshared.symm (Prod.ext henabled hobs.2))

/-- Zeroing twice is zeroing. -/
theorem f1_zeroMsg_idem (ℓ : Nat) (m : Msg) :
    F1ZeroMsg ℓ (F1ZeroMsg ℓ m) = F1ZeroMsg ℓ m := by
  by_cases hfl : Flows m.label ℓ
  · have h1 : F1ZeroMsg ℓ m = m := by simp only [F1ZeroMsg, if_pos hfl]
    calc F1ZeroMsg ℓ (F1ZeroMsg ℓ m) = F1ZeroMsg ℓ m := by rw [h1]; exact h1
    _ = F1ZeroMsg ℓ m := rfl
  · have h1 : F1ZeroMsg ℓ m = { m with payload := 0 } := by
      simp only [F1ZeroMsg, if_neg hfl]
    rw [h1]
    have hfl2 : ¬ Flows ({ m with payload := 0 }).label ℓ := hfl
    simp only [F1ZeroMsg, if_neg hfl2]

/-- Allocation requests are pinned by an event correspondence that only remaps receipts:
    non-receipt events are identical, so every allocation request and answer matches. -/
theorem allocRequests_eq_of_corr {x y : Execution} (hsize : x.size = y.size)
    (hcorr : ∀ (i : Nat) {a a' : Ev}, x.event i = some a → y.event i = some a' →
      (∃ c m m', a = .recv c (AB.toMessage m) ∧ a' = .recv c (AB.toMessage m')) ∨ a' = a)
    (hnone : ∀ i, x.event i = none → y.event i = none)
    (hnone' : ∀ i, y.event i = none → x.event i = none) :
    x.allocRequests = y.allocRequests := by
  unfold Execution.allocRequests
  rw [hsize]
  have hcong : ∀ (l : List Nat) (f g : Nat → Option ((Ctx × Nat × Nat × Nat × Nat × Nat × Bool × Nat × Nat × Nat) × Bool × Nat × Nat)),
      (∀ k ∈ l, f k = g k) → l.filterMap f = l.filterMap g := by
    intro l f g hh
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons, hh a (by simp), ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))]
  have hkey : ∀ (i : Nat) (c : Nat), x.allocOrd i c = y.allocOrd i c ∧
      x.shapeAt i = y.shapeAt i := by
    intro i
    induction i with
    | zero => intro c; exact ⟨rfl, rfl⟩
    | succ i ih =>
      intro c
      obtain ⟨hord, hshape⟩ := ih c
      refine ⟨?_, ?_⟩
      · rw [allocOrd_succ, allocOrd_succ, hord]
        cases hx : x.event i with
        | none => rw [hnone i hx]
        | some a =>
          cases hy : y.event i with
          | none => rw [hnone' i hy] at hx; cases hx
          | some a' =>
            rcases hcorr i hx hy with ⟨c0, m, m', rfl, rfl⟩ | rfl
            · rfl
            · rfl
      · cases hx : x.event i with
        | none =>
          simp only [Execution.shapeAt, hx, hnone i hx, hshape]
        | some a =>
          cases hy : y.event i with
          | none => rw [hnone' i hy] at hx; cases hx
          | some a' =>
            rcases hcorr i hx hy with ⟨c0, m, m', rfl, rfl⟩ | rfl
            · simp only [Execution.shapeAt, hx, hy, hshape]
            · simp only [Execution.shapeAt, hx, hy, hshape]
  apply hcong
  intro i _
  cases hx : x.event i with
  | none =>
    rw [hnone i hx]
  | some a =>
    cases hy : y.event i with
    | none =>
      rw [hnone' i hy] at hx
      cases hx
    | some a' =>
      rcases hcorr i hx hy with ⟨c, m, m', rfl, rfl⟩ | rfl
      · rfl
      · have h1 : ∀ c, x.allocOrd i c = y.allocOrd i c := fun c => (hkey i c).1
        have h2 : ∀ c, x.shapeAt i = y.shapeAt i := fun c => (hkey i c).2
        simp only [h1, h2]

/-- Secrecy over A for an F1 program: every trace has a secret-free mate with the same
    low observations, and both extension directions match. -/
theorem f1_secureA {M : CodeModel} {p : String} {K Ls Ch : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.SecureA p h ℓ := by
  have hpair0 : F1Pair (F1ZeroMsg ℓ) (M.decl p) K (M.init p) (M.init p) :=
    f1Pair_self (f1Inv_init hF.entry hdom hdur)
  have hsec_of : ∀ {tr tr' : List (Option CEv × CSys)},
      F1PairTrace (F1ZeroMsg ℓ) (F1ZeroMsg ℓ) (M.code p) (M.decl p) h K (M.init p) (M.init p)
        tr tr' →
      (M.readOf p tr').SecretsZero (M.decl p).outside (M.decl p).clearance ℓ := by
    intro tr tr' hp'
    have hcorrEvList : F1EvCorrList (F1ZeroMsg ℓ)
        (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))
        (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) :=
      f1_readRun_corr hF hc (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m)) (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hp'
        (M.start p) (M.start p) [] [] F1EvCorrList.nil
    have hallow' : ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed (M.decl p) Ls Ch st := by
      intro st hst
      have heq := f1_emitted_corr hF hc hp'
      rw [heq] at hst
      simp only [List.mem_map] at hst
      obtain ⟨s, hs, rfl⟩ := hst
      exact f1_allowed_zeroStep (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m)) (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp)
        (hp'.emitted_allowed hF hc s hs)
    refine f1_secretsZero_corr hcorrEvList ?_ (M.decl p).outside hF.outside _
    intro i hh e aa d hev
    have hmem : (.access hh e aa d) ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact f1EvForm2_ne_access (f1_readRun_form hallow' _ _ (fun ev hev2 => by cases hev2) hmem)
      rfl
  intro tr htr
  obtain ⟨tr', hp'⟩ := f1_trace_transform hF hc hf (ψ := F1ZeroMsg ℓ) (φ := F1ZeroMsg ℓ)
    (f1_zeroMsg_idem ℓ) (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m)) (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hpair0 htr
  have hObs := f1_pairTrace_lowObs hF hdom hdur hc (ℓ := ℓ) (ψ := F1ZeroMsg ℓ)
    (φ := F1ZeroMsg ℓ) (fun m hm => by simp only [F1ZeroMsg, if_pos hm]) (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m)) (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hp'
  have hSameOf : ∀ {ta tb : List (Option CEv × CSys)},
      F1PairTrace (F1ZeroMsg ℓ) (F1ZeroMsg ℓ) (M.code p) (M.decl p) h K (M.init p) (M.init p)
        ta tb →
      (M.readOf p tb).SameAllocatorChoices (M.readOf p ta) := by
    intro ta tb hp'
    have hlist : F1EvCorrList (F1ZeroMsg ℓ)
        (AB.readRun (M.start p) [] (emitted CEv.emit (ta.map Prod.fst)))
        (AB.readRun (M.start p) [] (emitted CEv.emit (tb.map Prod.fst))) :=
      f1_readRun_corr hF hc (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m))
        (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m))
        (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hp' (M.start p) (M.start p) [] []
        F1EvCorrList.nil
    obtain ⟨hsz, -, -, -, hcorrEv⟩ := f1_ofList_corr hlist
    have hEq : (M.readOf p ta).allocRequests = (M.readOf p tb).allocRequests :=
      allocRequests_eq_of_corr hsz (fun i {a a'} ha ha' => by
        rcases hcorrEv i ha ha' with ⟨c, m, rfl, rfl⟩ | ⟨rfl, -⟩
        · exact Or.inl ⟨c, m, F1ZeroMsg ℓ m, rfl, rfl⟩
        · exact Or.inr rfl)
        (fun i hi => List.getElem?_eq_none_iff.mpr (by
          have h1 := List.getElem?_eq_none_iff.mp hi
          have h2 := F1EvCorrList.length_eq hlist
          omega))
        (fun i hi => List.getElem?_eq_none_iff.mpr (by
          have h1 := List.getElem?_eq_none_iff.mp hi
          have h2 := F1EvCorrList.length_eq hlist
          omega))
    intro a b ha hb hreq
    rw [← hEq] at ha
    exact sameAlloc_refl _ a b ha hb hreq
  refine ⟨tr', hp'.trace_right, hsec_of hp', hSameOf hp',
    (congrArg (fun x => x.2.2.2) hObs).symm,
    f1_noiseOf_corr hp', (congrArg Prod.fst hObs).symm, f1_sharedSeen_corr hp',
    (congrArg (fun x => x.2.2.1) hObs).symm, ?_, ?_⟩
  · intro z hz hzext
    obtain ⟨suf, rfl⟩ := hzext
    have hsuftr : Trace (M.step p h) (F1EndState (M.init p) tr) suf :=
      f1_trace_suffix htr hz
    obtain ⟨suf'', hpsuf⟩ := f1_trace_transform hF hc hf (ψ := F1ZeroMsg ℓ)
      (φ := F1ZeroMsg ℓ) (f1_zeroMsg_idem ℓ) (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m))
      (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m))
      (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hp'.end_pair hsuftr
    have hpz := hp'.append hpsuf
    have hObsz := f1_pairTrace_lowObs hF hdom hdur hc (ℓ := ℓ) (ψ := F1ZeroMsg ℓ)
      (φ := F1ZeroMsg ℓ) (fun m hm => by simp only [F1ZeroMsg, if_pos hm])
      (fun m => f1ZeroMsg_label (ℓ := ℓ) (m := m)) (fun m => f1ZeroMsg_qid (ℓ := ℓ) (m := m))
      (fun m hp => f1ZeroMsg_payload_lt (ℓ := ℓ) (m := m) hp) hpz
    exact ⟨tr' ++ suf'', hpz.trace_right, ⟨suf'', rfl⟩, hsec_of hpz, hSameOf hpz,
      (congrArg (fun x => x.2.2.2) hObsz).symm, f1_noiseOf_corr hpz,
      (congrArg Prod.fst hObsz).symm, f1_sharedSeen_corr hpz,
      (congrArg (fun x => x.2.2.1) hObsz).symm⟩
  · intro z' hz' hz'ext
    obtain ⟨suf', rfl⟩ := hz'ext
    have hsuf'tr : Trace (M.step p h) (F1EndState (M.init p) tr') suf' :=
      f1_trace_suffix hp'.trace_right hz'
    obtain ⟨suf'', hpsuf⟩ := f1_trace_transform hF hc hf (ψ := F1ZeroMsg ℓ)
      (φ := fun m => m) (fun m => rfl) (fun m => rfl) (fun m => rfl) (fun m hp => hp)
      (f1Pair_symm hp'.end_pair) hsuf'tr
    have hpzProb : F1PairTraceProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p)
        (tr ++ suf'') (tr' ++ suf') :=
      (F1PairTraceProb.of_uniform_zeroMsg hF hc hp').append
        (F1PairTraceProb.symm hF hc (F1PairTraceProb.of_uniform_id hF hc hpsuf))
    have hObsZ := f1_pairTraceProb_lowObs hF hdom hdur hc hpzProb
    have hSameProb : (M.readOf p (tr' ++ suf')).SameAllocatorChoices (M.readOf p (tr ++ suf'')) := by
      have hlistP : F1ProbEvCorrList ℓ
          (AB.readRun (M.start p) [] (emitted CEv.emit ((tr ++ suf'').map Prod.fst)))
          (AB.readRun (M.start p) [] (emitted CEv.emit ((tr' ++ suf').map Prod.fst))) :=
        f1_readRun_corrProb hF hc hpzProb (M.start p) (M.start p) [] []
          F1ProbEvCorrList.nil
      have hEq : (M.readOf p (tr ++ suf'')).allocRequests =
          (M.readOf p (tr' ++ suf')).allocRequests :=
        allocRequests_eq_of_corr (F1ProbEvCorrList.length_eq hlistP) (fun i {a a'} ha ha' => by
          obtain ⟨a'', ha'', hc⟩ := F1ProbEvCorrList.getElem_corr hlistP i ha
          have haa : a'' = a' := Option.some.inj (ha''.symm.trans ha')
          subst haa
          rcases hc with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩
          · exact Or.inl ⟨c, m, mv, rfl, rfl⟩
          · exact Or.inr rfl)
          (fun i hi => List.getElem?_eq_none_iff.mpr (by
            have h1 := List.getElem?_eq_none_iff.mp hi
            have h2 := F1ProbEvCorrList.length_eq hlistP
            omega))
          (fun i hi => List.getElem?_eq_none_iff.mpr (by
            have h1 := List.getElem?_eq_none_iff.mp hi
            have h2 := F1ProbEvCorrList.length_eq hlistP
            omega))
      intro a b ha hb hreq
      rw [← hEq] at ha
      exact sameAlloc_refl _ a b ha hb hreq
    exact ⟨tr ++ suf'', hpzProb.trace_left, ⟨suf'', rfl⟩, hSameProb,
      (congrArg (fun x => x.2.2.2) hObsZ).symm, f1_noiseOf_corrProb hpzProb,
      (congrArg Prod.fst hObsZ).symm, f1_sharedSeen_corrProb hpzProb,
      (congrArg (fun x => x.2.2.1) hObsZ).symm⟩


/-- The SecureA leg for `p_det`. -/
theorem k3m1_p_det_secureA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_det h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA p_det h ℓ :=
  f1_secureA (f1Facts_mk hE pDet_devices pDet_instr pDet_entry pDet_declFacts.1)
    pDet_domains pDet_text.2.2.2.2 hf hc ℓ

/-- The SecureA leg for `p_fault`. -/
theorem k3m1_p_fault_secureA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_fault h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA p_fault h ℓ :=
  f1_secureA (f1Facts_mk hE pFault_devices pFault_instr pFault_entry pFault_declFacts.1)
    pFault_domains pFault_text.2.2.2.2 hf hc ℓ

/-- The SecureA leg for `p_share`. -/
theorem k3m1_p_share_secureA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_share h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA p_share h ℓ :=
  f1_secureA (f1Facts_mk hE pShare_devices pShare_instr pShare_entry pShare_declFacts.1)
    pShare_domains pShare_text.2.2.2.2 hf hc ℓ

/-- The SecureA leg for `p_secret`. -/
theorem k3m1_p_secret_secureA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_secret h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA p_secret h ℓ :=
  f1_secureA (f1Facts_mk hE pSecret_devices pSecret_instr pSecret_entry pSecret_declFacts.1)
    pSecret_domains pSecret_text.2.2.2.2 hf hc ℓ

/-- The SecureA leg for `p_blind`. -/
theorem k3m1_p_blind_secureA {M : CodeModel} (hE : ∀ q, M.elaborate q = elaborateText q)
    {h : Hw} (_hrows : M.rowsHold p_blind h) (hf : h.faults = false) (hc : h.cpuFaults = false)
    (ℓ : Nat) : M.SecureA p_blind h ℓ :=
  f1_secureA (f1Facts_mk hE pBlind_devices pBlind_instr pBlind_entry pBlind_declFacts.1)
    pBlind_domains pBlind_text.2.2.2.2 hf hc ℓ





end Gabbro.Core.Goal.M1.FamA
