module

public import Core.Trusted.Proofs.K3.M1.F1.FamA.ProbB
public import Core.Trusted.Proofs.K3.M1.F1.FamA.PairHistA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Secrecy over machine A for the F1 family (assignment K3-W1a): every trace has a
  secret-free mate with the same low observations, obtained by zeroing secret receipt
  payloads step by step (`PairA`); every extension of the trace has a secret-free mate
  extension, and every extension of the mate has a mate extension (by copying receipts,
  which the low observations cannot tell apart).  The probabilistic form pairs histories
  whose choices differ only in secret receipt payloads.
-/

/-- A state pairs with itself under any payload map. -/
theorem f1Pair_self {ψ : Msg → Msg} {decl : Decl} {K : Nat} {u : CSys}
    (hu : F1Inv decl K u) : F1Pair ψ decl K u u :=
  ⟨hu, hu, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩⟩

/-- The right trace of a paired trace is a trace. -/
theorem F1PairTrace.trace_right {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : Trace (CStep code decl h) v tr' := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ _ hs' _ _ _ ih => exact Trace.cons hs' ih

/-- The left trace of a paired trace is a trace. -/
theorem F1PairTrace.trace_left {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : Trace (CStep code decl h) u tr := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ hs _ _ _ _ ih => exact Trace.cons hs ih

theorem f1_noiseOf_fun {φ : Msg → Msg} (e : Option CEv) (w w' : CSys) :
    (fun p : Option CEv × CSys => match p.1 with
      | some (CEv.noise cell w) => some (CEv.noise cell w)
      | some (CEv.glitch c pc r v cap) => some (CEv.glitch c 0 r v cap)
      | some (CEv.spec c pc n cell w sc ds) => some (CEv.spec c 0 n 0 0 sc ds)
      | _ => none) (F1ZeroEvOpt φ e, w') =
    (fun p : Option CEv × CSys => match p.1 with
      | some (CEv.noise cell w) => some (CEv.noise cell w)
      | some (CEv.glitch c pc r v cap) => some (CEv.glitch c 0 r v cap)
      | some (CEv.spec c pc n cell w sc ds) => some (CEv.spec c 0 n 0 0 sc ds)
      | _ => none) (e, w) := by
  cases e with
  | none => rfl
  | some ev =>
    cases ev with
    | act c r vv d cell w rd => rfl
    | env r =>
      cases r <;> rfl
    | spec c pc n cell w sc ds => rfl
    | noise cell w => rfl
    | glitch c pc r vv cap => rfl

/-- The noise of paired traces agrees: zeroing changes no transient, noise or glitch
    label, and receipts are not noise. -/
theorem f1_noiseOf_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : noiseOf tr' = noiseOf tr := by
  induction hp with
  | nil => rfl
  | cons _ _ _ he _ _ ih =>
    rcases he with rfl
    simp only [noiseOf, List.filterMap_cons]
    simp only [noiseOf] at ih
    rw [ih]
    congr 1
    exact f1_noiseOf_fun _
      ⟨State.empty (fun _ => 0) none, fun _ => Ctl.init code 0, fun _ => 0, []⟩
      ⟨State.empty (fun _ => 0) none, fun _ => Ctl.init code 0, fun _ => 0, []⟩

/-- The shared timing cells seen along paired traces agree. -/
theorem f1_sharedSeen_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : sharedSeen h tr' = sharedSeen h tr := by
  have hmap : tr'.map (fun p => (sharedView h p.2, h.wall p.2.wallTimeline)) =
      tr.map (fun p => (sharedView h p.2, h.wall p.2.wallTimeline)) := by
    induction hp with
    | nil => rfl
    | cons _ _ _ _ hp' _ ih =>
      simp only [CSys.wallTimeline] at ih
      simp only [List.map_cons, ih, CSys.wallTimeline, hp'.2.2.2.2.1]
      congr 1
      apply Prod.ext
      · funext cell
        simp only [sharedView, hp'.2.2.2.1]
      · rfl
  simp only [sharedSeen, hmap]

/-- Paired traces stay paired under taking prefixes. -/
theorem F1PairTrace.take {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') (j : Nat) :
    F1PairTrace ψ φ code decl h K u v (tr.take j) (tr'.take j) := by
  induction hp generalizing j with
  | nil hp0 =>
    cases j with
    | zero => exact F1PairTrace.nil hp0
    | succ j => exact F1PairTrace.nil hp0
  | cons hp0 hs hs' he hp' _ ih =>
    cases j with
    | zero => exact F1PairTrace.nil hp0
    | succ j => exact F1PairTrace.cons hp0 hs hs' he hp' (ih j)

/-- Map congruence on a list. -/
theorem f1_map_congr {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The enabled changes along paired traces agree. -/
theorem f1_enabledChanges_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') (ℓ : Nat) :
    enabledChanges code decl h u ℓ tr = enabledChanges code decl h v ℓ tr' := by
  have hseen : enabledSeen code decl h u ℓ tr = enabledSeen code decl h v ℓ tr' := by
    simp only [enabledSeen, F1PairTrace.length_eq hp]
    apply f1_map_congr
    intro j _
    have hpair : F1Pair ψ decl K (lastState u (tr.take j)) (lastState v (tr'.take j)) := by
      rw [f1_lastState_endState, f1_lastState_endState]
      exact F1PairTrace.end_pair (hp.take j)
    refine Prod.ext ?_ ?_
    · funext c
      apply propext
      constructor
      · intro h1
        exact (f1_enabled_iff_zero hF hc hpair.2.1).mpr ((f1_enabled_iff_zero hF hc hpair.1).mp h1)
      · intro h1
        exact (f1_enabled_iff_zero hF hc hpair.1).mpr ((f1_enabled_iff_zero hF hc hpair.2.1).mp h1)
    · simp only [obsTimeA, CSys.wallTimeline, hpair.2.2.2.2.1]
  simp only [enabledChanges, hseen]

/-- Every emitted step of a paired trace is allowed. -/
theorem F1PairTrace.emitted_allowed {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls Ch : Nat}
    (hF : F1Facts code decl K Ls Ch) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    ∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls Ch st := by
  induction hp with
  | nil =>
    intro st hst
    cases hst
  | cons hp0 hs _ _ _ _ ih =>
    intro st hst
    simp only [emitted, List.map_cons, List.flatMap_cons, List.mem_append] at hst
    rcases hst with hst | hst
    · exact f1_allowed_emit (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1 st hst
    · exact ih st hst

/-- Mapping a step by a payload map that keeps questions, labels and word payloads keeps
    it allowed. -/
theorem f1_allowed_zeroStep {φ : Msg → Msg} {Ls Ch : Nat} {decl : Decl}
    (hφlabel : ∀ m, (φ m).label = m.label) (hφqid : ∀ m, (φ m).qid = m.qid)
    (hφpay : ∀ m, m.payload < 2 ^ 64 → (φ m).payload < 2 ^ 64)
    {r : Step} (hr : F1Allowed decl Ls Ch r) : F1Allowed decl Ls Ch (f1ZeroStep φ r) := by
  rcases hr with hNF | ⟨l, vv, rfl, hv⟩
  · rcases hNF with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl ⟨d, rd, rfl⟩))
    · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
    · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ m, rfl, ?_, hφpay m hp⟩))))
      rw [hφlabel, hφqid]
      exact hl
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨cell, w, rfl⟩)))))))
  · exact Or.inr ⟨l, vv, rfl, hv⟩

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
  have hcong : ∀ (l : List Nat) (f g : Nat → Option ((Ctx × Nat × Nat × Nat) × (Bool × Nat))),
      (∀ k ∈ l, f k = g k) → l.filterMap f = l.filterMap g := by
    intro l f g hh
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons, hh a (by simp), ih (fun x hx => hh x (List.mem_cons_of_mem _ hx))]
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
      · rfl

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
    intro i a b ha hb _
    rw [← hEq] at hb
    exact congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))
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
      intro i a b ha hb _
      rw [← hEq] at hb
      exact congrArg Prod.snd (Option.some.inj (ha.symm.trans hb))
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




/-- The low observations of probabilistically paired histories agree. -/
theorem f1_pairHistProb_lowObs {M : CodeModel} {p : String} {K Ls Ch ℓ : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls Ch)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hc : h.cpuFaults = false)
    {tr tr' : List Choice}
    (hp : F1PairHistProb (M.code p) (M.decl p) h K ℓ (M.init p) (M.init p) tr tr') :
    M.lowObs p h ℓ tr = M.lowObs p h ℓ tr' := by
  have hcorrEvList : F1ProbEvCorrList ℓ
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))
      (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) :=
    f1_readRun_corrProbHist hF hc hp (M.start p) (M.start p) [] [] F1ProbEvCorrList.nil
  have hpo : ∀ i, ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).bind Ev.tickOf =
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).bind Ev.tickOf ∧
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).any Ev.hasTick =
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).any Ev.hasTick ∧
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).elim 0 Ev.ctx =
      ((Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) (M.initDom p) (durableOfText p)).event i).elim 0 Ev.ctx := by
    intro i
    by_cases hi : i < (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))).length
    · have ha : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]? =
          some (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i] :=
        List.getElem?_eq_getElem hi
      obtain ⟨a', ha', hcorr⟩ := F1ProbEvCorrList.getElem_corr hcorrEvList i ha
      refine ⟨?_, ?_, ?_⟩
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).bind Ev.tickOf =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).bind Ev.tickOf
        rw [ha, ha']
        exact f1ProbEvCorr_tickOf hcorr
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).any Ev.hasTick =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).any Ev.hasTick
        rw [ha, ha']
        exact f1ProbEvCorr_hasTick hcorr
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).elim 0 Ev.ctx =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).elim 0 Ev.ctx
        rw [ha, ha']
        exact f1ProbEvCorr_ctx hcorr
    · have hlen : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst))).length =
          (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))).length :=
        F1ProbEvCorrList.length_eq hcorrEvList
      have hnone : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      have hnone' : (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]? = none :=
        List.getElem?_eq_none_iff.mpr (by omega)
      refine ⟨?_, ?_, ?_⟩
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).bind Ev.tickOf =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).bind Ev.tickOf
        rw [hnone, hnone']
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).any Ev.hasTick =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).any Ev.hasTick
        rw [hnone, hnone']
      · show ((AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]?).elim 0 Ev.ctx =
          ((AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]?).elim 0 Ev.ctx
        rw [hnone, hnone']
  have hallow := hp.emitted_allowed hF hc
  have hformx : ∀ i a, (M.readOf p tr).event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hi
    exact f1_readRun_form hallow.1 _ _ (fun ev hev => by cases hev) hmem
  have hxev : ∀ i, i < (M.readOf p tr).size →
      ∃ a, (M.readOf p tr).event i = some a := by
    intro i hi
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hyev : ∀ i, i < (M.readOf p tr').size →
      ∃ a, (M.readOf p tr').event i = some a := by
    intro i hi
    exact ⟨_, List.getElem?_eq_getElem hi⟩
  have hcorrEv : ∀ (i : Nat) {a a' : Ev}, (M.readOf p tr).event i = some a →
      (M.readOf p tr').event i = some a' → F1ProbEvCorr ℓ a a' := by
    intro i a a' ha ha'
    have ha2 : (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))[i]? = some a := ha
    obtain ⟨b, hb, hcorr⟩ := F1ProbEvCorrList.getElem_corr hcorrEvList i ha2
    have ha3 : (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)))[i]? = some a' := ha'
    rw [hb] at ha3
    simp only [Option.some.injEq] at ha3
    subst ha3
    exact hcorr
  have hobs := f1_obs_corrProb (F1ProbEvCorrList.length_eq hcorrEvList)
    (fun i => (hpo i).1) (fun i => (hpo i).2.1) (fun i => (hpo i).2.2) hxev hyev hformx
    hcorrEv h (M.decl p).outside h.confined (M.decl p).clearance (M.decl p).release
    (M.decl p).level h.isolated
  have hshared : sharedSeen h tr' = sharedSeen h tr := f1_sharedSeen_corrProbHist hp
  have henabled : enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr =
      enabledChanges (M.code p) (M.decl p) h (M.init p) ℓ tr' :=
    f1_enabledChanges_corrProbHist hF hc hp
  simp only [CodeModel.lowObs]
  exact Prod.ext hobs.1 (Prod.ext hshared.symm (Prod.ext henabled hobs.2))

open Classical in
theorem f1_view_of_incourse {decl : Decl} : ∀ {n : Nat} {x : Execution} {evsy : List Ev} {isy : List Nat}
    (hpwy : isy.Pairwise (· < ·))
    (hmemy : ∀ i, i ∈ isy ↔ x.InCourse decl.outside 0 n i)
    (hxev : ∀ i e, x.event i = some e → e ∈ evsy)
    (hnoendy : ∀ e ∈ evsy, ∀ c, e ≠ .endCtx c),
    x.InputViewIn decl.outside 0 n
      (isy.map (fun i => if x.InputAt decl.outside i then
        (x.event i).map Ev.untimed else none)) := by
  intro n x evsy isy hpwy hmemy hxev hnoendy
  refine ⟨isy, hpwy, ?_, rfl⟩
  intro i
  constructor
  · intro hi
    have h1 := (hmemy i).mp hi
    exact ⟨h1.1, Or.inl h1⟩
  · intro hi
    obtain ⟨h1, h2 | h2⟩ := hi
    · exact (hmemy i).mpr h2
    · exact (hmemy i).mpr ⟨h1, fun j _ _ hje => by
        have hmem2 : Ev.endCtx 0 ∈ evsy := hxev j _ hje
        exact hnoendy _ hmem2 0 rfl⟩
theorem f1_es_of_map : ∀ {evsy : List Ev} {isy : List Nat} {esy : List Ev},
    isy.map (fun i => (evsy[i]?).map Ev.untimed) = esy.map some →
    esy = isy.map (fun i => ((evsy[i]?).map Ev.untimed).getD .crash) := by
  intro evsy isy esy hmap
  have h2 : isy.map (fun i => ((evsy[i]?).map Ev.untimed).getD .crash) =
      (isy.map (fun i => (evsy[i]?).map Ev.untimed)).map (fun o => o.getD .crash) := by
    rw [List.map_map]
    rfl
  rw [h2, hmap]
  simp only [List.map_map, Function.comp_def, Option.getD_some, List.map_id']
end Gabbro.Core.Goal.M1.FamA
