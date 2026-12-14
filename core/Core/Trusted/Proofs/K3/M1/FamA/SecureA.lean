module

public import Core.Trusted.Proofs.K3.M1.FamA.ObsA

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

/-- The noise of paired traces agrees: zeroing changes no transient, noise or glitch
    label, and receipts are not noise. -/
theorem f1_noiseOf_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : noiseOf tr' = noiseOf tr := by
  induction hp with
  | nil => rfl
  | cons _ _ _ he _ _ ih =>
    next e1 e1' w1 w1' tr1 tr1' =>
    simp only [noiseOf, List.filterMap_cons, he, ih]
    cases e1 with
    | none => rfl
    | some ev =>
      cases ev with
      | act c r vv d cell w rd => rfl
      | env r =>
        cases r <;> rfl
      | spec c pc n cell w sc ds => rfl
      | noise cell w => rfl
      | glitch c pc r vv cap => rfl

/-- The shared timing cells seen along paired traces agree. -/
theorem f1_sharedSeen_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : sharedSeen h tr' = sharedSeen h tr := by
  have hmap : tr'.map (fun p => (sharedView h p.2, h.wall p.2.wallTimeline)) =
      tr.map (fun p => (sharedView h p.2, h.wall p.2.wallTimeline)) := by
    induction hp with
    | nil => rfl
    | cons hp0 _ _ _ _ _ ih =>
      simp only [List.map_cons, ih, sharedView, CSys.wallTimeline, hp0.2.2.2.1,
        hp0.2.2.2.2.1]
  simp only [sharedSeen, hmap]

/-- The last state of a history is its end state. -/
theorem f1_lastState_endState (u : CSys) :
    ∀ (tr : List (Option CEv × CSys)), lastState u tr = F1EndState u tr := by
  intro tr
  induction tr generalizing u with
  | nil => rfl
  | cons b tr ih =>
    cases tr with
    | nil => rfl
    | cons c tr =>
      have h1 : lastState u (b :: c :: tr) = lastState b.2 (c :: tr) := by
        simp only [lastState, List.getLast?_cons_cons]
        cases hgl : (c :: tr).getLast? with
        | none =>
          have hnil : (c :: tr) = [] := List.getLast?_eq_none_iff.mp hgl
          cases hnil
        | some x => simp only [hgl, Option.map_some, Option.getD_some]
      rw [h1, ih]
      rfl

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

/-- At an invariant state, context `0` alone is enabled. -/
theorem f1_enabled_iff_zero {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {s : CSys} (hs : F1Inv decl K s) {c : Ctx} :
    Enabled code decl h s c ↔ c = 0 := by
  constructor
  · intro hen
    obtain ⟨r, vv, d, cell, w, rd, t, hstep⟩ := hen
    obtain ⟨-, hev, -⟩ := cstep_f1_class hF.cases hF.entry hF.outside hc hs hstep
    rcases hev with ⟨d0, cell0, w0, he1, -⟩ | ⟨d0, cell0, w0, he1, -⟩ | ⟨m, he1, -, -⟩ | he1 |
      ⟨l, he1⟩ | ⟨l, v, he1, -, -⟩ | ⟨pc, n, cell, w, sc, ds, he1, -⟩ | ⟨cell, w, he1⟩
    · simp only [Option.some.injEq, CEv.act.injEq] at he1
      exact he1.1
    · simp only [Option.some.injEq, CEv.act.injEq] at he1
      exact he1.1
    · simp only [Option.some.injEq, reduceCtorEq] at he1
    · simp only [Option.some.injEq, reduceCtorEq] at he1
    · simp only [Option.some.injEq, reduceCtorEq] at he1
    · simp only [Option.some.injEq, reduceCtorEq] at he1
    · simp only [Option.some.injEq, reduceCtorEq] at he1
    · simp only [Option.some.injEq, reduceCtorEq] at he1
  · intro hc0
    subst hc0
    exact f1_enabled_zero hF hc hs

/-- Map congruence on a list. -/
theorem f1_map_congr {α β : Type} {f g : α → β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- The enabled changes along paired traces agree. -/
theorem f1_enabledChanges_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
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
theorem F1PairTrace.emitted_allowed {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    ∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed decl Ls st := by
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
theorem f1_allowed_zeroStep {φ : Msg → Msg} {Ls : Nat} {decl : Decl}
    (hφlabel : ∀ m, (φ m).label = m.label) (hφqid : ∀ m, (φ m).qid = m.qid)
    (hφpay : ∀ m, m.payload < 2 ^ 64 → (φ m).payload < 2 ^ 64)
    {r : Step} (hr : F1Allowed decl Ls r) : F1Allowed decl Ls (f1ZeroStep φ r) := by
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
theorem f1_pairTrace_lowObs {M : CodeModel} {p : String} {K Ls : Nat} {ψ φ : Msg → Msg}
    {ℓ : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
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
  have hallow : ∀ st ∈ emitted CEv.emit (tr.map Prod.fst), F1Allowed (M.decl p) Ls st :=
    hp.emitted_allowed hF hc
  have hformx : ∀ i a, (M.readOf p tr).event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)) :=
      List.mem_of_getElem? hi
    exact f1_readRun_form hallow _ _ (fun ev hev => by cases hev) hmem
  have hallow' : ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed (M.decl p) Ls st := by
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

/-- A paired trace's right part prefixes a paired extension's left part, across payload
    maps. -/
theorem F1PairTrace.prefix_left {ψ φ1 φ2 : Msg → Msg} {code : Code} {decl : Decl} {h : Hw}
    {K : Nat} {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (h1 : F1PairTrace ψ φ1 code decl h K u v tr tr') :
    ∀ {z suf : List (Option CEv × CSys)},
      F1PairTrace ψ φ2 code decl h K u v z (tr' ++ suf) → ∃ suf2, tr ++ suf2 = z := by
  induction h1 with
  | nil =>
    intro z suf _
    exact ⟨z, rfl⟩
  | cons _ _ _ _ _ _ ih =>
    intro z suf h2
    cases h2 with
    | cons _ _ _ _ _ ht2 =>
      obtain ⟨suf2, hsuf2⟩ := ih ht2
      exact ⟨suf2, by simp only [List.cons_append, hsuf2]⟩

/-- The identity payload map composed with zeroing is zeroing. -/
theorem f1_zeroMsg_idem (ℓ : Nat) (m : Msg) :
    F1ZeroMsg ℓ (F1ZeroMsg ℓ m) = F1ZeroMsg ℓ m := by
  by_cases hfl : Flows m.label ℓ
  · have h1 : F1ZeroMsg ℓ m = m := by simp only [F1ZeroMsg, if_pos hfl]
    rw [h1]
  · have h1 : F1ZeroMsg ℓ m = { m with payload := 0 } := by
      simp only [F1ZeroMsg, if_neg hfl]
    rw [h1]
    have hfl2 : ¬ Flows ({ m with payload := 0 }).label ℓ := hfl
    simp only [F1ZeroMsg, if_neg hfl2]

/-- Secrecy over A for an F1 program: every trace has a secret-free mate with the same
    low observations, and both extension directions match. -/
theorem f1_secureA {M : CodeModel} {p : String} {K Ls : Nat}
    (hF : F1Facts (M.code p) (M.decl p) K Ls)
    (hdom : ∀ c, domainsOfText p c = 0) (hdur : durableOfText p = none)
    {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) (ℓ : Nat) :
    M.SecureA p h ℓ := by
  have hpair0 : F1Pair (F1ZeroMsg ℓ) (M.decl p) K (M.init p) (M.init p) :=
    f1Pair_self (f1Inv_init hF.entry hdom hdur)
  have hsec_of : ∀ {tr tr' : List (Option CEv × CSys)},
      F1PairTrace (F1ZeroMsg ℓ) (F1ZeroMsg ℓ) (M.code p) (M.decl p) h K (M.init p) (M.init p)
        tr tr' →
      (M.readOf p tr').SecretsZero (M.decl p).outside ℓ := by
    intro tr tr' hp'
    have hcorrEvList : F1EvCorrList (F1ZeroMsg ℓ)
        (AB.readRun (M.start p) [] (emitted CEv.emit (tr.map Prod.fst)))
        (AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst))) :=
      f1_readRun_corr hF hc f1ZeroMsg_label f1ZeroMsg_qid f1ZeroMsg_payload_lt hp'
        (M.start p) (M.start p) [] [] F1EvCorrList.nil
    have hallow' : ∀ st ∈ emitted CEv.emit (tr'.map Prod.fst), F1Allowed (M.decl p) Ls st := by
      intro st hst
      have heq := f1_emitted_corr hF hc hp'
      rw [heq] at hst
      simp only [List.mem_map] at hst
      obtain ⟨s, hs, rfl⟩ := hst
      exact f1_allowed_zeroStep f1ZeroMsg_label f1ZeroMsg_qid f1ZeroMsg_payload_lt
        (hp'.emitted_allowed hF hc s hs)
    refine f1_secretsZero_corr hcorrEvList ?_ _
    intro i hh e aa d hev
    have hmem : (.access hh e aa d) ∈ AB.readRun (M.start p) [] (emitted CEv.emit (tr'.map Prod.fst)) :=
      List.mem_of_getElem? hev
    exact f1EvForm2_ne_access (f1_readRun_form hallow' _ _ (fun ev hev2 => by cases hev2) hmem)
      rfl
  intro tr htr
  obtain ⟨tr', hp'⟩ := f1_trace_transform hF hc hf (f1_zeroMsg_idem ℓ) f1ZeroMsg_label
    f1ZeroMsg_qid f1ZeroMsg_payload_lt hpair0 htr
  have hObs := f1_pairTrace_lowObs hF hdom hdur hc (ℓ := ℓ) (ψ := F1ZeroMsg ℓ)
    (φ := F1ZeroMsg ℓ) (fun m hm => by simp only [F1ZeroMsg, if_pos hm]) f1ZeroMsg_label
    f1ZeroMsg_qid f1ZeroMsg_payload_lt hp'
  refine ⟨tr', hp'.trace_right, hsec_of hp', hObs.2.2.2.symm, f1_noiseOf_corr hp', hObs.1.symm,
    f1_sharedSeen_corr hp', hObs.2.2.1.symm, ?_, ?_⟩
  · intro z hz hzext
    obtain ⟨suf, rfl⟩ := hzext
    obtain ⟨z', hpz⟩ := f1_trace_transform hF hc hf (f1_zeroMsg_idem ℓ) f1ZeroMsg_label
      f1ZeroMsg_qid f1ZeroMsg_payload_lt hpair0 hz
    obtain ⟨suf2, hsuf2⟩ := hp'.prefix hpz
    have hObsz := f1_pairTrace_lowObs hF hdom hdur hc (ℓ := ℓ) (ψ := F1ZeroMsg ℓ)
      (φ := F1ZeroMsg ℓ) (fun m hm => by simp only [F1ZeroMsg, if_pos hm]) f1ZeroMsg_label
      f1ZeroMsg_qid f1ZeroMsg_payload_lt hpz
    exact ⟨z', hpz.trace_right, ⟨suf2, hsuf2⟩, hsec_of hpz, hObsz.2.2.2.symm,
      f1_noiseOf_corr hpz, hObsz.1.symm, f1_sharedSeen_corr hpz, hObsz.2.2.1.symm⟩
  · intro z' hz' hz'ext
    obtain ⟨suf', rfl⟩ := hz'ext
    obtain ⟨z, hpz⟩ := f1_trace_transform hF hc hf (ψ := F1ZeroMsg ℓ) (φ := fun m => m)
      (fun m => rfl) (fun m => rfl) (fun m => rfl) (fun m hp => hp) hpair0 hz'
    obtain ⟨suf2, hsuf2⟩ := hp'.prefix_left hpz
    have hObsz := f1_pairTrace_lowObs hF hdom hdur hc (ℓ := ℓ) (ψ := F1ZeroMsg ℓ)
      (φ := fun m => m) (fun m _ => rfl) (fun m => rfl) (fun m => rfl)
      (fun m hp => hp) hpz
    exact ⟨z, hpz.trace_left, ⟨suf2, hsuf2⟩, hObsz.2.2.2.symm, f1_noiseOf_corr hpz,
      hObsz.1.symm, f1_sharedSeen_corr hpz, hObsz.2.2.1.symm⟩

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
