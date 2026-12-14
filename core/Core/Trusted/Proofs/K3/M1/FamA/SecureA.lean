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
  | cons _ _ hs' _ _ ih => exact Trace.cons hs' ih

/-- The left trace of a paired trace is a trace. -/
theorem F1PairTrace.trace_left {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : Trace (CStep code decl h) u tr := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ hs _ _ _ ih => exact Trace.cons hs ih

/-- The noise of paired traces agrees: zeroing changes no transient, noise or glitch
    label, and receipts are not noise. -/
theorem f1_noiseOf_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : noiseOf tr' = noiseOf tr := by
  induction hp with
  | nil => rfl
  | cons _ _ _ he _ _ ih =>
    rename_i e1 e1' w1 w1' tr1 tr1'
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
      rename_i e1 e1' w1 w1' tr1 tr1'
      simp only [List.map_cons, ih]
      congr 1
      have h1 : sharedView h w1'.2 = sharedView h w1.2 := by
        funext cell
        simp only [sharedView, hp0.2.2.2.1]
      have h2 : h.wall w1'.2.wallTimeline = h.wall w1.2.wallTimeline := by
        congr 1
        simp only [CSys.wallTimeline, hp0.2.2.2.2.1]
      exact Prod.ext h1 h2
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
        exact (f1_enabled_iff_zero hF hc hpair.2).mpr ((f1_enabled_iff_zero hF hc hpair.1).mp h1)
      · intro h1
        exact (f1_enabled_iff_zero hF hc hpair.1).mpr ((f1_enabled_iff_zero hF hc hpair.2).mp h1)
    · simp only [obsTimeA, CSys.wallTimeline, hpair.2.2.2.2.1]
  simp only [enabledChanges, hseen]

/-- Every emitted step of a paired trace is allowed. -/
theorem F1PairTrace.emitted_allowed {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    ∀ st ∈ emitted CEv.emit tr, F1Allowed decl Ls st := by
  induction hp with
  | nil =>
    intro st hst
    cases hst
  | cons hp0 hs _ _ _ _ ih =>
    intro st hst
    simp only [emitted, List.flatMap_cons, List.mem_append] at hst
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
    · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ m, ?_, ?_⟩))))
      · rw [hφlabel, hφqid]
        exact hl
      · exact hφpay m hp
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
      (AB.readRun (M.start p) [] (emitted CEv.emit tr))
      (AB.readRun (M.start p) [] (emitted CEv.emit tr')) :=
    f1_readRun_corr hF hc hφlabel hφqid hφpay hp (M.start p) (M.start p) [] []
      F1EvCorrList.nil
  obtain ⟨hsize, htick, hhas, hctx, hcorrEv⟩ := f1_ofList_corr hcorrEvList
  have hallow : ∀ st ∈ emitted CEv.emit tr, F1Allowed (M.decl p) Ls st :=
    hp.emitted_allowed hF hc
  have hformx : ∀ i a, (M.readOf p tr).event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit tr) :=
      List.mem_of_getElem? hi
    exact f1_readRun_form hallow _ _ (fun ev hev => by cases hev) hmem
  have hallow' : ∀ st ∈ emitted CEv.emit tr', F1Allowed (M.decl p) Ls st := by
    intro st hst
    have heq := f1_emitted_corr hF hc hp
    rw [heq] at hst
    simp only [List.mem_map] at hst
    obtain ⟨s, hs, rfl⟩ := hst
    exact f1_allowed_zeroStep hφlabel hφqid hφpay (hallow s hs)
  have hformy : ∀ i a, (M.readOf p tr').event i = some a → F1EvForm2 a := by
    intro i a hi
    have hmem : a ∈ AB.readRun (M.start p) [] (emitted CEv.emit tr') :=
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

end Gabbro.Core.Goal.M1.FamA
