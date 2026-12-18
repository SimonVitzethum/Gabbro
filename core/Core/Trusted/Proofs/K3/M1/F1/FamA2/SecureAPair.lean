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

end Gabbro.Core.Goal.M1.FamA
