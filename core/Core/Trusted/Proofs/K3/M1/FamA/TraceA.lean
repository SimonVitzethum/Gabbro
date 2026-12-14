module

public import Core.Trusted.Proofs.K3.M1.FamA.PairA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Paired traces over machine A for the F1 family (assignment K3-W1a): a trace and its
  mate under a payload map `φ`, transformed step by step by `PairA`, with the emitted
  steps and the read events corresponding exactly (receipt payloads mapped by `φ`,
  everything else literal).
-/

/-- A trace and its mate: paired states at every step, steps of machine A on both sides,
    and every event in the mate trace the `φ`-image of the original event. -/
inductive F1PairTrace (ψ φ : Msg → Msg) (code : Code) (decl : Decl) (h : Hw) (K : Nat)
    (u v : CSys) : List (Option CEv × CSys) → List (Option CEv × CSys) → Prop where
  | nil (hp : F1Pair ψ decl K u v) : F1PairTrace ψ φ code decl h K u v [] []
  | cons {e e' : Option CEv} {w w' : CSys} {tr tr' : List (Option CEv × CSys)}
      (hp : F1Pair ψ decl K u v)
      (hs : CStep code decl h u e w) (hs' : CStep code decl h v e' w')
      (he : e' = F1ZeroEvOpt φ e) (hp' : F1Pair ψ decl K w w')
      (ht : F1PairTrace ψ φ code decl h K w w' tr tr') :
      F1PairTrace ψ φ code decl h K u v ((e, w) :: tr) ((e', w') :: tr')

/-- The end state of a trace from its start. -/
def F1EndState : CSys → List (Option CEv × CSys) → CSys
  | u, [] => u
  | _, (_e, w) :: tr => F1EndState w tr

/-- Paired traces have the same length. -/
theorem F1PairTrace.length_eq {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') : tr.length = tr'.length := by
  induction hp with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

/-- The end states of paired traces are paired. -/
theorem F1PairTrace.end_pair {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    F1Pair ψ decl K (F1EndState u tr) (F1EndState v tr') := by
  induction hp with
  | nil hp => exact hp
  | cons _ _ _ _ _ _ ih => exact ih

/-- Appending traces at the end state. -/
theorem f1_trace_append {step : CSys → Option CEv → CSys → Prop} :
    ∀ {u : CSys} {tr : List (Option CEv × CSys)},
      Trace step u tr → ∀ {suf : List (Option CEv × CSys)},
        Trace step (F1EndState u tr) suf → Trace step u (tr ++ suf) := by
  intro u tr htr
  induction htr with
  | nil s => intro suf hsuf; exact hsuf
  | cons hstep _ ih =>
    intro suf hsuf
    exact Trace.cons hstep (ih hsuf)

/-- Every trace transforms to a mate trace. -/
theorem f1_trace_transform {code : Code} {decl : Decl} {K Ls : Nat} {ψ φ : Msg → Msg}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false) (hf : h.faults = false)
    (hψφ : ∀ m, ψ (φ m) = ψ m) (hφlabel : ∀ m, (φ m).label = m.label)
    (hφqid : ∀ m, (φ m).qid = m.qid)
    (hφpay : ∀ m, m.payload < 2 ^ 64 → (φ m).payload < 2 ^ 64) :
    ∀ {u v : CSys}, F1Pair ψ decl K u v → ∀ {tr : List (Option CEv × CSys)},
      Trace (CStep code decl h) u tr →
      ∃ tr', F1PairTrace ψ φ code decl h K u v tr tr' := by
  intro u v hpair tr htr
  induction htr generalizing v with
  | nil s => exact ⟨[], F1PairTrace.nil hpair⟩
  | cons hstep htr ih =>
    obtain ⟨e', w', hstep', hpair', he⟩ :=
      f1_step_transform hF hc hf hψφ hφlabel hφqid hφpay hpair hstep
    obtain ⟨tr', ht⟩ := ih hpair'
    exact ⟨(_, _) :: tr', F1PairTrace.cons hpair hstep hstep' he hpair' ht⟩

/-- A paired extension extends the mate. -/
theorem F1PairTrace.prefix {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    ∀ {suf tr2 : List (Option CEv × CSys)},
      F1PairTrace ψ φ code decl h K u v (tr ++ suf) tr2 →
      ∃ suf2, tr' ++ suf2 = tr2 := by
  induction hp with
  | nil =>
    intro suf tr2 _
    exact ⟨tr2, rfl⟩
  | cons _ _ _ _ _ _ ih =>
    intro suf tr2 h2
    cases h2 with
    | cons _ _ _ _ _ ht2 =>
      obtain ⟨suf2, hsuf2⟩ := ih ht2
      exact ⟨(_, _) :: suf2, by simp only [List.cons_append, hsuf2]⟩

/-- A step with its receipt payload mapped by `φ`; the identity elsewhere. -/
def f1ZeroStep (φ : Msg → Msg) : Step → Step
  | .recv c m => .recv c (φ m)
  | r => r

/-- Mapping a step by `φ` corresponds to the step. -/
theorem f1StepCorr_zeroStep {φ : Msg → Msg} (r : Step) : F1StepCorr φ r (f1ZeroStep φ r) := by
  cases r with
  | recv c m => exact Or.inl ⟨c, m, rfl, rfl⟩
  | _ => exact Or.inr ⟨rfl, fun c m h => by cases h⟩

/-- The emitted steps of a classified event and of its image correspond by the map. -/
theorem f1_emit_corr_elem {code : Code} {decl : Decl} {K Ls : Nat} {φ : Msg → Msg}
    {h : Hw} {u : CSys} {e : Option CEv}
    (he : @F1EvForm decl K Ls h u e) :
    CEv.emit (F1ZeroEvOpt φ e) = (CEv.emit e).map (f1ZeroStep φ) := by
  rcases he with (⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨m, rfl, -, -⟩ | rfl |
    ⟨l, rfl⟩ | ⟨l, v, rfl, -, -⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [F1ZeroEvOpt, F1ZeroEv, CEv.emit, f1ZeroStep, Option.map_some, Option.toList_some,
      Option.toList_none, List.map_append, List.map_cons, List.map_nil, List.append_nil]

