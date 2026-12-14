module

public import Core.Trusted.Proofs.K3.M1.FamA.ObsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Probabilistic pairing of traces over machine A for the F1 family (assignment K3-W1a):
  traces whose steps differ only in secret receipt payloads, with the same low
  observations.  This is the coupling behind probabilistic noninterference over A.
-/

/-- Two read events correspond for the probabilistic coupling when they are equal and not
    a receipt, or both receipts with the same context, question and label, the mate's
    payload equal whenever the label flows to `ℓ`, and a word payload. -/
def F1ProbEvCorr (ℓ : Nat) (ev ev' : Ev) : Prop :=
  (∃ c m mv, ev = .recv c (AB.toMessage m) ∧ ev' = .recv c (AB.toMessage mv) ∧
    mv.qid = m.qid ∧ mv.label = m.label ∧ (Flows m.label ℓ → mv.payload = m.payload) ∧
    mv.payload < 2 ^ 64) ∨
  (ev' = ev ∧ ∀ c (m : Msg), ev ≠ .recv c (AB.toMessage m))

/-- The optional-event version. -/
def F1ProbEvCorrOpt (ℓ : Nat) (e e' : Option CEv) : Prop :=
  (∃ c m mv, e = some (.env (.recv c m)) ∧ e' = some (.env (.recv c mv)) ∧
    mv.qid = m.qid ∧ mv.label = m.label ∧ (Flows m.label ℓ → mv.payload = m.payload) ∧
    mv.payload < 2 ^ 64) ∨
  (e' = e ∧ ∀ c (m : Msg), e ≠ some (.env (.recv c m)))

/-- Two reference steps correspond for the probabilistic coupling. -/
def F1ProbStepCorr (ℓ : Nat) (r r' : Step) : Prop :=
  (∃ c m mv, r = .recv c m ∧ r' = .recv c mv ∧ mv.qid = m.qid ∧ mv.label = m.label ∧
    (Flows m.label ℓ → mv.payload = m.payload) ∧ mv.payload < 2 ^ 64) ∨
  (∃ c pc n cell cell' w sc ds, r = .spec c pc n cell w sc ds ∧
    r' = .spec c pc n cell' w sc ds ∧ cell = cell') ∨
  (r' = r ∧ ∀ c (m : Msg), r ≠ .recv c m)

/-- A trace and its probabilistic mate. -/
inductive F1PairTraceProb (code : Code) (decl : Decl) (h : Hw) (K ℓ : Nat) :
    CSys → CSys → List (Option CEv × CSys) → List (Option CEv × CSys) → Prop where
  | nil {u v : CSys} (hp : F1Pair (F1ZeroMsg ℓ) decl K u v) :
      F1PairTraceProb code decl h K ℓ u v [] []
  | cons {u v : CSys} {e e' : Option CEv} {w w' : CSys} {tr tr' : List (Option CEv × CSys)}
      (hp : F1Pair (F1ZeroMsg ℓ) decl K u v)
      (hs : CStep code decl h u e w) (hs' : CStep code decl h v e' w')
      (he : F1ProbEvCorrOpt ℓ e e') (hp' : F1Pair (F1ZeroMsg ℓ) decl K w w')
      (ht : F1PairTraceProb code decl h K ℓ w w' tr tr') :
      F1PairTraceProb code decl h K ℓ u v ((e, w) :: tr) ((e', w') :: tr')

/-- The right trace of a probabilistically paired trace is a trace. -/
theorem F1PairTraceProb.trace_right {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : Trace (CStep code decl h) v tr' := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ _ hs' _ _ _ ih => exact Trace.cons hs' ih

/-- The left trace of a probabilistically paired trace is a trace. -/
theorem F1PairTraceProb.trace_left {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : Trace (CStep code decl h) u tr := by
  induction hp with
  | nil => exact Trace.nil _
  | cons _ hs _ _ _ _ ih => exact Trace.cons hs ih

/-- Appending probabilistically paired traces. -/
theorem F1PairTraceProb.append {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (h1 : F1PairTraceProb code decl h K ℓ u v tr tr') {suf suf' : List (Option CEv × CSys)}
    (h2 : F1PairTraceProb code decl h K ℓ (F1EndState u tr) (F1EndState v tr') suf suf') :
    F1PairTraceProb code decl h K ℓ u v (tr ++ suf) (tr' ++ suf') := by
  induction h1 with
  | nil => exact h2
  | cons hp hs hs' he hp' _ ih => exact F1PairTraceProb.cons hp hs hs' he hp' (ih h2)

/-- Probabilistic pairing of end states. -/
theorem F1PairTraceProb.end_pair {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') :
    F1Pair (F1ZeroMsg ℓ) decl K (F1EndState u tr) (F1EndState v tr') := by
  induction hp with
  | nil hp0 => exact hp0
  | cons _ _ _ _ _ _ ih => exact ih

/-- Probabilistically paired traces have the same length. -/
theorem F1PairTraceProb.length_eq {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') : tr.length = tr'.length := by
  induction hp with
  | nil => rfl
  | cons _ _ _ _ _ _ ih => simp only [List.length_cons, ih]

/-- Taking prefixes of probabilistically paired traces. -/
theorem F1PairTraceProb.take {code : Code} {decl : Decl} {h : Hw} {K ℓ : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTraceProb code decl h K ℓ u v tr tr') (j : Nat) :
    F1PairTraceProb code decl h K ℓ u v (tr.take j) (tr'.take j) := by
  induction hp generalizing j with
  | nil hp0 =>
    cases j with
    | zero => exact F1PairTraceProb.nil hp0
    | succ j => exact F1PairTraceProb.nil hp0
  | cons hp0 hs hs' he hp' _ ih =>
    cases j with
    | zero => exact F1PairTraceProb.nil hp0
    | succ j => exact F1PairTraceProb.cons hp0 hs hs' he hp' (ih j)

/-- Corresponding events have the same tick, presence and context. -/
theorem f1ProbEvCorr_tickOf {ℓ : Nat} {ev ev' : Ev} (h : F1ProbEvCorr ℓ ev ev') :
    Ev.tickOf ev = Ev.tickOf ev' := by
  rcases h with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem f1ProbEvCorr_hasTick {ℓ : Nat} {ev ev' : Ev} (h : F1ProbEvCorr ℓ ev ev') :
    Ev.hasTick ev = Ev.hasTick ev' := by
  rcases h with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩ <;> rfl

theorem f1ProbEvCorr_ctx {ℓ : Nat} {ev ev' : Ev} (h : F1ProbEvCorr ℓ ev ev') :
    Ev.ctx ev = Ev.ctx ev' := by
  rcases h with ⟨c, m, mv, rfl, rfl, -, -, -, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- Lists of probabilistically corresponding events. -/
inductive F1ProbEvCorrList (ℓ : Nat) : List Ev → List Ev → Prop where
  | nil : F1ProbEvCorrList ℓ [] []
  | cons {a a' : Ev} {l l' : List Ev} (h : F1ProbEvCorr ℓ a a') (t : F1ProbEvCorrList ℓ l l') :
      F1ProbEvCorrList ℓ (a :: l) (a' :: l')

/-- Correspondence appends. -/
theorem F1ProbEvCorrList.append {ℓ : Nat} {l1 l1' l2 l2' : List Ev}
    (h1 : F1ProbEvCorrList ℓ l1 l1') (h2 : F1ProbEvCorrList ℓ l2 l2') :
    F1ProbEvCorrList ℓ (l1 ++ l2) (l1' ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact F1ProbEvCorrList.cons h ih

/-- Corresponding event lists have the same length. -/
theorem F1ProbEvCorrList.length_eq {ℓ : Nat} {l l' : List Ev}
    (h : F1ProbEvCorrList ℓ l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Corresponding events at an index correspond. -/
theorem F1ProbEvCorrList.getElem_corr {ℓ : Nat} {l l' : List Ev}
    (h : F1ProbEvCorrList ℓ l l') :
    ∀ (i : Nat) {a : Ev}, l[i]? = some a → ∃ a', l'[i]? = some a' ∧ F1ProbEvCorr ℓ a a' := by
  induction h with
  | nil =>
    intro i a hi
    simp only [List.getElem?_nil] at hi
    cases hi
  | cons hhead _ ih =>
    intro i a hi
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨_, rfl, hhead⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact ih j hi
end Gabbro.Core.Goal.M1.FamA
