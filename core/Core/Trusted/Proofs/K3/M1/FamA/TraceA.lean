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
inductive F1PairTrace (ψ φ : Msg → Msg) (code : Code) (decl : Decl) (h : Hw) (K : Nat) :
    CSys → CSys → List (Option CEv × CSys) → List (Option CEv × CSys) → Prop where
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

/-- Appending paired traces at their end states. -/
theorem F1PairTrace.append {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {h : Hw} {K : Nat}
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (h1 : F1PairTrace ψ φ code decl h K u v tr tr') {suf suf' : List (Option CEv × CSys)}
    (h2 : F1PairTrace ψ φ code decl h K (F1EndState u tr) (F1EndState v tr') suf suf') :
    F1PairTrace ψ φ code decl h K u v (tr ++ suf) (tr' ++ suf') := by
  induction h1 with
  | nil => exact h2
  | cons hp hs hs' he hp' _ ih => exact F1PairTrace.cons hp hs hs' he hp' (ih h2)

/-- A trace of an appended trace from its end state. -/
theorem f1_trace_suffix {step : CSys → Option CEv → CSys → Prop} :
    ∀ {u : CSys} {tr : List (Option CEv × CSys)}, Trace step u tr →
      ∀ {suf : List (Option CEv × CSys)}, Trace step u (tr ++ suf) →
      Trace step (F1EndState u tr) suf := by
  intro u tr htr
  induction htr with
  | nil s =>
    intro suf h2
    exact h2
  | cons hstep _ ih =>
    intro suf h2
    cases h2 with
    | cons _ htr2 => exact ih htr2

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
/-- The emitted steps of a paired trace are the mapped emitted steps of the original. -/
theorem f1_emitted_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    emitted CEv.emit (tr'.map Prod.fst) = (emitted CEv.emit (tr.map Prod.fst)).map (f1ZeroStep φ) := by
  induction hp with
  | nil => rfl
  | cons hp0 hs _ he _ _ ih =>
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
    have hemit := f1_emit_corr_elem (code := code) (φ := φ) hform
    simp only [emitted, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [he, hemit, ih, List.map_append]

/-- Two read events correspond when the second is the first with a receipt payload mapped
    by `φ`, or they are equal and not a receipt. -/
def F1EvCorr (φ : Msg → Msg) (ev ev' : Ev) : Prop :=
  (∃ c m, ev = .recv c (AB.toMessage m) ∧ ev' = .recv c (AB.toMessage (φ m))) ∨
  (ev' = ev ∧ ∀ c (m : Msg), ev ≠ .recv c (AB.toMessage m))

/-- Reading a step and its mate (receipt payload mapped by `φ`) gives corresponding
    events: allowed steps read independently of the state and of the events read so far. -/
theorem f1_readStep_corr {φ : Msg → Msg} {Ls : Nat} {decl : Decl} {r r' : Step}
    (hr : F1Allowed decl Ls r) (hcorr : F1StepCorr φ r r') (σ σ' : State) (evs evs' : List Ev) :
    F1EvCorr φ (AB.readStep σ evs r) (AB.readStep σ' evs' r') := by
  rcases hr with hr | ⟨l, vv, rfl, -⟩
  · rcases hr with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c0, m0, h1, h2⟩ | ⟨h2, hnot⟩
      · simp only [Step.recv.injEq] at h1 h2
        obtain ⟨rfl, rfl⟩ := h1
        subst h2
        exact Or.inl (Exists.intro 0 (Exists.intro m (And.intro rfl rfl)))
      · exact (hnot 0 m rfl).elim
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
    · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
      · cases h1
      · subst h2
        refine Or.inr (And.intro rfl ?_)
        intro c m hcontra
        simp only [AB.readStep] at hcontra
        cases hcontra
  · rcases hcorr with ⟨c, m, h1, -⟩ | ⟨h2, -⟩
    · cases h1
    · subst h2
      refine Or.inr (And.intro rfl ?_)
      intro c m hcontra
      simp only [AB.readStep] at hcontra
      cases hcontra

/-- Lists of events correspond pointwise. -/
inductive F1EvCorrList (φ : Msg → Msg) : List Ev → List Ev → Prop where
  | nil : F1EvCorrList φ [] []
  | cons {a a' : Ev} {l l' : List Ev} (h : F1EvCorr φ a a') (t : F1EvCorrList φ l l') :
      F1EvCorrList φ (a :: l) (a' :: l')

/-- Correspondence of event lists appends. -/
theorem F1EvCorrList.append {φ : Msg → Msg} {l1 l1' l2 l2' : List Ev}
    (h1 : F1EvCorrList φ l1 l1') (h2 : F1EvCorrList φ l2 l2') :
    F1EvCorrList φ (l1 ++ l2) (l1' ++ l2') := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact F1EvCorrList.cons h ih

/-- Corresponding event lists have the same length. -/
theorem F1EvCorrList.length_eq {φ : Msg → Msg} {l l' : List Ev}
    (h : F1EvCorrList φ l l') : l.length = l'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

/-- Corresponding events at an index correspond. -/
theorem F1EvCorrList.getElem_corr {φ : Msg → Msg} {l l' : List Ev}
    (h : F1EvCorrList φ l l') :
    ∀ (i : Nat) {a : Ev}, l[i]? = some a → ∃ a', l'[i]? = some a' ∧ F1EvCorr φ a a' := by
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

/-- Reading a run appends after the events already read, for allowed steps (whose reading
    does not depend on the events read so far). -/
theorem f1_readRun_append {Ls : Nat} {decl : Decl} :
    ∀ {rs : Run} (hallow : ∀ r ∈ rs, F1Allowed decl Ls r) (σ : State) (evs : List Ev)
      (rs2 : Run),
      AB.readRun σ evs (rs ++ rs2) =
        AB.readRun (σ.after rs) (evs ++ AB.readRun σ [] rs) rs2 := by
  have hindep : ∀ (σ σ' : State) (evs evs' : List Ev) {r : Step},
      F1Allowed decl Ls r → AB.readStep σ evs r = AB.readStep σ' evs' r := by
    intro σ σ' evs evs' r hr
    rcases hr with hNF | ⟨l, vv, rfl, -⟩
    · rcases hNF with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
        ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> simp only [AB.readStep, Option.bind_none]
    · simp only [AB.readStep, Option.bind_none]
  have happ : ∀ {rs : Run} (hallow : ∀ r ∈ rs, F1Allowed decl Ls r) (σ : State)
      (evs ds : List Ev), AB.readRun σ (evs ++ ds) rs = evs ++ AB.readRun σ ds rs := by
    intro rs hallow σ evs ds
    induction rs generalizing σ ds with
    | nil => simp only [AB.readRun, List.append_nil]
    | cons r rs ih =>
      have hr : F1Allowed decl Ls r := hallow r List.mem_cons_self
      have htail : ∀ r' ∈ rs, F1Allowed decl Ls r' :=
        fun r' hr' => hallow r' (List.mem_cons_of_mem _ hr')
      have h1 : AB.readRun σ (evs ++ ds) (r :: rs) =
          AB.readRun (r.apply σ) ((evs ++ ds) ++ [AB.readStep σ (evs ++ ds) r]) rs := rfl
      rw [h1, hindep σ σ (evs ++ ds) ds hr]
      have h2 : (evs ++ ds) ++ [AB.readStep σ ds r] = evs ++ (ds ++ [AB.readStep σ ds r]) :=
        List.append_assoc _ _ _
      rw [h2, ih htail]
      rfl
  intro rs hallow σ evs rs2
  induction rs generalizing σ evs with
  | nil => simp only [State.after, List.foldl_nil, AB.readRun, List.append_nil, List.nil_append]
  | cons r rs ih =>
    have hr : F1Allowed decl Ls r := hallow r List.mem_cons_self
    have htail : ∀ r' ∈ rs, F1Allowed decl Ls r' :=
      fun r' hr' => hallow r' (List.mem_cons_of_mem _ hr')
    have h1 : AB.readRun σ evs ((r :: rs) ++ rs2) =
        AB.readRun (r.apply σ) (evs ++ [AB.readStep σ evs r]) (rs ++ rs2) := rfl
    rw [h1, ih htail]
    have h2 : AB.readRun σ [] (r :: rs) =
        AB.readRun (r.apply σ) [AB.readStep σ [] r] rs := rfl
    rw [h2]
    have h3 : (evs ++ [AB.readStep σ evs r]) ++ AB.readRun (r.apply σ) [] rs =
        evs ++ AB.readRun (r.apply σ) [AB.readStep σ [] r] rs := by
      rw [← happ htail (r.apply σ) (evs ++ [AB.readStep σ evs r]) [], List.append_nil,
        hindep σ σ evs [] hr, happ htail (r.apply σ) evs [AB.readStep σ [] r]]
    rw [h3]
    rfl

/-- Reading a run and its mapped run gives corresponding events. -/
theorem f1_readRun_corr_list {Ls : Nat} {decl : Decl} {φ : Msg → Msg} :
    ∀ {rs : Run} (hallow : ∀ r ∈ rs, F1Allowed decl Ls r) (σ σ' : State) (evs evs' : List Ev),
      F1EvCorrList φ evs evs' →
      F1EvCorrList φ (AB.readRun σ evs rs) (AB.readRun σ' evs' (rs.map (f1ZeroStep φ))) := by
  intro rs hallow σ σ' evs evs' hcorr
  induction rs generalizing σ σ' evs evs' with
  | nil => exact hcorr
  | cons r rs ih =>
    have hr : F1Allowed decl Ls r := hallow r List.mem_cons_self
    have htail : ∀ r' ∈ rs, F1Allowed decl Ls r' :=
      fun r' hr' => hallow r' (List.mem_cons_of_mem _ hr')
    have hstep : F1EvCorr φ (AB.readStep σ evs r)
        (AB.readStep σ' evs' (f1ZeroStep φ r)) :=
      f1_readStep_corr hr (f1StepCorr_zeroStep r) σ σ' evs evs'
    exact ih htail _ _ _ _ (F1EvCorrList.append hcorr (F1EvCorrList.cons hstep F1EvCorrList.nil))

/-- Reading paired traces gives corresponding events. -/
theorem f1_readRun_corr {ψ φ : Msg → Msg} {code : Code} {decl : Decl} {K Ls : Nat}
    (hF : F1Facts code decl K Ls) {h : Hw} (hc : h.cpuFaults = false)
    (hφlabel : ∀ m, (φ m).label = m.label) (hφqid : ∀ m, (φ m).qid = m.qid)
    (hφpay : ∀ m, m.payload < 2 ^ 64 → (φ m).payload < 2 ^ 64)
    {u v : CSys} {tr tr' : List (Option CEv × CSys)}
    (hp : F1PairTrace ψ φ code decl h K u v tr tr') :
    ∀ (σ σ' : State) (evs evs' : List Ev), F1EvCorrList φ evs evs' →
      F1EvCorrList φ (AB.readRun σ evs (emitted CEv.emit (tr.map Prod.fst)))
        (AB.readRun σ' evs' (emitted CEv.emit (tr'.map Prod.fst))) := by
  induction hp with
  | nil hp0 =>
    intro σ σ' evs evs' hcorr
    exact hcorr
  | cons hp0 hs _ he _ _ ih =>
    rcases he with rfl
    intro σ σ' evs evs' hcorr
    have hform := (cstep_f1_class hF.cases hF.entry hF.outside hc hp0.1 hs).2.1
    have hallowE := fun r hr => f1_allowed_emit hform r hr
    have hemit := f1_emit_corr_elem (code := code) (φ := φ) hform
    simp only [emitted, List.map_cons, List.flatMap_cons]
    rw [f1_readRun_append hallowE, f1_readRun_append (by
        intro r hr
        rw [hemit] at hr
        simp only [List.mem_map] at hr
        obtain ⟨s, hs1, rfl⟩ := hr
        have hsallow := hallowE s hs1
        rcases hsallow with hNF | ⟨l, vv, rfl, hv⟩
        · rcases hNF with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hl, hp2⟩ | rfl |
            ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl ⟨d, rd, rfl⟩))
          · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))
          · refine Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨φ m, rfl, ?_, hφpay m hp2⟩))))
            rw [hφlabel, hφqid]
            exact hl
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨pc, n, cell, w, sc, ds, rfl⟩)))))))
          · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨cell, w, rfl⟩)))))))
        · exact Or.inr ⟨l, vv, rfl, hv⟩
      )]

    apply ih
    apply F1EvCorrList.append hcorr
    have h1 := f1_readRun_corr_list (φ := φ) hallowE σ σ' [] [] F1EvCorrList.nil
    rwa [ ← hemit] at h1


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
        cases hgl : (c :: tr).getLast? with
        | none =>
          have hnil : (c :: tr) = [] := List.getLast?_eq_none_iff.mp hgl
          cases hnil
        | some x => simp only [hgl, Option.map_some, Option.getD_some]
      rw [h1, ih]
      rfl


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

end Gabbro.Core.Goal.M1.FamA
