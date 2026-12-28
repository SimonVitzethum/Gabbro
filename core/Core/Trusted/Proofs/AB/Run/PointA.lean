module

public import Core.Trusted.Proofs.AB.Keeps
public import Core.Trusted.Proofs.AB.Run.Facts
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.Ref.NonEmpty
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRest

/-
  At every point of a code run of A that keeps A's guarantees, the facts the simulation of a
  context's step needs hold: what B's `take` and `pick` need at the context's next event, and the facts of an
  event-producing step (`EmitCtx`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A run of A from the empty state whose steps have their origin and keep what the coupling with B needs. -/
structure RunFit (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) : Prop where
  origin : AllSteps (State.empty dom dR) run (Origin decl hw)
  guar : RunKeeps decl (State.empty dom dR) run hw
  coh : hw.dmaCoherent = true

theorem runFit_erfuellbar : ∃ decl hw dom dR, RunFit decl hw dom dR [] := by
  refine ⟨trivialDecl, { hwZero with dmaCoherent := true }, fun _ => 0, none, ?_,
    keeps_of_guarantees (emptyRun_guarantees (fun _ => rfl)), rfl⟩
  intro k st hk; cases hk

theorem RunFit.sw {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunFit decl hw dom dR run) :
    ∀ i j, Sw (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j :=
  reading_sw_forward (dR := dR) dom h.origin rfl (h.guar.faithful h.coh)

theorem RunFit.hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunFit decl hw dom dR run) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom) h.sw hb

theorem RunFit.wf {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunFit decl hw dom dR run) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).WellFormed :=
  reading_wf dom h.origin rfl (h.guar.faithful h.coh)

/-- A run of A from the empty state whose steps have their origin and keep A's guarantees. -/
structure RunOk (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) : Prop where
  origin : AllSteps (State.empty dom dR) run (Origin decl hw)
  guar : RunGuarantees decl (State.empty dom dR) run hw
  coh : hw.dmaCoherent = true

theorem runOk_erfuellbar : ∃ decl hw dom dR, RunOk decl hw dom dR [] := by
  refine ⟨trivialDecl, { hwZero with dmaCoherent := true }, fun _ => 0, none, ?_,
    emptyRun_guarantees (fun _ => rfl), rfl⟩
  intro k st hk; cases hk

theorem RunOk.fit {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    RunFit decl hw dom dR run := ⟨h.origin, keeps_of_guarantees h.guar, h.coh⟩

theorem RunOk.sw {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    ∀ i j, Sw (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j := h.fit.sw

theorem RunOk.hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) i j → i < j := h.fit.hb

theorem RunOk.wf {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).WellFormed := h.fit.wf

/-- A crash of the run is a crash of its reading, and back. -/
theorem crash_reading {dom : Ctx → Domain} {run : Run} {k : Nat} :
    run[k]? = some .crash ↔ (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
  constructor
  · intro h
    exact reading_at_step (s₀ := State.empty dom dR) h
  · intro h
    obtain ⟨hk, he⟩ := reading_at h
    rw [List.getElem?_eq_getElem hk, readStep_crash_inv he.symm]

/-- A warm restart of the run is one of its reading, and back. -/
theorem crashWarm_reading {dom : Ctx → Domain} {run : Run} {k : Nat} :
    run[k]? = some .crashWarm ↔ (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
  constructor
  · intro h
    exact reading_at_step (s₀ := State.empty dom dR) h
  · intro h
    obtain ⟨hk, he⟩ := reading_at h
    rw [List.getElem?_eq_getElem hk, readStep_crashWarm_inv he.symm]

/-- What B's `take` needs at the next event of `c` from `τ` on holds for the newest answers A finds at `τ`. -/
theorem takeFacts_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunFit decl hw dom dR run)
    {τ : Nat} (hτ : τ ≤ run.length) {c : Ctx} {p : Nat × Ev} {rest : List (Nat × Ev)}
    (hhead : evsFrom (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) c τ = p :: rest)
    (hp1 : p.1 = τ) :
    TakeFacts (readRun (State.empty dom dR) [] run) dom dR ua c τ p.1
      (newestReceived ((State.empty dom dR).after (run.take τ)) c) := by
  obtain ⟨hτn, hn0, hc0, hfirst⟩ := evsFrom_head h.wf.domain _ τ rfl p rest hhead
  have hn0' : (readRun (State.empty dom dR) [] run)[p.1]? = some p.2 := hn0
  have hnR : ((readRun (State.empty dom dR) [] run)[p.1]?).isSome = true := by rw [hn0']; rfl
  -- a crash between a receipt before `τ` and the next event lies before `τ`
  have hbetween : ∀ j, j < τ → (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween j p.1 →
      ¬ NoCrashIn' run j τ := by
    rintro j hj ⟨k, hk, h1, h2⟩ hno
    have hjk := h.hb j k h1
    have hkn := h.hb k p.1 h2
    by_cases hkτ : k < τ
    · rcases hk with hk | hk
      · exact (hno k hjk hkτ).1 (crash_reading.mpr hk)
      · exact (hno k hjk hkτ).2 (crashWarm_reading.mpr hk)
    · rcases hk with hk | hk
      · exact hfirst k _ (by omega) hkn hk (Or.inr rfl)
      · omega
  have hcross : ∀ j, j < τ → ¬ NoCrashIn' run j τ →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween j p.1 := by
    intro j hj hno
    have : ∃ k, j < k ∧ k < τ ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
      apply Classical.byContradiction
      intro hne
      exact hno fun k h1 h2 => ⟨fun hc => hne ⟨k, h1, h2, Or.inl hc⟩, fun hw => hne ⟨k, h1, h2, Or.inr hw⟩⟩
    obtain ⟨k, h1, h2, hk⟩ := this
    have hjR : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true :=
      isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    rcases hk with hk | hk
    · have hkR := (crash_reading (dR := dR) (dom := dom)).mp hk
      exact ⟨k, Or.inl hkR, hb_to_crash h1 hjR hkR, hb_from_crash (by omega) hkR hnR⟩
    · have hkR := (crashWarm_reading (dR := dR) (dom := dom)).mp hk
      exact ⟨k, Or.inr hkR, hb_to_crashWarm h1 hjR hkR, hb_from_crashWarm (by omega) hkR hnR⟩
  -- a receipt of `c` that happens before the next event lies before `τ`
  have hbefore : ∀ j msg, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.recv c msg) →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)) j p.1 → j < τ := by
    intro j msg hej hb
    apply Nat.lt_of_not_le
    intro hge
    exact hfirst j _ hge (h.hb _ _ hb) hej (Or.inl ⟨rfl, rfl⟩)
  intro q
  have hrf := recv_facts (dR := dR) dom run (not_mem_restore_of_keys h.guar.cryptoHygienic) τ hτ c q
  constructor
  · intro m hm
    rw [hm] at hrf
    obtain ⟨hq, j, hj, hrj, hnoj, hmax⟩ := hrf
    have hevj := reading_at_step (s₀ := State.empty dom dR) hrj
    refine ⟨j, hj, hevj, hq, fun k h1 h2 hk => (hnoj k h1 h2).1 (crash_reading.mpr hk),
      hb_to_mine (by omega) hevj ⟨rfl, rfl⟩ hn0 hc0, fun hcb => hbetween j hj hcb hnoj,
      fun j' msg' hej' hq' hb' hnc' => ?_⟩
    have hj'τ := hbefore j' msg' hej' hb'
    have hnoj' : NoCrashIn' run j' τ := by
      apply Classical.byContradiction
      intro hne
      exact hnc' (hcross j' hj'τ hne)
    obtain ⟨hj'l, he'⟩ := reading_at hej'
    obtain ⟨m'', hr'', hmsg⟩ := readStep_recv_inv he'.symm
    have hle := hmax j' m'' hj'τ (by rw [List.getElem?_eq_getElem hj'l, hr''])
      (by rw [← hq', hmsg]; rfl) hnoj'
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl heq
    · exact Or.inr (Hb.po ⟨hlt, _, _, hej', hevj, rfl, rfl, rfl⟩)
  · intro hm j msg hej hq hb
    rw [hm] at hrf
    have hjτ := hbefore j msg hej hb
    obtain ⟨hjl, he'⟩ := reading_at hej
    obtain ⟨m'', hr'', hmsg⟩ := readStep_recv_inv he'.symm
    exact hcross j hjτ (hrf j m'' hjτ (by rw [List.getElem?_eq_getElem hjl, hr'']) (by rw [← hq, hmsg]; rfl))

/-- The shape label of the state after a prefix of a run is the shape of its reading before that point: both
    union the shape fields of the allocation, free, grant and share steps of the prefix, which the reading
    preserves. -/
theorem shapeLab_after_take {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length →
      ((State.empty dom dR).after (run.take τ)).shapeLab =
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ := by
  intro τ
  induction τ with
  | zero => intro _; rfl
  | succ τ ih =>
    intro hτ
    have hτlt : τ < run.length := by omega
    have hev := reading_at_step (s₀ := State.empty dom dR)
      (List.getElem?_eq_getElem hτlt)
    rw [after_succ _ run hτlt]
    show (Step.apply ((State.empty dom dR).after (run.take τ)) run[τ]).shapeLab =
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt (τ + 1)
    have hev' : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event τ =
        some (readStep ((State.empty dom dR).after (run.take τ))
          (readRun (State.empty dom dR) [] (run.take τ)) run[τ]) := hev
    unfold Execution.shapeAt
    rw [hev']
    cases hstep : run[τ] with
    | alloc c base size label kind purpose dur layout exec shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | allocFresh c base size label kind purpose dur layout exec shp content =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | free c via dur shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | grant c d cap auth shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | share c d cap shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | quarantine c via shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | revoke c via shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | preempt c c' shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | endCtx c shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | switchDomain c d shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | protect c via shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | restore snap => exact absurd (hstep ▸ List.getElem_mem hτlt) (hres snap)
    | _ =>
      exact ih (by omega)

/-- The label of the program's pool after `τ` steps is the one its reading shows. -/
theorem poolLab_after_take {dom : Ctx → Domain} {run : Run} (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ((State.empty dom dR).after (run.take τ)).poolLab =
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).poolAt τ := by
  intro τ
  induction τ with
  | zero => intro _; rfl
  | succ τ ih =>
    intro hτ
    have hτlt : τ < run.length := by omega
    rw [after_succ _ run hτlt]
    show (Step.apply ((State.empty dom dR).after (run.take τ)) run[τ]).poolLab = _
    have hev : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event τ =
        some (readStep ((State.empty dom dR).after (run.take τ))
          (readRun (State.empty dom dR) [] (run.take τ)) run[τ]) :=
      reading_at_step (s₀ := State.empty dom dR) (List.getElem?_eq_getElem hτlt)
    unfold Execution.poolAt
    rw [hev, ← ih (by omega)]
    cases hstep : run[τ] with
    | restore snap => exact absurd (hstep ▸ List.getElem_mem hτlt) (hres snap)
    | _ => rfl

/-- The label of the youngest creation at `b` in the reading of a prefix is the label of the cell recorded
    there: an allocation creates it with that label, and no other step changes a cell's label. -/
theorem youngestAllocLabel_after_take {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ b,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).youngestAllocLabel b τ =
        (((State.empty dom dR).after (run.take τ)).cells b).elim 0 Cell.label := by
  intro τ
  induction τ with
  | zero => intro _ b; rfl
  | succ τ ih =>
    intro hτ b
    have hτlt : τ < run.length := by omega
    have hev := reading_at_step (s₀ := State.empty dom dR)
      (List.getElem?_eq_getElem hτlt)
    rw [after_succ _ run hτlt]
    have hev' : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event τ =
        some (readStep ((State.empty dom dR).after (run.take τ))
          (readRun (State.empty dom dR) [] (run.take τ)) run[τ]) := hev
    unfold Execution.youngestAllocLabel
    rw [hev']
    cases hstep : run[τ] with
    | alloc c base size label kind purpose dur layout exec shp =>
      by_cases hb : base = b
      · subst hb
        simp only [readStep, Step.apply, upd, ↓reduceIte, ite_true]
        rfl
      · have hb' : ¬ (b = base) := fun h => hb h.symm
        simp only [readStep, Step.apply, upd, if_neg hb, if_neg hb']
        exact ih (by omega) b
    | allocFresh c base size label kind purpose dur layout exec shp content =>
      by_cases hb : base = b
      · subst hb
        simp only [readStep, Step.apply, upd, ↓reduceIte, ite_true]
        rfl
      · have hb' : ¬ (b = base) := fun h => hb h.symm
        simp only [readStep, Step.apply, upd, if_neg hb, if_neg hb']
        exact ih (by omega) b
    | free c via dur shp =>
      by_cases hb : via.loc = b
      · subst hb
        cases hc : ((State.empty dom dR).after (run.take τ)).cells via.loc <;>
          simp only [readStep, Step.apply, upd, hc, ↓reduceIte, ite_true, Option.map_some,
            Option.map_none] <;>
          (have ih' := ih (by omega) via.loc; rw [hc] at ih'; exact ih')
      · have hb' : ¬ (b = via.loc) := fun h => hb h.symm
        simp only [readStep, Step.apply, upd, if_neg hb, if_neg hb']
        exact ih (by omega) b
    | quarantine c via =>
      by_cases hb : via.loc = b
      · subst hb
        cases hc : ((State.empty dom dR).after (run.take τ)).cells via.loc <;>
          simp only [readStep, Step.apply, upd, hc, ↓reduceIte, ite_true, Option.map_some,
            Option.map_none] <;>
          (have ih' := ih (by omega) via.loc; rw [hc] at ih'; exact ih')
      · have hb' : ¬ (b = via.loc) := fun h => hb h.symm
        simp only [readStep, Step.apply, upd, if_neg hb, if_neg hb']
        exact ih (by omega) b
    | revoke c via =>
      by_cases hb : via.loc = b
      · subst hb
        cases hc : ((State.empty dom dR).after (run.take τ)).cells via.loc <;>
          simp only [readStep, Step.apply, upd, hc, ↓reduceIte, ite_true, Option.map_some,
            Option.map_none] <;>
          (have ih' := ih (by omega) via.loc; rw [hc] at ih'; exact ih')
      · have hb' : ¬ (b = via.loc) := fun h => hb h.symm
        simp only [readStep, Step.apply, upd, if_neg hb, if_neg hb']
        exact ih (by omega) b
    | crash =>
      cases hc : ((State.empty dom dR).after (run.take τ)).cells b <;>
        simp only [readStep, Step.apply, hc, Option.map_some, Option.map_none] <;>
        (have ih' := ih (by omega) b; rw [hc] at ih'; exact ih')
    | crashWarm =>
      cases hc : ((State.empty dom dR).after (run.take τ)).cells b <;>
        simp only [readStep, Step.apply, hc, Option.map_some, Option.map_none] <;>
        (have ih' := ih (by omega) b; rw [hc] at ih'; exact ih')
    | restore snap => exact absurd (hstep ▸ List.getElem_mem hτlt) (hres snap)
    | _ =>
      exact ih (by omega) b

/-- The label B reads through a handle in the reading of a prefix is the label A reads through it: both
    are the label of the recorded cell while it lives with the handle's generation, and the top label
    otherwise (`cellsAt_after` and `youngestAllocLabel_after_take`). -/
theorem createdLabelAt_after_take {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ cap,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).createdLabelAt
          (toHandle cap) τ =
        cellLabel ((State.empty dom dR).after (run.take τ)) cap := by
  intro τ hτ cap
  unfold Execution.createdLabelAt
  show (match (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).cellsAt
        τ cap.loc with
      | some (_, g, st) =>
          if g = cap.gen ∧ st ≠ .freed then
            (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).youngestAllocLabel
              cap.loc τ
          else 1 <<< 64
      | none => 1 <<< 64) = cellLabel ((State.empty dom dR).after (run.take τ)) cap
  rw [cellsAt_after dom dom run hres τ hτ cap.loc]
  cases hc : ((State.empty dom dR).after (run.take τ)).cells cap.loc with
  | none =>
    simp only [cellLabel, hc, Option.map_none]
  | some cell =>
    simp only [cellLabel, hc, Option.map_some]
    by_cases hg : cell.gen = cap.gen ∧ cell.state ≠ .freed
    · rw [if_pos hg, if_pos hg]
      have hy : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).youngestAllocLabel
            cap.loc τ =
          (((State.empty dom dR).after (run.take τ)).cells cap.loc).elim 0 Cell.label :=
        youngestAllocLabel_after_take hres τ hτ cap.loc
      rw [hc] at hy
      exact hy
    · rw [if_neg hg, if_neg hg]

end Gabbro.Core.AB
