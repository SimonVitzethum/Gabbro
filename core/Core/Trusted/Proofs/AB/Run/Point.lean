module

public import Core.Trusted.Proofs.AB.Run.Facts
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.Ref.NonEmpty

/-
  At every point of a code run of A that keeps A's guarantees, the facts the simulation of a
  context's step needs hold: what B's `take` and `pick` need at the context's next event, and the facts of an
  event-producing step (`EmitCtx`).
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A run of A from the empty state whose steps have their origin and keep A's guarantees. -/
structure RunOk (decl : Decl) (hw : Hw) (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) : Prop where
  origin : AllSteps (State.empty dom dR) run (Origin decl hw)
  guar : RunGuarantees decl (State.empty dom dR) run hw

theorem runOk_erfuellbar : ∃ decl hw dom dR, RunOk decl hw dom dR [] := by
  refine ⟨trivialDecl, hwZero, fun _ => 0, none, ?_, emptyRun_guarantees (fun _ => rfl)⟩
  intro k st hk; cases hk

theorem RunOk.sw {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    ∀ i j, Sw (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j :=
  reading_sw_forward (dR := dR) dom h.origin rfl h.guar.confinement h.guar.outsideCleared h.guar.faithful

theorem RunOk.hb {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    ∀ i j, Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i j → i < j :=
  fun _ _ hb => hb_forward_of (ofList_po_forward _ dom) h.sw hb

theorem RunOk.wf {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).WellFormed :=
  reading_wf dom h.origin rfl h.guar.confinement h.guar.outsideCleared h.guar.faithful

/-- A crash of the run is a crash of its reading, and back. -/
theorem crash_reading {dom : Ctx → Domain} {run : Run} {k : Nat} :
    run[k]? = some .crash ↔ (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
  constructor
  · intro h
    exact reading_at_step (s₀ := State.empty dom dR) h
  · intro h
    obtain ⟨hk, he⟩ := reading_at h
    rw [List.getElem?_eq_getElem hk, readStep_crash_inv he.symm]

/-- What B's `take` needs at the next event of `c` from `τ` on holds for the newest answers A finds at `τ`. -/
theorem takeFacts_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run)
    {τ : Nat} (hτ : τ ≤ run.length) {c : Ctx} {p : Nat × Ev} {rest : List (Nat × Ev)}
    (hhead : evsFrom (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) c τ = p :: rest) :
    TakeFacts (readRun (State.empty dom dR) [] run) dom dR c τ p.1
      (newestReceived ((State.empty dom dR).after (run.take τ)) c) := by
  obtain ⟨hτn, hn0, hc0, hfirst⟩ := evsFrom_head h.wf.domain _ τ rfl p rest hhead
  have hn0' : (readRun (State.empty dom dR) [] run)[p.1]? = some p.2 := hn0
  have hnR : ((readRun (State.empty dom dR) [] run)[p.1]?).isSome = true := by rw [hn0']; rfl
  -- a crash between a receipt before `τ` and the next event lies before `τ`
  have hbetween : ∀ j, j < τ → (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).CrashBetween j p.1 →
      ¬ NoCrashIn' run j τ := by
    rintro j hj ⟨k, hk, h1, h2⟩ hno
    have hjk := h.hb j k h1
    have hkn := h.hb k p.1 h2
    by_cases hkτ : k < τ
    · exact hno k hjk hkτ (crash_reading.mpr hk)
    · exact hfirst k _ (by omega) hkn hk (Or.inr rfl)
  have hcross : ∀ j, j < τ → ¬ NoCrashIn' run j τ →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).CrashBetween j p.1 := by
    intro j hj hno
    have : ∃ k, j < k ∧ k < τ ∧ run[k]? = some .crash := by
      apply Classical.byContradiction
      intro hne
      exact hno fun k h1 h2 hk => hne ⟨k, h1, h2, hk⟩
    obtain ⟨k, h1, h2, hk⟩ := this
    have hkR := (crash_reading (dR := dR) (dom := dom)).mp hk
    have hjR : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true :=
      isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
    exact ⟨k, hkR, hb_to_crash h1 hjR hkR, hb_from_crash (by omega) hkR hnR⟩
  -- a receipt of `c` that happens before the next event lies before `τ`
  have hbefore : ∀ j msg, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event j = some (.recv c msg) →
      Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) j p.1 → j < τ := by
    intro j msg hej hb
    apply Nat.lt_of_not_le
    intro hge
    exact hfirst j _ hge (h.hb _ _ hb) hej (Or.inl ⟨rfl, rfl⟩)
  intro q
  have hrf := recv_facts (dR := dR) dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ hτ c q
  constructor
  · intro m hm
    rw [hm] at hrf
    obtain ⟨hq, j, hj, hrj, hnoj, hmax⟩ := hrf
    have hevj := reading_at_step (s₀ := State.empty dom dR) hrj
    refine ⟨j, hj, hevj, hq, fun k h1 h2 hk => hnoj k h1 h2 (crash_reading.mpr hk),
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
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ := by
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
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt (τ + 1)
    have hev' : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event τ =
        some (readStep ((State.empty dom dR).after (run.take τ))
          (readRun (State.empty dom dR) [] (run.take τ)) run[τ]) := hev
    unfold Execution.shapeAt
    rw [hev']
    cases hstep : run[τ] with
    | alloc c base size label kind purpose dur layout exec shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | free c via dur shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | grant c d cap auth shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | share c d cap shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | quarantine c via shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | revoke c via shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | preempt c c' shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | endCtx c shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | switchDomain c d shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | protect c via shp =>
      show ((State.empty dom dR).after (run.take τ)).shapeLab ||| shp =
        joinLabel ((Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).shapeAt τ) shp
      rw [ih (by omega)]
      rfl
    | restore snap => exact absurd (hstep ▸ List.getElem_mem hτlt) (hres snap)
    | _ =>
      exact ih (by omega)

/-- The label of the youngest creation at `b` in the reading of a prefix is the label of the cell recorded
    there: an allocation creates it with that label, and no other step changes a cell's label. -/
theorem youngestAllocLabel_after_take {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ b,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).youngestAllocLabel b τ =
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
    have hev' : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event τ =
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
    | restore snap => exact absurd (hstep ▸ List.getElem_mem hτlt) (hres snap)
    | _ =>
      exact ih (by omega) b

/-- The label B reads through a handle in the reading of a prefix is the label A reads through it: both
    are the label of the recorded cell while it lives with the handle's generation, and the top label
    otherwise (`cellsAt_after` and `youngestAllocLabel_after_take`). -/
theorem createdLabelAt_after_take {dom : Ctx → Domain} {run : Run}
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ τ, τ ≤ run.length → ∀ cap,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).createdLabelAt
          (toHandle cap) τ =
        cellLabel ((State.empty dom dR).after (run.take τ)) cap := by
  intro τ hτ cap
  unfold Execution.createdLabelAt
  show (match (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).cellsAt
        τ cap.loc with
      | some (_, g, st) =>
          if g = cap.gen ∧ st ≠ .freed then
            (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).youngestAllocLabel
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
      have hy : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).youngestAllocLabel
            cap.loc τ =
          (((State.empty dom dR).after (run.take τ)).cells cap.loc).elim 0 Cell.label :=
        youngestAllocLabel_after_take hres τ hτ cap.loc
      rw [hc] at hy
      exact hy
    · rw [if_neg hg, if_neg hg]

/-- The facts of an event-producing step of a started context `c` at `τ`. -/
theorem emitCtx_of {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (h : RunOk decl hw dom dR run)
    {τ : Nat} (hτ : τ < run.length) {c : Ctx} {e : Ev}
    (he : (readRun (State.empty dom dR) [] run)[τ]? = some e) (hctx : e.ctx = c) (hhw : e.ofHw = false)
    (hst : ((State.empty dom dR).after (run.take τ)).started c = true) :
    EmitCtx ((State.empty dom dR).after (run.take τ)) c (readRun (State.empty dom dR) [] run)
      (readRun (State.empty dom dR) [] (run.take τ)) dom dR τ where
  durEq := empty_after_durRegion _ _ _ (fun snap hmem => not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))
  hpre := fun k hk => (reading_get_prefix (State.empty dom dR) run hk (Nat.le_of_lt hτ)).symm
  hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hτ)
  vis := (vis_run dom run h.guar.memorySafe (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe h.guar.memorySafe) τ (Nat.le_of_lt hτ)).1
  cl := fun _ _ hc hg hst => cellLabel_agrees (Nat.le_of_lt hτ) (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) dom hc hg hst
  dom := domainAt_of h.origin h.guar.confinement h.guar.outsideCleared h.guar.faithful (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) he hctx hhw hst
  hb := h.hb
  fresh := reading_freshGen (State.empty dom dR) run dom (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic)
  cov := (vis_run dom run h.guar.memorySafe (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe h.guar.memorySafe) τ (Nat.le_of_lt hτ)).2
  here := by rw [he]; rfl
  take := by
    have hτs : τ < (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).size := by
      show τ < (readRun (State.empty dom dR) [] run).length
      rw [readRun_length]
      simp only [List.length_nil]
      omega
    exact takeFacts_of h (Nat.le_of_lt hτ) (evsFrom_mine hτs he hctx hhw)
  held := fun c' => heldList_read dom dom run c' (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (Nat.le_of_lt hτ)
  locksAt := locksAt_read dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (Nat.le_of_lt hτ)
  ticketsAt := ticketsAt_read dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) (Nat.le_of_lt hτ)
  cells := fun b => cellsAt_after dom dom run (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) b
  startedB := by
    intro c' hc'
    by_cases hc0 : c' = 0
    · exact Or.inl hc0
    · obtain ⟨k, c0, d, hkτ, hrk, hnk⟩ := started_origin dom run c' hc0 (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) hc'
      refine Or.inr ⟨k, c0, d, ?_, hkτ, ?_⟩
      · exact reading_at_step hrk
      · intro m hm1 hm2 hev
        obtain ⟨_, heq⟩ := reading_at hev
        have hcr : run[m] = .crash := readStep_crash_inv heq.symm
        exact hnk m hm1 hm2 (by rw [List.getElem?_eq_getElem (by omega), hcr])
  endedB := by
    intro c' hc' e shp heτ hev
    have hrun : run[e]? = some (.endCtx c' shp) ∨ ∃ c0 shp, run[e]? = some (.preempt c0 c' shp) := by
      rcases hev with hev | ⟨c0, hs, _shp, hev⟩
      · obtain ⟨hel, heq⟩ := reading_at hev
        left
        cases hr : run[e] with
        | endCtx c'' shp2 =>
            rw [hr] at heq
            simp only [readStep] at heq
            cases heq
            rw [List.getElem?_eq_getElem hel, hr]
        | _ =>
            rw [hr] at heq
            simp only [readStep] at heq <;> cases heq
      · obtain ⟨hel, heq⟩ := reading_at hev
        right
        cases hr : run[e] with
        | preempt c1 c2 shp2 =>
            rw [hr] at heq
            simp only [readStep] at heq
            simp only [Ev.preempt.injEq] at heq
            obtain ⟨rfl, rfl, _, _⟩ := heq
            exact ⟨c0, shp2, by rw [List.getElem?_eq_getElem hel, hr]⟩
        | _ =>
            rw [hr] at heq
            simp only [readStep] at heq <;> cases heq
    obtain ⟨k, hek, hkτ, hrk⟩ := ended_crash_origin dom run c' (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) hc' e shp heτ hrun
    exact ⟨k, hek, hkτ, reading_at_step hrk⟩
  shapeEq := shapeLab_after_take (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ)
  createdLab := fun cap => createdLabelAt_after_take (not_mem_restore_of_cryptoHygienic h.guar.cryptoHygienic) τ (Nat.le_of_lt hτ) cap
  noUnd := by
    intro l v i hi
    obtain ⟨hk, hread⟩ := reading_at hi
    have hmem : (run.take τ)[i]'hk ∈ run :=
      List.mem_of_mem_take (List.getElem_mem hk)
    cases hst : (run.take τ)[i]'hk with
    | undWrite l'' v'' =>
      rw [hst] at hread hmem
      dsimp only [readStep] at hread
      injection hread with h1 h2
      subst h1
      subst h2
      exact not_mem_undWrite_of_memorySafe h.guar.memorySafe l v hmem
    | _ =>
      rw [hst] at hread
      dsimp only [readStep] at hread
      cases hread

/-- The nonce value a crypto step of a reading uses is the value of the update the reading names for its
    word (zero, with no certainly surviving update, when it names none). -/
theorem cryptoNonce_reads {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run)
    {i : Nat} {c : Ctx} {key : Handle} {purpose d : Nat} {algo nf : Option Nat} {nl : Nat}
    (he : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).event i = some (.crypto c key
      (some (nl, ((State.empty dom dR).after (run.take i)).word nl)) purpose algo d nf)) :
    (∃ w, nf = some w ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).Updates w nl ∧
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).UpdateValue w (((State.empty dom dR).after (run.take i)).word nl) ∧ w < i ∧
      ¬ Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) i w ∧ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).Survives w nl i ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).Updates u nl → Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) w u →
        Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) u i → ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).SurelySurvives u nl i) ∨
    (nf = none ∧ ((State.empty dom dR).after (run.take i)).word nl = 0 ∧
      ∀ u, (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).Updates u nl → Hb (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR) u i →
        ¬ (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).SurelySurvives u nl i) := by
  have hil : i < run.length := (reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)).1
  have hstep : ∃ key' algo', run[i] = .crypto c key' (some nl) purpose algo' d ∧
      nf = visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
        (readRun (State.empty dom dR) [] (run.take i)) nl := by
    obtain ⟨_, hs⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[i]? = _)
    cases hri : run[i] with
    | crypto c' key' nonce' purpose' algo' d' =>
      rw [hri] at hs
      injection hs with hc _ hnonce hp _ hd hnf'
      cases nonce' with
      | none => cases hnonce
      | some nl' =>
        injection hnonce with h2
        injection h2 with h3 _
        subst hc
        subst h3
        subst hp
        subst hd
        exact ⟨key', algo', rfl, hnf'⟩
    | _ =>
      rw [hri] at hs
      cases hs
  obtain ⟨key', algo', hstep_eq, hnf⟩ := hstep
  have hstarted : ((State.empty dom dR).after (run.take i)).started c = true := by
    have ho := allSteps_at hR.origin hil
    rw [hstep_eq] at ho
    rcases ho with ⟨c0, hst, _, _, hc, _⟩ | ho | ⟨ht, _, _, _⟩
    · have hc' : c = c0 := hc
      rw [hc']
      exact hst
    · exact (ho : False).elim
    · cases ht
  have hE := emitCtx_of hR hil (he : (readRun (State.empty dom dR) [] run)[i]? = _) rfl rfl hstarted
  have hra := readsAt_of hE nl
  rw [hnf]
  cases hv : visibleUpdate ((State.empty dom dR).after (run.take i)).durRegion
      (readRun (State.empty dom dR) [] (run.take i)) nl with
  | none =>
    rw [hv] at hra
    have hs0 : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR).seedVal nl = 0 := by
      cases dR with
      | none => rfl
      | some bn =>
        obtain ⟨b, n⟩ := bn
        show (if b ≤ nl ∧ nl < b + n then (0 : Nat) else 0) = 0
        split <;> rfl
    refine Or.inr ⟨rfl, ?_, hra.2⟩
    rw [← hs0]
    exact hra.1
  | some w =>
    rw [hv] at hra
    exact Or.inl ⟨w, rfl, hra.1, hra.2.1, hra.2.2.1, hra.2.2.2.1, hra.2.2.2.2.1, hra.2.2.2.2.2⟩

end Gabbro.Core.AB
