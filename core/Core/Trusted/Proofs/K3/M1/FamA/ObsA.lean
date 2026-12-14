module

public import Core.Trusted.Proofs.K3.M1.FamA.TraceA

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamA

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Observation correspondence for paired traces over machine A (assignment K3-W1a): the
  read events of a trace and its mate correspond (`TraceA`), and so do the timed low
  outputs and inputs, the shared timing cells, the enabled changes and the noise; the
  mate's read execution is secret-free at `ℓ` when the payload map zeroes secret
  receipts.  The forms of read events of allowed steps are the literal ones, which makes
  the observation functions evaluate without reading either execution's cells.
-/

/-- The event forms a step of the family reads to. -/
def F1EvForm2 (ev : Ev) : Prop :=
  (∃ c m ch rel a, ev = .send c m ch rel a) ∨ (∃ c d rd, ev = .tick c d rd) ∨
  (∃ c cell w, ev = .touch c cell w) ∨ (∃ c m, ev = .recv c m) ∨ ev = .crash ∨
  (∃ l, ev = .writeBack l) ∨ (∃ c pc n cell w sc ds, ev = .spec c pc n cell w sc ds) ∨
  (∃ cell w, ev = .noise cell w) ∨ (∃ l v, ev = .fault l v) ∨
  ∃ c pc r v cap, ev = .glitch c pc r v cap

/-- Reading an allowed step gives an event of the literal forms. -/
theorem f1_readStep_form {Ls : Nat} {decl : Decl} {r : Step} (hr : F1Allowed decl Ls r)
    (σ : State) (evs : List Ev) : F1EvForm2 (AB.readStep σ evs r) := by
  rcases hr with hNF | ⟨l, v, rfl, -⟩
  · rcases hNF with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
      ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩
    · exact Or.inl ⟨0, _, 0, false, _, rfl⟩
    · exact Or.inr (Or.inl ⟨0, d, rd, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨0, cell, w, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, _, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, pc, n, cell, w, sc, ds, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl⟩))))))))

/-- Every event read in a run of allowed steps has a literal form, given the accumulator
    events do. -/
theorem f1_readRun_form {Ls : Nat} {decl : Decl} :
    ∀ {rs : Run} (hallow : ∀ r ∈ rs, F1Allowed decl Ls r) (σ : State) (evs : List Ev),
      (∀ ev ∈ evs, F1EvForm2 ev) →
      ∀ {ev : Ev}, ev ∈ AB.readRun σ evs rs → F1EvForm2 ev := by
  intro rs hallow σ evs hevs ev hev
  induction rs generalizing σ evs with
  | nil => exact hevs ev hev
  | cons r rs ih =>
    have hr : F1Allowed decl Ls r := hallow r List.mem_cons_self
    have htail : ∀ r' ∈ rs, F1Allowed decl Ls r' :=
      fun r' hr' => hallow r' (List.mem_cons_of_mem _ hr')
    have hevs' : ∀ ev0 ∈ evs ++ [AB.readStep σ evs r], F1EvForm2 ev0 := by
      intro ev0 hev0
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hev0
      rcases hev0 with h0 | rfl
      · exact hevs ev0 h0
      · exact f1_readStep_form hr σ evs
    exact ih htail _ _ hevs' hev

/-- Corresponding events have the same tick, the same tick-presence and the same context. -/
theorem f1EvCorr_tickOf {φ : Msg → Msg} {ev ev' : Ev} (h : F1EvCorr φ ev ev') :
    Ev.tickOf ev = Ev.tickOf ev' := by
  rcases h with ⟨c, m, rfl, rfl⟩ | ⟨rfl, -⟩ <;> rfl

theorem f1EvCorr_hasTick {φ : Msg → Msg} {ev ev' : Ev} (h : F1EvCorr φ ev ev') :
    Ev.hasTick ev = Ev.hasTick ev' := by
  rcases h with ⟨c, m, rfl, rfl⟩ | ⟨rfl, -⟩ <;> rfl

theorem f1EvCorr_ctx {φ : Msg → Msg} {ev ev' : Ev} (h : F1EvCorr φ ev ev') :
    Ev.ctx ev = Ev.ctx ev' := by
  rcases h with ⟨c, m, rfl, rfl⟩ | ⟨rfl, -⟩ <;> rfl

/-- Filter-map congruence on a list. -/
theorem f1_filterMap_congr {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Filter congruence on a list. -/
theorem f1_filter_congr {α : Type} {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    {l : List α} (h : ∀ a ∈ l, p a ↔ q a) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : p a
    · simp only [List.filter_cons, ha, (h a List.mem_cons_self).mp ha, decide_true,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    · have hqa : ¬ q a := fun hq => ha ((h a List.mem_cons_self).mpr hq)
      simp only [List.filter_cons, ha, hqa, decide_false,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Flat-map congruence on a list. -/
theorem f1_flatMap_congr {α β : Type} {f g : α → List β} {l : List α}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- A literal-form event is no access and no clock read on either side of a correspondence. -/
theorem f1EvForm2_ne_access {ev : Ev} (h : F1EvForm2 ev) {hh : Handle} {e : Event} {a : Option Nat}
    {d : Nat} : ev ≠ .access hh e a d := by
  rcases h with ⟨c, m, ch, rel, aa, rfl⟩ | ⟨c, d0, rd, rfl⟩ | ⟨c, cell, w, rfl⟩ |
    ⟨c, m, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, v, rfl⟩ | ⟨c, pc, r, v, cap, rfl⟩ <;> intro hcontra <;> cases hcontra

theorem f1EvForm2_ne_clock {ev : Ev} (h : F1EvForm2 ev) {c : Ctx} {v : Nat} :
    ev ≠ .clockRead c v := by
  rcases h with ⟨c0, m, ch, rel, aa, rfl⟩ | ⟨c, d0, rd, rfl⟩ | ⟨c, cell, w, rfl⟩ |
    ⟨c, m, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
    ⟨l, v, rfl⟩ | ⟨c, pc, r, v, cap, rfl⟩ <;> intro hcontra <;> cases hcontra

/-- Corresponding executions (as lists of events) have corresponding events at each index,
    with equal lengths and equal ticks. -/
theorem f1_ofList_corr {φ : Msg → Msg} {evs evs' : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} (h : F1EvCorrList φ evs evs') :
    (Execution.ofList evs dom dur).size = (Execution.ofList evs' dom dur).size ∧
    (∀ i, ((Execution.ofList evs dom dur).event i).bind Ev.tickOf =
      ((Execution.ofList evs' dom dur).event i).bind Ev.tickOf) ∧
    (∀ i, ((Execution.ofList evs dom dur).event i).any Ev.hasTick =
      ((Execution.ofList evs' dom dur).event i).any Ev.hasTick) ∧
    (∀ i, ((Execution.ofList evs dom dur).event i).elim 0 Ev.ctx =
      ((Execution.ofList evs' dom dur).event i).elim 0 Ev.ctx) ∧
    (∀ (i : Nat) {a a' : Ev}, (Execution.ofList evs dom dur).event i = some a →
      (Execution.ofList evs' dom dur).event i = some a' → F1EvCorr φ a a') := by
  have hlen : evs.length = evs'.length := F1EvCorrList.length_eq h
  refine ⟨hlen, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i < evs.length
    · have ha : evs[i]? = some evs[i] := List.getElem?_eq_getElem hi
      obtain ⟨a', ha', hcorr⟩ := F1EvCorrList.getElem_corr h i ha
      show (evs[i]?).bind Ev.tickOf = (evs'[i]?).bind Ev.tickOf
      rw [ha, ha']
      exact f1EvCorr_tickOf hcorr
    · have hnone : evs[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have hnone' : evs'[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      show (evs[i]?).bind Ev.tickOf = (evs'[i]?).bind Ev.tickOf
      rw [hnone, hnone']
  · intro i
    by_cases hi : i < evs.length
    · have ha : evs[i]? = some evs[i] := List.getElem?_eq_getElem hi
      obtain ⟨a', ha', hcorr⟩ := F1EvCorrList.getElem_corr h i ha
      show (evs[i]?).any Ev.hasTick = (evs'[i]?).any Ev.hasTick
      rw [ha, ha']
      exact f1EvCorr_hasTick hcorr
    · have hnone : evs[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have hnone' : evs'[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      show (evs[i]?).any Ev.hasTick = (evs'[i]?).any Ev.hasTick
      rw [hnone, hnone']
  · intro i
    by_cases hi : i < evs.length
    · have ha : evs[i]? = some evs[i] := List.getElem?_eq_getElem hi
      obtain ⟨a', ha', hcorr⟩ := F1EvCorrList.getElem_corr h i ha
      show (evs[i]?).elim 0 Ev.ctx = (evs'[i]?).elim 0 Ev.ctx
      rw [ha, ha']
      exact f1EvCorr_ctx hcorr
    · have hnone : evs[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have hnone' : evs'[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      show (evs[i]?).elim 0 Ev.ctx = (evs'[i]?).elim 0 Ev.ctx
      rw [hnone, hnone']
  · intro i a a' ha ha'
    obtain ⟨b, hb, hcorr⟩ := F1EvCorrList.getElem_corr h i ha
    have ha2 : evs'[i]? = some a' := ha'
    rw [hb] at ha2
    simp only [Option.some.injEq] at ha2
    subst ha2
    exact hcorr

/-- Corresponding executions show the same wall time at every event. -/
theorem f1_wallAt_corr {x y : Execution} (hsize : x.size = y.size)
    (htick : ∀ i, (x.event i).bind Ev.tickOf = (y.event i).bind Ev.tickOf)
    (hhas : ∀ i, (x.event i).any Ev.hasTick = (y.event i).any Ev.hasTick)
    (hctx : ∀ i, (x.event i).elim 0 Ev.ctx = (y.event i).elim 0 Ev.ctx)
    (wall : List (Ctx × Nat) → Nat) (i : Nat) :
    x.wallAt wall i = y.wallAt wall i := by
  have hsearch : ((List.range x.size).filter fun j => i ≤ j ∧
        ((x.event j).bind Ev.tickOf).any fun p => p.1 = (x.event i).elim 0 Ev.ctx) =
      ((List.range y.size).filter fun j => i ≤ j ∧
        ((y.event j).bind Ev.tickOf).any fun p => p.1 = (y.event i).elim 0 Ev.ctx) := by
    rw [hsize]
    apply f1_filter_congr
    intro j _
    simp only [htick j, hctx i]
  have hm : (if (x.event i).any Ev.hasTick then
        (((List.range x.size).filter fun j => i ≤ j ∧
          ((x.event j).bind Ev.tickOf).any fun p => p.1 = (x.event i).elim 0 Ev.ctx).head?.map
            (· + 1)).getD i else i) =
      (if (y.event i).any Ev.hasTick then
        (((List.range y.size).filter fun j => i ≤ j ∧
          ((y.event j).bind Ev.tickOf).any fun p => p.1 = (y.event i).elim 0 Ev.ctx).head?.map
            (· + 1)).getD i else i) := by
    rw [hhas i, hsearch]
  have htime : ∀ m, x.timelineBefore m = y.timelineBefore m := by
    intro m
    simp only [Execution.timelineBefore]
    exact f1_filterMap_congr (fun j _ => htick j)
  simp only [Execution.wallAt, hm, htime]

/-- The observations and inputs of corresponding executions agree at level `ℓ` when the
    payload map fixes flowing payloads, questions and labels: at literal-form events the
    observation functions do not read either execution. -/
theorem f1_obs_corr {φ : Msg → Msg} {ℓ : Nat}
    (hφflows : ∀ m, Flows m.label ℓ → (φ m).payload = m.payload)
    (hφqid : ∀ m, (φ m).qid = m.qid) (hφlabel : ∀ m, (φ m).label = m.label)
    {x y : Execution} (hsize : x.size = y.size)
    (htick : ∀ i, (x.event i).bind Ev.tickOf = (y.event i).bind Ev.tickOf)
    (hhas : ∀ i, (x.event i).any Ev.hasTick = (y.event i).any Ev.hasTick)
    (hctx : ∀ i, (x.event i).elim 0 Ev.ctx = (y.event i).elim 0 Ev.ctx)
    (hxev : ∀ i, i < x.size → ∃ a, x.event i = some a)
    (hyev : ∀ i, i < y.size → ∃ a, y.event i = some a)
    (hformx : ∀ i a, x.event i = some a → F1EvForm2 a)
    (hformy : ∀ i a, y.event i = some a → F1EvForm2 a)
    (hcorrEv : ∀ (i : Nat) {a a' : Ev}, x.event i = some a → y.event i = some a' →
      F1EvCorr φ a a')
    (hw : Hw) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (release : Ctx → Nat → Bool)
    (level : Nat → Nat) (isolated : Nat → Bool) :
    x.lowOutputs hw outside conf clearance release level isolated ℓ =
      y.lowOutputs hw outside conf clearance release level isolated ℓ ∧
    x.lowInputs outside hw.wall isolated ℓ = y.lowInputs outside hw.wall isolated ℓ := by
  have hwall : ∀ i, x.wallAt hw.wall i = y.wallAt hw.wall i :=
    fun i => f1_wallAt_corr hsize htick hhas hctx hw.wall i
  have hper : ∀ i, i < x.size →
      ((x.obsOf hw outside conf clearance release ℓ i (x.event i)).toList.map
          (fun o => (o, x.wallAt hw.wall i)) ++
        (x.viewOf outside level ℓ i).toList.map (fun o => (o, x.timeAt hw.wall isolated i))) =
      ((y.obsOf hw outside conf clearance release ℓ i (y.event i)).toList.map
          (fun o => (o, y.wallAt hw.wall i)) ++
        (y.viewOf outside level ℓ i).toList.map (fun o => (o, y.timeAt hw.wall isolated i))) ∧
      (x.inputOf outside ℓ i (x.event i)).map (fun o => (o, x.wallAt hw.wall i)) =
        (y.inputOf outside ℓ i (y.event i)).map (fun o => (o, y.wallAt hw.wall i)) := by
    intro i hi
    obtain ⟨a, ha⟩ := hxev i hi
    obtain ⟨a', ha'⟩ := hyev i (by omega)
    have hcorr : F1EvCorr φ a a' := hcorrEv i ha ha'
    have hform : F1EvForm2 a := hformx i a ha
    have hobs : x.obsOf hw outside conf clearance release ℓ i (x.event i) =
        y.obsOf hw outside conf clearance release ℓ i (y.event i) := by
      rw [ha, ha']
      rcases hcorr with ⟨c, m, rfl, rfl⟩ | ⟨rfl, hnot⟩
      · simp only [Execution.obsOf]
      · rcases hform with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · exact ((hnot c0 ⟨m0.qid, m0.label, m0.payload⟩) rfl).elim
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
    have hview : x.viewOf outside level ℓ i = none ∧ y.viewOf outside level ℓ i = none := by
      have hvn : ∀ {z : Execution} {a0 : Ev}, z.event i = some a0 → F1EvForm2 a0 →
          z.viewOf outside level ℓ i = none := by
        intro z a0 hz0 hform0
        simp only [Execution.viewOf, hz0]
        rcases hform0 with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩ <;> simp only [Execution.viewOf]
      refine ⟨hvn ha hform, hvn ha' ?_⟩
      rcases hcorr with ⟨c0, m0, rfl, rfl⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, _, rfl⟩)))
      · exact hform
    have hinput : x.inputOf outside ℓ i (x.event i) = y.inputOf outside ℓ i (y.event i) := by
      rw [ha, ha']
      rcases hcorr with ⟨c, m, rfl, rfl⟩ | ⟨rfl, hnot⟩
      · simp only [Execution.inputOf, AB.toMessage, hφlabel, hφqid]
        split_ifs with h1 h2
        · simp only [hφflows m h1]
        · exact absurd h1 h2
        · exact absurd h2 h1
        · rfl
      · rcases hform with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · exact ((hnot c0 ⟨m0.qid, m0.label, m0.payload⟩) rfl).elim
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
        · simp only [Execution.obsOf]
    have hview : x.viewOf outside level ℓ i = none ∧ y.viewOf outside level ℓ i = none := by
      have hvn : ∀ {z : Execution} {a0 : Ev}, z.event i = some a0 → F1EvForm2 a0 →
          z.viewOf outside level ℓ i = none := by
        intro z a0 hz0 hform0
        simp only [Execution.viewOf, hz0]
        rcases hform0 with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩ <;> simp only [Execution.viewOf]
      refine ⟨hvn ha hform, hvn ha' ?_⟩
      rcases hcorr with ⟨c0, m0, rfl, rfl⟩ | ⟨rfl, -⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c0, _, rfl⟩)))
      · exact hform
    have hinput : x.inputOf outside ℓ i (x.event i) = y.inputOf outside ℓ i (y.event i) := by
      rw [ha, ha']
      rcases hcorr with ⟨c, m, rfl, rfl⟩ | ⟨rfl, hnot⟩
      · by_cases hfl : Flows m.label ℓ
        · have e1 : (φ m).payload = m.payload := hφflows m hfl
          simp only [Execution.inputOf, AB.toMessage, hφlabel, hφqid, e1]
          split
          · split
            · rfl
            · rename_i hneg
              rw [hφlabel] at hneg
              exact absurd hfl hneg
          · rename_i hpos
            rw [hφlabel] at hpos
            exact absurd hpos hfl
        · simp only [Execution.inputOf, AB.toMessage, hφlabel]
          split
          · rename_i hpos
            exact absurd hpos hfl
          · split
            · rename_i hpos2
              exact absurd hpos2 hfl
            · rfl
      · rcases hform with ⟨c0, m0, ch, rel, aa, rfl⟩ | ⟨c0, d0, rd, rfl⟩ | ⟨c0, cell, w, rfl⟩ |
          ⟨c0, m0, rfl⟩ | rfl | ⟨l, rfl⟩ | ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ |
          ⟨l, v, rfl⟩ | ⟨c0, pc, r0, v0, cap, rfl⟩
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
        · exact ((hnot c0 ⟨m0.qid, m0.label, m0.payload⟩) rfl).elim
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
        · simp only [Execution.inputOf]
    exact ⟨by simp only [hobs, hview.1, hview.2, hwall i, Option.toList_none, List.map_nil, List.append_nil], by rw [hinput, hwall i]⟩
  constructor
  · simp only [Execution.lowOutputs, hsize]
    exact f1_flatMap_congr (fun i hi => (hper i (by have hi2 := List.mem_range.mp hi; omega)).1)
  · simp only [Execution.lowInputs, hsize]
    exact f1_filterMap_congr (fun i hi => (hper i (by have hi2 := List.mem_range.mp hi; omega)).2)

/-- The mate execution in a correspondence with the zeroing payload map is secret-free at
    `ℓ`, given it holds no access event. -/
theorem f1_secretsZero_corr {ℓ : Nat} {evs evs' : List Ev} {dom : Ctx → Nat}
    {dur : Option (Nat × Nat)} (h : F1EvCorrList (F1ZeroMsg ℓ) evs evs')
    (hacc : ∀ (i : Nat) (hh : Handle) (e : Event) (a : Option Nat) (d : Nat),
      (Execution.ofList evs' dom dur).event i ≠ some (.access hh e a d))
    (outside : Ctx → Bool) :
    (Execution.ofList evs' dom dur).SecretsZero outside ℓ := by
  refine ⟨?_, ?_⟩
  · intro i c m' hev hnot
    have hev2 : evs'[i]? = some (.recv c m') := hev
    obtain ⟨a, ha, hcorr⟩ : ∃ a, evs[i]? = some a ∧ F1EvCorr (F1ZeroMsg ℓ) a (.recv c m') := by
      have hlen : evs.length = evs'.length := F1EvCorrList.length_eq h
      have hi : i < evs'.length := List.getElem?_eq_some_iff.mp hev2 |>.1
      have ha : evs[i]? = some evs[i] := List.getElem?_eq_getElem (by omega)
      obtain ⟨a', ha', hcorr⟩ := F1EvCorrList.getElem_corr h i ha
      rw [hev2] at ha'
      simp only [Option.some.injEq] at ha'
      subst ha'
      exact ⟨evs[i], ha, hcorr⟩
    rcases hcorr with ⟨c0, m0, rfl, h2⟩ | ⟨h2, hnot2⟩
    · simp only [Ev.recv.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      have hnot' : ¬ Flows m0.label ℓ := by
        have h3 : (AB.toMessage (F1ZeroMsg ℓ m0)).label = m0.label := f1ZeroMsg_label
        rwa [h3] at hnot
      show (F1ZeroMsg ℓ m0).payload = 0
      simp only [F1ZeroMsg, if_neg hnot']
    · exact ((hnot2 c ⟨m'.qid, m'.label, m'.payload⟩) h2.symm).elim
  · intro i hh e a d hev _ _ _
    exact absurd hev (hacc i hh e a d)

end Gabbro.Core.Goal.M1.FamA
