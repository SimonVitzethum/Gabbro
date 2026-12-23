module

public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Proofs.AB.Inv.Last
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  The reading of a code run that keeps A's guarantees is a well-formed run of B: every synchronisation edge of
  the reading goes forward in the list. A read names an earlier event; a spawned
  context acts only after its spawn in the same start, because a context of the program is spawned once per
  start (confinement) and a crash leaves only context 0 started and no outside
  party is started; a join of a context comes after its end, because a context ends once and is joined only
  once it has ended. Every other edge is a hand-over, which goes forward by construction.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A read of the reading names an event read before it. -/
theorem readStep_rf_lt {s : State} {evs : List Ev} {r : Step} {h : Handle} {e : Event} {a : Option Nat}
    {d i : Nat} (hr : readStep s evs r = .access h e a d) (hi : e.rf = some i) : i < evs.length := by
  cases r with
  | access c via ev authBy dur =>
    cases hr
    have hi' : (if ev.kind = .write then none else visibleUpdate s.durRegion evs ev.loc) = some i := hi
    split at hi'
    · cases hi'
    · rw [visibleUpdate_eq] at hi'
      exact (lastWhere_some hi').1
  | _ => cases hr

theorem readStep_spawn {s : State} {evs : List Ev} {r : Step} {c c' : Ctx} {d : Nat}
    (hr : readStep s evs r = .spawn c c' d) : r = .spawn c c' d := by
  cases r with
  | spawn => cases hr; rfl
  | _ => cases hr

theorem readStep_endCtx {s : State} {evs : List Ev} {r : Step} {c : Ctx}
    (hr : readStep s evs r = .endCtx c shp) : r = .endCtx c shp := by
  cases r with
  | endCtx => cases hr; rfl
  | _ => cases hr

theorem readStep_join {s : State} {evs : List Ev} {r : Step} {c c' : Ctx}
    (hr : readStep s evs r = .join c c') : r = .join c c' := by
  cases r with
  | join => cases hr; rfl
  | _ => cases hr

/-- The reading of a step is the hardware's exactly when the step is. -/
theorem readStep_ofHw {s : State} {evs : List Ev} {r : Step} : (readStep s evs r).ofHw = r.ofHw := by
  cases r <;> rfl

/-- A faithful step is read as an event of the same context. -/
theorem readStep_ctx {s : State} {evs : List Ev} {r : Step} (hf : faithfulAt s r) :
    (readStep s evs r).ctx = r.ctx := by
  cases r with
  | access c via ev authBy dur => exact hf.1
  | devWrite c via ev => exact hf.1
  | _ => rfl

theorem apply_started_zero (s : State) (r : Step) (hres : ∀ snap : Snap, r ≠ .restore snap)
    (h : s.started 0 = true) : (Step.apply s r).started 0 = true := by
  cases r with
  | spawn a c' d =>
    show (if (0 : Ctx) = c' then true else s.started 0) = true
    split
    · rfl
    · exact h
  | crash => rfl
  | crashWarm => rfl
  | restore snap => exact absurd rfl (hres snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      simp only [Step.apply, hf]
      exact h
    | some p0 =>
      obtain ⟨c1, e1⟩ := p0
      simp only [Step.apply, hf]
      exact h
  | _ => exact h

theorem after_take_succ_fw (s₀ : State) (run : Run) {n : Nat} (hn : n < run.length) :
    s₀.after (run.take (n + 1)) = Step.apply (s₀.after (run.take n)) run[n] := by
  rw [List.take_succ, List.getElem?_eq_getElem hn, Option.toList_some]
  show List.foldl Step.apply s₀ (run.take n ++ [run[n]]) = _
  rw [List.foldl_append]
  rfl

/-- A context started at `a` is still started at `b`, or a crash lies between. -/
theorem started_until {s₀ : State} {run : Run} {c : Ctx} {a : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (ha : (s₀.after (run.take a)).started c = true) :
    ∀ b, a ≤ b → b ≤ run.length →
      (s₀.after (run.take b)).started c = true ∨ ∃ k, a ≤ k ∧ k < b ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
  intro b
  induction b with
  | zero =>
    intro hab _
    have h0 : a = 0 := by omega
    subst h0
    exact Or.inl ha
  | succ b ih =>
    intro hab hb
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · rw [← heq]
      exact Or.inl ha
    · have hbl : b < run.length := by omega
      rcases ih (by omega) (by omega) with hs | ⟨k, h1, h2, h3⟩
      · rw [after_take_succ_fw s₀ run hbl]
        by_cases hr : run[b] = .crash ∨ run[b] = .crashWarm
        · refine Or.inr ⟨b, by omega, by omega, ?_⟩
          rw [List.getElem?_eq_getElem hbl]
          rcases hr with hr | hr
          · exact Or.inl (by rw [hr])
          · exact Or.inr (by rw [hr])
        · exact Or.inl (apply_started _ (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h))
            (fun snap heq => hres snap (heq ▸ List.getElem_mem hbl)) hs)
      · exact Or.inr ⟨k, h1, by omega, h3⟩

theorem apply_ended {s : State} {c : Ctx} (r : Step) (hc : r ≠ .crash) (hcw : r ≠ .crashWarm)
    (hres : ∀ snap : Snap, r ≠ .restore snap) (h : s.ended c = true) :
    (Step.apply s r).ended c = true := by
  cases r with
  | endCtx c' =>
    show (if c = c' then true else s.ended c) = true
    split
    · rfl
    · exact h
  | preempt c₀ c' =>
    show (if c = c' then true else s.ended c) = true
    split
    · rfl
    · exact h
  | crash => exact absurd rfl hc
  | crashWarm => exact absurd rfl hcw
  | restore snap => exact absurd rfl (hres snap)
  | drainDev l =>
    cases hf : s.devPending.find? (fun p => p.2.2.loc = l) with
    | none =>
      simp only [Step.apply, hf]
      exact h
    | some p0 =>
      obtain ⟨c1, e1⟩ := p0
      simp only [Step.apply, hf]
      exact h
  | _ => exact h

/-- A context that has ended stays ended until a crash. -/
theorem crash_between_of_ended {s₀ : State} {run : Run} {c : Ctx} {j : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run)
    (hj : (s₀.after (run.take j)).ended c = true) :
    ∀ d, j + d ≤ run.length → (s₀.after (run.take (j + d))).ended c = false →
      ∃ k, j ≤ k ∧ k < j + d ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm) := by
  intro d
  induction d with
  | zero =>
    intro _ h
    rw [Nat.add_zero, hj] at h
    cases h
  | succ d ih =>
    intro hl h
    have hnl : j + d < run.length := by omega
    by_cases hc : run[j + d]? = some .crash ∨ run[j + d]? = some .crashWarm
    · exact ⟨j + d, by omega, by omega, hc⟩
    · have hprev : (s₀.after (run.take (j + d))).ended c = false := by
        cases he : (s₀.after (run.take (j + d))).ended c with
        | false => rfl
        | true =>
          rw [show j + (d + 1) = (j + d) + 1 by omega, after_take_succ_fw s₀ run hnl] at h
          rw [apply_ended _ (fun hr => hc (Or.inl (by rw [List.getElem?_eq_getElem hnl, hr])))
            (fun hr => hc (Or.inr (by rw [List.getElem?_eq_getElem hnl, hr])))
            (fun snap heq => hres snap (heq ▸ List.getElem_mem hnl)) he] at h
          cases h
      obtain ⟨k, h1, h2, h3⟩ := ih (by omega) hprev
      exact ⟨k, h1, by omega, h3⟩

/-- The event at an index of the reading is the reading of the step at that index. -/
theorem reading_at {s₀ : State} {run : Run} {k : Nat} {e : Ev} (h : (readRun s₀ [] run)[k]? = some e) :
    ∃ hk : k < run.length, e = readStep (s₀.after (run.take k)) (readRun s₀ [] (run.take k)) run[k] := by
  by_cases hk : k < run.length
  · rw [readRun_get s₀ run k hk] at h
    exact ⟨hk, (Option.some.inj h).symm⟩
  · rw [readRun_get_none s₀ run k (by omega)] at h
    cases h

theorem allSteps_at {P : State → Step → Prop} {s₀ : State} {run : Run} {k : Nat} (h : AllSteps s₀ run P)
    (hk : k < run.length) : P (s₀.after (run.take k)) run[k] :=
  h k run[k] (List.getElem?_eq_getElem hk)

theorem readRun_take_length (s₀ : State) (run : Run) {k : Nat} (hk : k ≤ run.length) :
    (readRun s₀ [] (run.take k)).length = k := by
  rw [readRun_length, List.length_take]
  simp only [List.length_nil]
  omega

/-- The context of a step of a crash-free code run is a started context of the program or an outside party. -/
theorem origin_ctx {decl : Decl} {hw : Hw} {s : State} {r : Step} (h : Origin decl hw s r) (hr : r ≠ .crash)
    (hf : r.ctx ≠ 0) :
    s.started r.ctx = true ∨ decl.outside r.ctx = true := by
  rcases h with ⟨c, hs, _, _, hc, _⟩ | ho | ⟨hT, hTb⟩
  · rw [hc]
    exact Or.inl hs
  · cases r with
    | recv c m => exact Or.inl ho.1
    | access c cap ev a dur => exact Or.inr ho.1
    | crash => exact absurd rfl hr
    | fault l v => exact absurd rfl hf
    | writeBack l => exact absurd rfl hf
    | alloc c base size label kind purpose dur layout exec shp => exact Or.inr ho.1
    | allocFresh c base size label kind purpose dur layout exec shp content => exact Or.inr ho.1
    | resetDev d => exact Or.inl ho.2
    | grant c d cap a => exact Or.inr ho.1
    | share c d cap => exact Or.inr ho.1
    | preempt c c' => exact Or.inr ho.1
    | devWrite c cap ev => exact Or.inr ho.1
    | flushDev c loc gen => exact Or.inr ho
    | drainDev l => exact absurd rfl hf
    | drainDevTo _ _ _ _ => exact absurd rfl hf
    | undRead l => exact absurd rfl hf
    | undWrite l v => exact absurd rfl hf
    | undReg c _ r v _ npc => exact (ho : False).elim
    | copyOut l => exact absurd rfl hf
    | physObs l => exact absurd rfl hf
    | restore snap => exact absurd rfl hf
    | crashWarm => exact absurd rfl hf
    | aliasPage _ _ _ => exact absurd rfl hf
    | undRegRead _ _ _ => exact absurd rfl hf
    | physObsCF _ _ _ => exact absurd rfl hf
    | hwFlip _ _ => exact absurd rfl hf
    | fork _ => exact absurd rfl hf
    | _ => exact (ho : False).elim
  · cases r with
    | tick c d => exact Or.inl (hTb.1 c rfl).1
    | touch c _ _ => exact Or.inl (hTb.1 c rfl).1
    | spec c _ _ _ _ => exact Or.inl (hTb.1 c rfl).1
    | noise _ => exact absurd rfl hf
    | clockJump _ _ => exact absurd rfl hf
    | _ => cases hT

/-- Every synchronisation edge of the reading of a code run that keeps confinement, outside clearance and
    faithfulness goes forward. -/
theorem reading_sw_forward {decl : Decl} {hw : Hw} {s₀ : State} {run : Run} (dom : Ctx → Nat)
    (horig : AllSteps s₀ run (Origin decl hw)) (h0 : s₀.started 0 = true)
    (hconf : Confinement s₀ run) (hout : OutsideCleared decl hw s₀ run) (hf : Faithful s₀ run) :
    ∀ i j, Sw (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)) i j → i < j := by
  intro i j hsw
  rcases hsw with ⟨_, _, _, _, h2, e2, a2, d2, _, hj, _, _, _, hrf, _, hij⟩ | hh |
    ⟨c, c', d, e, hij, hi, hj, hctx, _⟩ |
    ⟨c, c', _shp, hi, hj, hij⟩ | ⟨hlt, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hij, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hij, _, _, _⟩ | ⟨_, _, _, hn, -⟩ | ⟨_, _, _, _, _, hn2⟩ |
    ⟨_, _, _, _, _, _, _, _, hij, _⟩
  · exact hij
  · exact hh.1
  · exact hij
  · exact hij
  · exact hlt
  · exact hij
  · exact hij
  · exact hij
  · exact hij
  · exact hn.2.2.2.1
  · exact hn2.2.2.2.1
  · exact hij

/-- The reading of a code run that keeps confinement, outside clearance and faithfulness is a well-formed run
    of B. -/
theorem reading_wf {decl : Decl} {hw : Hw} {s₀ : State} {run : Run} (dom : Ctx → Nat)
    (horig : AllSteps s₀ run (Origin decl hw)) (h0 : s₀.started 0 = true)
    (hconf : Confinement s₀ run) (hout : OutsideCleared decl hw s₀ run) (hf : Faithful s₀ run) :
    (Execution.ofList (readRun s₀ [] run) dom dR (ua0 := ua)).WellFormed :=
  ofList_wf _ _ (reading_sw_forward (dR := dR) dom horig h0 hconf hout hf)

end Gabbro.Core.AB
