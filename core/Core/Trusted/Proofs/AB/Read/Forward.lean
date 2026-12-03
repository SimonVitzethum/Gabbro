module

public import Core.Trusted.Proofs.AB.Read.Facts
public import Core.Trusted.Proofs.AB.Inv.Last
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon

/-
  The reading of a code run that keeps A's guarantees is a well-formed run of B: every synchronisation edge of
  the reading goes forward in the list. A read names an earlier event; a spawned
  context acts only after its spawn, because a context of the program runs once (confinement) and no outside
  party is started; a join of a context comes after its end, because a context ends once and is joined only
  once it has ended. Every other edge is a hand-over, which goes forward by construction.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A read of the reading names an event read before it. -/
theorem readStep_rf_lt {s : State} {evs : List Ev} {r : Step} {h : Handle} {e : Event} {a : Option Nat}
    {d i : Nat} (hr : readStep s evs r = .access h e a d) (hi : e.rf = some i) : i < evs.length := by
  cases r with
  | access c via ev authBy dur =>
    cases hr
    have hi' : (if ev.kind = .write then none else visibleUpdate evs ev.loc) = some i := hi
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
    (hr : readStep s evs r = .endCtx c) : r = .endCtx c := by
  cases r with
  | endCtx => cases hr; rfl
  | _ => cases hr

theorem readStep_join {s : State} {evs : List Ev} {r : Step} {c c' : Ctx}
    (hr : readStep s evs r = .join c c') : r = .join c c' := by
  cases r with
  | join => cases hr; rfl
  | _ => cases hr

/-- A faithful step is read as an event of the same context. -/
theorem readStep_ctx {s : State} {evs : List Ev} {r : Step} (hf : faithfulAt s r) :
    (readStep s evs r).ctx = r.ctx := by
  cases r with
  | access c via ev authBy dur => exact hf.1
  | _ => rfl

theorem apply_started {s : State} {c : Ctx} (r : Step) (h : s.started c = true) :
    (Step.apply s r).started c = true := by
  cases r with
  | spawn a c' d =>
    show (if c = c' then true else s.started c) = true
    split
    · rfl
    · exact h
  | _ => exact h

theorem apply_ended {s : State} {c : Ctx} (r : Step) (h : s.ended c = true) :
    (Step.apply s r).ended c = true := by
  cases r with
  | endCtx c' =>
    show (if c = c' then true else s.ended c) = true
    split
    · rfl
    · exact h
  | _ => exact h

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
    (hf : ∀ l v, r ≠ .fault l v) :
    s.started r.ctx = true ∨ decl.outside r.ctx = true := by
  rcases h with ⟨c, hs, _, _, hc, _⟩ | ho
  · rw [hc]
    exact Or.inl hs
  · cases r with
    | recv c m => exact Or.inl ho
    | access c cap ev a dur => exact Or.inr ho.1
    | crash => exact absurd rfl hr
    | fault l v => exact absurd rfl (hf l v)
    | alloc c base size label kind purpose dur layout exec => exact Or.inr ho.1
    | grant c d cap a => exact Or.inr ho.1
    | share c d cap => exact Or.inr ho.1
    | _ => exact (ho : False).elim

/-- Every synchronisation edge of the reading of a code run that keeps confinement, outside clearance and
    faithfulness goes forward. -/
theorem reading_sw_forward {decl : Decl} {hw : Hw} {s₀ : State} {run : Run} (dom : Ctx → Nat)
    (horig : AllSteps s₀ run (Origin decl hw)) (h0 : s₀.started 0 = true)
    (hconf : Confinement s₀ run) (hout : OutsideCleared decl s₀ run) (hf : Faithful s₀ run) :
    ∀ i j, Sw (Execution.ofList (readRun s₀ [] run) dom) i j → i < j := by
  intro i j hsw
  rcases hsw with ⟨_, _, _, _, h2, e2, a2, d2, _, hj, _, _, _, hrf⟩ | hh | ⟨c, c', d, e, hi, hj, hctx⟩ |
    ⟨c, c', hi, hj⟩
  · have hj' : (readRun s₀ [] run)[j]? = some (.access h2 e2 a2 d2) := hj
    obtain ⟨hk, he⟩ := reading_at hj'
    have hlt := readStep_rf_lt he.symm hrf
    rw [readRun_take_length s₀ run (Nat.le_of_lt hk)] at hlt
    exact hlt
  · exact hh.1
  · have hi' : (readRun s₀ [] run)[i]? = some (.spawn c c' d) := hi
    have hj' : (readRun s₀ [] run)[j]? = some e := hj
    obtain ⟨hki, hei⟩ := reading_at hi'
    obtain ⟨hkj, hej⟩ := reading_at hj'
    have hri := readStep_spawn hei.symm
    have hconfi := allSteps_at hconf hki
    have houti := allSteps_at hout hki
    rw [hri] at hconfi houti
    have hnot : (s₀.after (run.take i)).started c' = false := hconfi
    have hnout : decl.outside c' = false := houti
    have hctxj : run[j].ctx = c' := by
      rw [← hctx, hej, readStep_ctx (allSteps_at hf hkj)]
    have hcj : (s₀.after (run.take j)).started c' = true ∨ decl.outside c' = true := by
      by_cases hcr : run[j] = .crash ∨ ∃ l v, run[j] = .fault l v
      · have hc0 : c' = 0 := by
          rcases hcr with h | ⟨l, v, h⟩ <;> rw [h] at hctxj <;> exact hctxj.symm
        rw [hc0]
        exact Or.inl (after_take_mono (Q := fun s => s.started 0 = true) (fun s r h => apply_started r h)
          s₀ run (Nat.zero_le j) h0)
      · have hcj := origin_ctx (allSteps_at horig hkj) (fun h => hcr (Or.inl h))
          (fun l v h => hcr (Or.inr ⟨l, v, h⟩))
        rwa [hctxj] at hcj
    apply Nat.lt_of_not_le
    intro hji
    rcases hcj with hs | ho
    · have hsi := after_take_mono (Q := fun s => s.started c' = true) (fun s r h => apply_started r h)
        s₀ run hji hs
      rw [hnot] at hsi
      cases hsi
    · rw [hnout] at ho
      cases ho
  · have hi' : (readRun s₀ [] run)[i]? = some (.endCtx c') := hi
    have hj' : (readRun s₀ [] run)[j]? = some (.join c c') := hj
    obtain ⟨hki, hei⟩ := reading_at hi'
    obtain ⟨hkj, hej⟩ := reading_at hj'
    have hri := readStep_endCtx hei.symm
    have hrj := readStep_join hej.symm
    have hoi := allSteps_at horig hki
    have hoj := allSteps_at horig hkj
    rw [hri] at hoi
    rw [hrj] at hoj
    have hendi : (s₀.after (run.take i)).ended c' = false := by
      rcases hoi with ⟨c0, _, hend, _, hc, _⟩ | ho
      · have hc' : c' = c0 := hc
        rw [hc']
        exact hend
      · exact (ho : False).elim
    have hendj : (s₀.after (run.take j)).ended c' = true := by
      rcases hoj with ⟨_, _, _, _, _, hp, _⟩ | ho
      · exact hp
      · exact (ho : False).elim
    apply Nat.lt_of_not_le
    intro hji
    have hei' := after_take_mono (Q := fun s => s.ended c' = true) (fun s r h => apply_ended r h) s₀ run hji hendj
    rw [hendi] at hei'
    cases hei'

/-- The reading of a code run that keeps confinement, outside clearance and faithfulness is a well-formed run
    of B. -/
theorem reading_wf {decl : Decl} {hw : Hw} {s₀ : State} {run : Run} (dom : Ctx → Nat)
    (horig : AllSteps s₀ run (Origin decl hw)) (h0 : s₀.started 0 = true)
    (hconf : Confinement s₀ run) (hout : OutsideCleared decl s₀ run) (hf : Faithful s₀ run) :
    (Execution.ofList (readRun s₀ [] run) dom).WellFormed :=
  ofList_wf _ _ (reading_sw_forward dom horig h0 hconf hout hf)

end Gabbro.Core.AB
