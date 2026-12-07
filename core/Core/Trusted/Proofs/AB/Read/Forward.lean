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

variable {dR : Option (Nat × Nat)}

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
    (hr : readStep s evs r = .endCtx c) : r = .endCtx c := by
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
  | _ => rfl

theorem apply_started_zero (s : State) (r : Step) (h : s.started 0 = true) : (Step.apply s r).started 0 = true := by
  cases r with
  | spawn a c' d =>
    show (if (0 : Ctx) = c' then true else s.started 0) = true
    split
    · rfl
    · exact h
  | crash => rfl
  | _ => exact h

theorem after_take_succ_fw (s₀ : State) (run : Run) {n : Nat} (hn : n < run.length) :
    s₀.after (run.take (n + 1)) = Step.apply (s₀.after (run.take n)) run[n] := by
  rw [List.take_succ, List.getElem?_eq_getElem hn, Option.toList_some]
  show List.foldl Step.apply s₀ (run.take n ++ [run[n]]) = _
  rw [List.foldl_append]
  rfl

/-- A context started at `a` is still started at `b`, or a crash lies between. -/
theorem started_until {s₀ : State} {run : Run} {c : Ctx} {a : Nat} (ha : (s₀.after (run.take a)).started c = true) :
    ∀ b, a ≤ b → b ≤ run.length →
      (s₀.after (run.take b)).started c = true ∨ ∃ k, a ≤ k ∧ k < b ∧ run[k]? = some .crash := by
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
        by_cases hr : run[b] = .crash
        · exact Or.inr ⟨b, by omega, by omega, by rw [List.getElem?_eq_getElem hbl, hr]⟩
        · exact Or.inl (apply_started _ hr hs)
      · exact Or.inr ⟨k, h1, by omega, h3⟩

theorem apply_ended {s : State} {c : Ctx} (r : Step) (hc : r ≠ .crash) (h : s.ended c = true) :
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
  | _ => exact h

/-- A context that has ended stays ended until a crash. -/
theorem crash_between_of_ended {s₀ : State} {run : Run} {c : Ctx} {j : Nat}
    (hj : (s₀.after (run.take j)).ended c = true) :
    ∀ d, j + d ≤ run.length → (s₀.after (run.take (j + d))).ended c = false →
      ∃ k, j ≤ k ∧ k < j + d ∧ run[k]? = some .crash := by
  intro d
  induction d with
  | zero =>
    intro _ h
    rw [Nat.add_zero, hj] at h
    cases h
  | succ d ih =>
    intro hl h
    have hnl : j + d < run.length := by omega
    by_cases hc : run[j + d]? = some .crash
    · exact ⟨j + d, by omega, by omega, hc⟩
    · have hprev : (s₀.after (run.take (j + d))).ended c = false := by
        cases he : (s₀.after (run.take (j + d))).ended c with
        | false => rfl
        | true =>
          rw [show j + (d + 1) = (j + d) + 1 by omega, after_take_succ_fw s₀ run hnl] at h
          rw [apply_ended _ (fun hr => hc (by rw [List.getElem?_eq_getElem hnl, hr])) he] at h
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
    | alloc c base size label kind purpose dur layout exec => exact Or.inr ho.1
    | grant c d cap a => exact Or.inr ho.1
    | share c d cap => exact Or.inr ho.1
    | _ => exact (ho : False).elim
  · cases r with
    | tick c d => exact Or.inl (hTb.1 c rfl).1
    | touch c _ _ => exact Or.inl (hTb.1 c rfl).1
    | spec c _ _ _ _ => exact Or.inl (hTb.1 c rfl).1
    | noise _ _ => exact absurd rfl hf
    | _ => cases hT

/-- Every synchronisation edge of the reading of a code run that keeps confinement, outside clearance and
    faithfulness goes forward. -/
theorem reading_sw_forward {decl : Decl} {hw : Hw} {s₀ : State} {run : Run} (dom : Ctx → Nat)
    (horig : AllSteps s₀ run (Origin decl hw)) (h0 : s₀.started 0 = true)
    (hconf : Confinement s₀ run) (hout : OutsideCleared decl s₀ run) (hf : Faithful s₀ run) :
    ∀ i j, Sw (Execution.ofList (readRun s₀ [] run) dom dR) i j → i < j := by
  intro i j hsw
  rcases hsw with ⟨_, _, _, _, h2, e2, a2, d2, _, hj, _, _, _, hrf⟩ | hh | ⟨c, c', d, e, hi, hj, hctx, hnocr⟩ |
    ⟨c, c', hi, hj, hnocrj⟩ | ⟨hlt, _⟩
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
    have h0i : (s₀.after (run.take i)).started 0 = true :=
      after_take_mono (Q := fun s => s.started 0 = true) (fun s r h => apply_started_zero s r h) s₀ run (Nat.zero_le i) h0
    have hc'0 : c' ≠ 0 := fun h => by rw [h, h0i] at hnot; cases hnot
    have hncr : run[j] ≠ .crash := fun h => hc'0 (by rw [← hctxj, h]; rfl)
    have hcj := origin_ctx (allSteps_at horig hkj) hncr (fun h => hc'0 (by rw [← hctxj]; exact h))
    rw [hctxj] at hcj
    apply Nat.lt_of_not_le
    intro hji
    rcases hcj with hs | ho
    · rcases Nat.eq_or_lt_of_le hji with heq | hlt
      · subst heq
        rw [hnot] at hs
        cases hs
      · rcases started_until hs i (Nat.le_of_lt hlt) (Nat.le_of_lt hki) with hs' | ⟨k, hk1, hk2, hk3⟩
        · rw [hnot] at hs'
          cases hs'
        · have hkl : k < run.length := by omega
          have hjk : j ≠ k := fun h => by
            subst h
            rw [List.getElem?_eq_getElem hkl] at hk3
            exact hncr (Option.some.inj hk3)
          have hrk : run[k] = .crash := Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hk3)
          have hkR : (readRun s₀ [] run)[k]? = some .crash := by
            rw [readRun_get s₀ run k hkl, hrk]
            rfl
          exact hnocr ⟨k, hkR, ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨e, hj'⟩, hkR⟩)))⟩,
            ⟨hk2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkR, _, hi'⟩)))))))⟩⟩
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
      rcases hoi with ⟨c0, _, hend, _, hc, _⟩ | ho | ⟨ht, _⟩
      · have hc' : c' = c0 := hc
        rw [hc']
        exact hend
      · exact (ho : False).elim
      · cases ht
    have hendj : (s₀.after (run.take j)).ended c' = true := by
      rcases hoj with ⟨_, _, _, _, _, hp, _⟩ | ho | ⟨ht, _⟩
      · exact hp
      · exact (ho : False).elim
      · cases ht
    apply Nat.lt_of_not_le
    intro hji
    rcases Nat.lt_or_eq_of_le hji with hlt | heq
    · obtain ⟨k, hjk, hki, hk⟩ := crash_between_of_ended hendj (i - j) (by omega)
        (by rw [show j + (i - j) = i by omega]; exact hendi)
      have hkl : k < run.length := by omega
      have hrk : run[k] = .crash := Option.some.inj ((List.getElem?_eq_getElem hkl).symm.trans hk)
      have hkR : (readRun s₀ [] run)[k]? = some .crash := by
        rw [readRun_get s₀ run k hkl, hrk]
        rfl
      have hjk' : j < k := by
        rcases Nat.lt_or_eq_of_le hjk with h' | h'
        · exact h'
        · subst h'
          rw [hkR] at hj'
          cases hj'
      exact hnocrj ⟨k, hkR, Or.inr ⟨⟨hjk', Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨_, hj'⟩, hkR⟩)))⟩,
        ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hkR, _, hi'⟩)))))))⟩⟩⟩
    · subst heq
      rw [hi'] at hj'
      cases hj'
  · exact hlt

/-- The reading of a code run that keeps confinement, outside clearance and faithfulness is a well-formed run
    of B. -/
theorem reading_wf {decl : Decl} {hw : Hw} {s₀ : State} {run : Run} (dom : Ctx → Nat)
    (horig : AllSteps s₀ run (Origin decl hw)) (h0 : s₀.started 0 = true)
    (hconf : Confinement s₀ run) (hout : OutsideCleared decl s₀ run) (hf : Faithful s₀ run) :
    (Execution.ofList (readRun s₀ [] run) dom dR).WellFormed :=
  ofList_wf _ _ (reading_sw_forward (dR := dR) dom horig h0 hconf hout hf)

end Gabbro.Core.AB
