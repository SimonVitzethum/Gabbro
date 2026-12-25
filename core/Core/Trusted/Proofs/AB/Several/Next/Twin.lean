module

public import Core.Trusted.Proofs.AB.Several.Next.Base
public import Core.Trusted.Proofs.Solo.Next.Carried
public import Core.Trusted.Proofs.Ideal.Later.Carry

/-
  Two executions of B with several contexts that are the same below an index (`Peers`): what an instruction reads at an
  event below the index is the same in both.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A spawn before `i` in happens-before can be moved forward to a last such spawn: happens-before goes forward in
    the index, so the distance to `i` shrinks. -/
theorem spawn_maximal {x : Execution} (hw : x.WellFormed) {c : Ctx} :
    ∀ k i s c0 d', i - s = k → x.event s = some (.spawn c0 c d') → Hb x s i →
      ∃ s' c0' d'', x.event s' = some (.spawn c0' c d'') ∧ Hb x s' i ∧
        ∀ t c1 d''', x.event t = some (.spawn c1 c d''') → Hb x s' t → ¬ Hb x t i := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro i s c0 d' hk hev hb
    by_cases hnext : ∃ t c1 d'', x.event t = some (.spawn c1 c d'') ∧ Hb x s t ∧ Hb x t i
    · obtain ⟨t, c1, d'', hevt, hst, hti⟩ := hnext
      have hst' := hw.hbForward _ _ hst
      have hti' := hw.hbForward _ _ hti
      have hdist : i - t < k := by omega
      exact ih (i - t) hdist i t c1 d'' rfl hevt hti
    · exact ⟨s, c0, d', hev, hb, fun t c1 d'' hevt hst hti => hnext ⟨t, c1, d'', hevt, hst, hti⟩⟩

/-- Where each context is started in its own domain, it stands in it at every event. -/
theorem domain_home {x : Execution} (hw : x.WellFormed) (hs : ∀ i e, x.event i = some e → e.Shared)
    (hd : ∀ s c₁ c d, x.event s = some (.spawn c₁ c d) → d = x.domain0 c) {c : Ctx} {i d : Nat} :
    x.DomainAt c i d ↔ x.domain0 c = d := by
  constructor
  · rintro (⟨_, _, -, h, -⟩ | ⟨-, ⟨s, c₀, h, -, -⟩ | ⟨-, h⟩⟩)
    · exact (hs _ _ h).elim
    · exact (hd s c₀ c d h).symm
    · exact h
  · intro hdom
    refine Or.inr ⟨fun s d' shp _ hev => (hs _ _ hev).elim, ?_⟩
    by_cases hex : ∃ s c0 d', x.event s = some (.spawn c0 c d') ∧ Hb x s i
    · obtain ⟨s, c0, d', hev, hb⟩ := hex
      obtain ⟨s', c0', d'', hev', hb', hmax⟩ := spawn_maximal hw (i - s) i s c0 d' rfl hev hb
      have hdd : d'' = d := (hd s' c0' c d'' hev').trans hdom
      rw [hdd] at hev'
      exact Or.inl ⟨s', c0', hev', hb', hmax⟩
    · exact Or.inr ⟨fun s c0 d' hev hb => hex ⟨s, c0, d', hev, hb⟩, hdom⟩

theorem domainDet_home {x : Execution} (hs : ∀ i e, x.event i = some e → e.Shared)
    (hd : ∀ s c₁ c d, x.event s = some (.spawn c₁ c d) → d = x.domain0 c) (c : Ctx) (i : Nat) :
    x.domainAtDet c i = x.domain0 c := by
  classical
  have hdet : x.domainAtDet c i = (match ((List.range i).filterMap (fun s => match x.event s with
      | some (.switchDomain c' d shp) =>
          if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
      | _ => none)).getLast? with
    | some (_, d) => d
    | none => match ((List.range i).filterMap (fun s => match x.event s with
        | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
        | _ => none)).getLast? with
      | some (_, d) => d
      | none => x.domain0 c) := rfl
  rw [hdet]
  cases hsws : ((List.range i).filterMap fun s => match x.event s with
      | some (.switchDomain c' d shp) =>
          if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
      | _ => none).getLast? with
  | some p =>
    obtain ⟨s, d⟩ := p
    have hmem : (s, d) ∈ (List.range i).filterMap (fun s => match x.event s with
        | some (.switchDomain c' d shp) =>
            if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
        | _ => none) := List.mem_of_getLast? hsws
    obtain ⟨j, _, hmatch⟩ := List.mem_filterMap.mp hmem
    cases hev : x.event j with
    | none => simp only [hev] at hmatch; cases hmatch
    | some e =>
      cases e with
      | switchDomain c' d' shp => exact (hs _ _ hev).elim
      | _ => simp only [hev] at hmatch; cases hmatch
  | none =>
    cases hsps : ((List.range i).filterMap fun s => match x.event s with
        | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
        | _ => none).getLast? with
    | some p =>
      obtain ⟨s, d⟩ := p
      have hmem : (s, d) ∈ (List.range i).filterMap (fun s => match x.event s with
          | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
          | _ => none) := List.mem_of_getLast? hsps
      obtain ⟨j, _, hmatch⟩ := List.mem_filterMap.mp hmem
      cases hev : x.event j with
      | none => simp only [hev] at hmatch; cases hmatch
      | some e =>
        cases e with
        | spawn c0 c' d' =>
          simp only [hev] at hmatch
          by_cases hc1 : (c' == c && decide (Hb x j i)) = true
          · rw [if_pos hc1] at hmatch
            have hcond := hc1
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
            obtain ⟨hcc, -⟩ := hcond
            subst hcc
            obtain ⟨rfl, rfl⟩ := Option.some.inj hmatch
            exact hd _ _ _ _ hev
          · rw [if_neg hc1] at hmatch; cases hmatch
        | _ => simp only [hev] at hmatch; cases hmatch
    | none => rfl

/-- Where no event creates a cell with old contents, a word read below an index carries the label it is read
    through. -/
theorem word_home {x : Execution} (hs : ∀ i e, x.event i = some e → e.Shared) (i l lb : Nat) :
    x.wordLabel i l lb = lb :=
  if_neg fun ⟨u, ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩, _⟩ => (hs u _ h1).elim

namespace Peers
variable {x y : Execution} {n : Nat} (T : Peers x y n)
include T

theorem domainAt {c : Ctx} {i j d : Nat} (h : x.DomainAt c i d) : y.DomainAt c j d := by
  rw [domain_home T.wy T.py T.hy, T.domain0]
  exact (domain_home T.wx T.px T.hx).mp h

theorem domainDet (c : Ctx) (i j : Nat) : y.domainAtDet c i = x.domainAtDet c j := by
  rw [domainDet_home T.py T.hy, domainDet_home T.px T.hx, T.domain0]

theorem wordLabel (i l lb : Nat) : y.wordLabel i l lb = x.wordLabel i l lb := by
  rw [word_home T.py, word_home T.px]

theorem cellLabel {i : Nat} (hi : i < n) {h : Handle} {lb : Nat} (H : x.CellLabel i h lb) :
    y.CellLabel i h lb := by
  unfold Execution.CellLabel at H ⊢
  rw [T.cellsAt (Nat.le_of_lt hi)]
  rcases H with ⟨a, s, o, k, p, st, h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨a, s, o, k, p, st, h1, T.created (Nat.lt_trans h1 hi) h2, h3⟩
  · exact Or.inr ⟨fun a s o l k p st ⟨h3, h4, h5⟩ =>
      h1 a s o l k p st ⟨h3, T.symm.created (Nat.lt_trans h3 hi) h4, h5⟩, h2⟩

theorem authIdx {c : Ctx} {i : Nat} (hi : i < n) {t : TCtl} {a : Option Reg} {j : Option Nat}
    (h : AuthIdx x c i t a j) : AuthIdx y c i t a j := by
  cases a with
  | none => exact h
  | some q =>
    rcases h with ⟨k, msg, h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2⟩
    · have hk := T.ltl h4 hi
      refine Or.inl ⟨k, msg, h1, T.old hk h2, h3, (T.hb _ _ hi).mpr h4,
        fun h => h5 (T.symm.crashBetween hi h), fun k' msg' h7 h8 h9 h10 => ?_⟩
      have hk' := T.symm.ltl h9 hi
      exact (h6 k' msg' (T.symm.old hk' h7) h8 ((T.hb _ _ hi).mp h9)
        fun h => h10 (T.crashBetween hi h)).imp_right (T.hb _ _ hk).mpr
    · refine Or.inr ⟨h1, fun k' msg' h7 h8 h9 => ?_⟩
      have hk' := T.symm.ltl h9 hi
      exact T.crashBetween hi (h2 k' msg' (T.symm.old hk' h7) h8 ((T.hb _ _ hi).mp h9))

theorem readsAt {i l v : Nat} {rf : Option Nat} (hi : i < n) (h : ReadsAt x i l rf v) :
    ReadsAt y i l rf v := by
  have none_ : ∀ u, y.Updates u l → Hb y u i → (¬ x.SurelySurvives u l i) → ¬ y.SurelySurvives u l i :=
    fun u _ _ h h' => h (T.symm.surelyAt hi h')
  cases rf with
  | none =>
    refine ⟨h.1.trans (T.seedVal l).symm, fun u h1 h2 => none_ u h1 h2 ?_⟩
    have hu := T.symm.ltl h2 hi
    exact h.2 u (T.symm.updates hu h1) ((T.hb _ _ hi).mp h2)
  | some w =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    have hw := Nat.lt_trans h3 hi
    refine ⟨T.updates hw h1, T.updateValue hw h2, h3,
      fun h => Nat.lt_asymm h3 (T.wy.hbForward _ _ h), T.survivesAt hw hi h5,
      fun u h7 h8 h9 => none_ u h7 h9 ?_⟩
    have hu := T.symm.ltl h9 hi
    exact h6 u (T.symm.updates hu h7) ((T.hb _ _ hu).mp h8) ((T.hb _ _ hi).mp h9)

theorem openAsk {j c q : Nat} (hj : j ≤ n) : y.OpenAsk j c q ↔ x.OpenAsk j c q :=
  openAsk_congr (fun k hk => T.event k (Nat.lt_of_lt_of_le hk hj))
    fun i k _ hk => T.hb i k (Nat.lt_of_lt_of_le hk hj)

/-- An instruction without an event reads at an index below `n` the same in both. -/
theorem silent {hf : Nat → Nat → Nat} {c : Ctx} {j : Nat} (hj : j < n) {t t' : TCtl} {ins : Instr}
    (h : Silent x hf c j t ins t') : Silent y hf c j t ins t' := by
  have at_ : AtTick x c j → AtTick y c j := fun h0 m h6 => h0 m (T.symm.old hj h6)
  cases h with
  | const r v => exact .const r v
  | arith o r a b => exact .arith o r a b
  | jump k => exact .jump k
  | branchTaken r k h1 => exact .branchTaken r k h1
  | branchNext r k h1 => exact .branchNext r k h1
  | hash r a b => exact .hash r a b
  | msgPresent r m => exact .msgPresent r m
  | msgPayload r m => exact .msgPayload r m
  | flushTiming => exact .flushTiming
  | pick k i h0 =>
      rw [← T.heldList c (Nat.le_of_lt hj), ← T.shapeAt (Nat.le_of_lt hj)]
      exact .pick k i (at_ h0)
  | take m q i msg h1 h2 h3 h4 h5 hq h0 =>
      have hi := T.ltl h3 hj
      refine .take m q i msg (T.old hi h1) h2 ((T.hb _ _ hj).mpr h3)
        (fun h => h4 (T.symm.crashBetween hj h)) (fun k msg' h6 h7 h8 h9 => ?_)
        (fun h => hq ((T.openAsk (Nat.le_of_lt hj)).mp h)) (at_ h0)
      have hk := T.symm.ltl h8 hj
      exact (h5 k msg' (T.symm.old hk h6) h7 ((T.hb _ _ hj).mp h8)
        fun h => h9 (T.crashBetween hj h)).imp_right (T.hb _ _ hi).mpr
  | takeNone m q h1 h0 =>
      refine .takeNone m q
        (h1.imp (T.openAsk (Nat.le_of_lt hj)).mpr fun h1 k msg h2 h3 h4 => ?_) (at_ h0)
      have hk := T.symm.ltl h4 hj
      exact T.crashBetween hj (h1 k msg (T.symm.old hk h2) h3 ((T.hb _ _ hj).mp h4))

end Peers
end Gabbro.Core.Axiomatic
