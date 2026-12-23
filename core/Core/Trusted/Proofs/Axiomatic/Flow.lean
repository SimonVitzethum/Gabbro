module

public import Core.Trusted.Axiomatic.Flow
public import Core.Trusted.Axiomatic.Behaviour
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- An execution with no wrap step at all satisfies the wrap-read conjuncts of `CryptoHygiene`. -/
theorem CryptoHygiene.wrapClauses_of_noWrap {x : Execution}
    (h : ∀ i c key dest, x.event i ≠ some (.wrap c key dest))
    (h2 : ∀ i, x.event i ≠ some .restore) (h3 : ∀ i, x.event i ≠ some .fork) :
    (∀ i c key dest j h' e a d, x.event i = some (.wrap c key dest) → x.event j = some (.access h' e a d) →
      i < j → e.loc = dest → e.kind ≠ .write →
      ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
    (∀ i c key dest j c' a b dur fa fb told, x.event i = some (.wrap c key dest) →
      x.event j = some (.ctEq c' a b dur fa fb told) → i < j →
      ((a.base = dest ∧ b.base ≠ dest) ∨ (b.base = dest ∧ a.base ≠ dest)) →
      ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧
    ((∀ i c key dest j c' hh, x.event i = some (.wrap c key dest) → x.event j = some (.persist c' hh) →
      i < j → hh.base = dest →
      ∃ k, x.ConvergesAt k dest ∧ i < k ∧ k < j) ∧ (∀ i, x.event i = some .restore → False)) ∧
    (∀ i, x.event i = some .fork → False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c key dest j _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · intro i c key dest j _ _ _ _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · refine ⟨?_, ?_⟩
    · intro i c key dest j _ _ hi
      exact absurd hi (h i c key dest)
    · intro i hi
      exact absurd hi (h2 i)
  · intro i hi
    exact absurd hi (h3 i)

/-- The handle of the key cell in the wrap execution below. -/
def wrapKeyH : Handle := ⟨1, 0, true⟩

/-- The handle of the data cell in the wrap execution below. -/
def wrapDestH : Handle := ⟨2, 0, true⟩

/-- Create a key cell and a data cell, persist the key cell, wrap the key into the data cell and erase the
    data cell: the wrap happens with both cells created and live, and no access, cryptographic operation,
    comparison or domain switch follows it, so the wrap read-back conjuncts are vacuous at the persist
    before it. -/
def wrapEvs : List Ev :=
  [.alloc 0 1 1 0 0 0 .key 5 0 (fun _ => none) 0, .alloc 0 2 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
    .persist 0 wrapKeyH, .wrap 0 wrapKeyH 2, .erase 0 wrapDestH]

/-- The wrap execution: the list above read as an event graph. -/
def wrapX : Execution := Execution.ofList wrapEvs (fun _ => 0)

theorem wrapX_cases : ∀ i (e : Ev), wrapX.event i = some e →
    (i = 0 ∧ e = .alloc 0 1 1 0 0 0 .key 5 0 (fun _ => none) 0) ∨
    (i = 1 ∧ e = .alloc 0 2 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 2 ∧ e = .persist 0 wrapKeyH) ∨ (i = 3 ∧ e = .wrap 0 wrapKeyH 2) ∨
    (i = 4 ∧ e = .erase 0 wrapDestH) := by
  intro i e h
  have h' : wrapEvs[i]? = some e := h
  have hlt : i < 5 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)))

theorem wrapX_hb13 : Hb wrapX 1 3 := Hb.po ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem wrapX_noEnds : ∀ f base gen, ¬ wrapX.Ends f base gen := by
  intro f base gen hE
  rcases hE with ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩ <;>
    rcases wrapX_cases f _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

theorem wrapX_noLoses : ∀ c h l, ¬ wrapX.Loses c h l := by
  intro c h l hL
  rcases hL with ⟨_, _, _, heq⟩ | ⟨_, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
    rcases wrapX_cases l _ heq with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- The strengthened `CryptoHygiene` (wrap read-backs by index, as in A) and `Erasure` (only a covering
    creation that keeps its contents lets the duty stand) are jointly satisfiable on the wrap execution
    above, in which a wrap, an erasure and a persist really occur:     the wrap reads back nothing (its only
    persist is before it and no access or comparison follows it), and with no domain switch and no
    cell ending the erasure duties are vacuous. -/
theorem cryptoErasure_erfuellbar :
    ∃ x : Execution, CryptoHygiene x ∧ ∀ outside : Ctx → Bool, Erasure x outside := by
  refine ⟨wrapX, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i h e a d hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key nonce purpose algo dd nf hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key dest hi
    have hnb : ¬ wrapX.CrashBetween 1 3 := by
      rintro ⟨k, hk, -, -⟩
      rcases hk with hk | hk <;>
        rcases wrapX_cases k _ hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    have hlive : wrapX.LiveAt 3 2 0 :=
      ⟨1, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, wrapX_hb13, hnb,
        fun f hf => (wrapX_noEnds f 2 0 hf).elim⟩
    have hholds : wrapX.Holds 0 wrapDestH 3 :=
      ⟨1, wrapX_hb13, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
        fun l _ _ hl => wrapX_noLoses 0 wrapDestH l hl⟩
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ <;> cases h
    refine ⟨⟨0, 1, 0, 0, 5, Or.inl ⟨0, 0, _, _, rfl⟩, Nat.zero_lt_one⟩,
      ⟨2, 1, 0, 0, 0, .data, 0, 1, Or.inl ⟨0, 0, _, _, rfl⟩, rfl, Nat.zero_lt_one, hlive, rfl,
        ⟨wrapDestH, hholds, rfl, rfl, rfl⟩⟩, True.intro⟩
  · intro i c a b dur fa fb told hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key dest j h e a d _ hj
    rcases wrapX_cases j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i c key dest j c' a b dur fa fb told _ hj
    rcases wrapX_cases j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · refine ⟨?_, ?_⟩
    · intro i c key dest j c' hh hi hj hij _
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ <;> cases h
      rcases wrapX_cases j _ hj with ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      exfalso
      omega
    · intro i hi
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro i hi
    rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro outside
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i _ _ _ hi
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro i _ _ _ hi
      rcases wrapX_cases i _ hi with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro i h hend
      rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases wrapX_cases i _ he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    · intro i h hend
      rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases wrapX_cases i _ he with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Code holding a constant and a stop instruction, and no clock instruction. -/
def clockFreeCode : Code :=
  ⟨fun pc => if pc = 0 then some (.const 0 1) else if pc = 1 then some .stop else none, fun _ => 0⟩

/-- The clock-freedom premise of the goal's determinism leg is satisfiable on code that really holds
    instructions: `clockFreeCode` holds a constant at address `0` and a stop at address `1`, reads no
    clock and has only sequentially consistent atomics (it has none). -/
theorem clockFree_erfuellbar : ∃ code : Code, Code.ClockFree code ∧ Code.ScOnly code := by
  refine ⟨clockFreeCode, ?_, ?_⟩
  · intro pc r h
    change (if pc = 0 then some (Instr.const 0 1) else if pc = 1 then some Instr.stop else none) =
      some (Instr.clock r) at h
    by_cases h0 : pc = 0
    · rw [if_pos h0] at h
      cases h
    · rw [if_neg h0] at h
      by_cases h1 : pc = 1
      · rw [if_pos h1] at h
        cases h
      · rw [if_neg h1] at h
        cases h
  · intro pc i h
    change (if pc = 0 then some (Instr.const 0 1) else if pc = 1 then some Instr.stop else none) =
      some i at h
    by_cases h0 : pc = 0
    · rw [if_pos h0] at h
      cases h
      rfl
    · rw [if_neg h0] at h
      by_cases h1 : pc = 1
      · rw [if_pos h1] at h
        cases h
        rfl
      · rw [if_neg h1] at h
        cases h

/-- The deterministic domain is a domain B finds: the index-last switch in program order since the
    last crash, else the index-last spawn in happens-before, else the starting domain. One reading
    of "the domain of an event" for every clock. -/
theorem domainAtDet_domainAt {x : Execution} (wf : x.WellFormed) (c i : Nat) :
    x.DomainAt c i (x.domainAtDet c i) := by
  classical
  have hmax : ∀ {m : Nat} {f : Nat → Option (Nat × Nat)} {a : Nat × Nat},
      (∀ k v, f k = some v → v.1 = k) →
      ((List.range m).filterMap f).getLast? = some a →
      ∀ b ∈ (List.range m).filterMap f, b.1 ≤ a.1 := by
    intro m
    induction m with
    | zero => intro f a _ _ b hb; cases hb
    | succ m ih =>
      intro f a hf hlast b hb
      rw [List.range_succ, List.filterMap_append] at hlast hb
      cases hfm : f m with
      | none =>
        simp only [hfm, List.filterMap_cons, List.filterMap_nil, List.append_nil] at hlast hb
        exact ih hf hlast b hb
      | some z =>
        have hz1 : z.1 = m := hf m z hfm
        have haz : a = z := by
          simp only [hfm, List.filterMap_cons, List.filterMap_nil, List.getLast?_append,
            List.getLast?_singleton, Option.some_or] at hlast
          exact (Option.some.inj hlast).symm
        have haz1 : a.1 = z.1 := congrArg Prod.fst haz
        rcases List.mem_append.mp hb with hb | hb
        · obtain ⟨k, hk, hfk⟩ := List.mem_filterMap.mp hb
          have hk1 : b.1 = k := hf k b hfk
          have hkm : k < m := List.mem_range.mp hk
          omega
        · simp only [hfm, List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hb
          have hb1 : b.1 = z.1 := congrArg Prod.fst hb
          omega
  have hfsw : ∀ k v, (match x.event k with
        | some (.switchDomain c' d shp) =>
            if c' == c && decide (x.po k i) && decide (¬ x.CrashBetween k i) then some (k, d) else none
        | _ => none) = some v → v.1 = k := by
    intro k v hk
    cases hev : x.event k with
    | none => simp only [hev] at hk; cases hk
    | some e =>
      cases e with
      | switchDomain c' d shp =>
        simp only [hev] at hk
        by_cases hc1 : (c' == c && decide (x.po k i) && decide (¬ x.CrashBetween k i)) = true
        · rw [if_pos hc1] at hk
          exact congrArg Prod.fst (Option.some.inj hk).symm
        · rw [if_neg hc1] at hk; cases hk
      | _ => simp only [hev] at hk; cases hk
  have hfsp : ∀ k v, (match x.event k with
        | some (.spawn c0 c' d) =>
            if c' == c && decide (Hb x k i) then some (k, d) else none
        | _ => none) = some v → v.1 = k := by
    intro k v hk
    cases hev : x.event k with
    | none => simp only [hev] at hk; cases hk
    | some e =>
      cases e with
      | spawn c0 c' d =>
        simp only [hev] at hk
        by_cases hc1 : (c' == c && decide (Hb x k i)) = true
        · rw [if_pos hc1] at hk
          exact congrArg Prod.fst (Option.some.inj hk).symm
        · rw [if_neg hc1] at hk; cases hk
      | _ => simp only [hev] at hk; cases hk
  have hmem_last : ∀ {l : List (Nat × Nat)} {a : Nat × Nat}, l.getLast? = some a → a ∈ l := by
    intro l
    induction l with
    | nil => intro a h; cases h
    | cons b l ih =>
      cases l with
      | nil =>
        intro a h
        simp only [List.getLast?_singleton, Option.some.injEq] at h
        rw [← h]
        exact List.mem_singleton_self _
      | cons b' l' =>
        intro a h
        have h' : (b' :: l').getLast? = some a := h
        exact List.mem_cons_of_mem _ (ih h')
  have hnil_of_none : ∀ {l : List (Nat × Nat)}, l.getLast? = none → l = [] := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons b l ih =>
      cases l with
      | nil => intro h; cases h
      | cons b' l' =>
        intro h
        have h' : (b' :: l').getLast? = none := h
        exact absurd (ih h') (List.cons_ne_nil _ _)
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
        | _ => none) := hmem_last hsws
    obtain ⟨j, hj, hmatch⟩ := List.mem_filterMap.mp hmem
    cases hev : x.event j with
    | none => simp only [hev] at hmatch; cases hmatch
    | some e =>
      cases e with
      | switchDomain c' d' shp =>
        simp only [hev] at hmatch
        by_cases hc1 : (c' == c && decide (x.po j i) && decide (¬ x.CrashBetween j i)) = true
        · rw [if_pos hc1] at hmatch
          have hcond := hc1
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          obtain ⟨⟨hcc, hpo⟩, hcb⟩ := hcond
          subst hcc
          obtain ⟨rfl, rfl⟩ := Option.some.inj hmatch
          refine Or.inl ⟨s, shp, hpo, hev, hcb, ?_⟩
          intro t d'' shp' hjt hti hevt
          have htmem : (t, d'') ∈ (List.range i).filterMap (fun s => match x.event s with
              | some (.switchDomain c'' d shp) =>
                  if c'' == c' && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
              | _ => none) := by
            have hcb_t : ¬ x.CrashBetween t i := fun hcb' => hcb (by
              obtain ⟨k, hk, hk1, hk2⟩ := hcb'
              exact ⟨k, hk, Hb.trans (Hb.po hjt) hk1, hk2⟩)
            exact List.mem_filterMap.mpr ⟨t, List.mem_range.mpr (wf.hbForward t i (Hb.po hti)),
              by rw [hevt]; exact if_pos (by
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                refine ⟨⟨?_, hti⟩, hcb_t⟩ <;> first | rfl | trivial)⟩
          have hle := hmax hfsw hsws (t, d'') htmem
          have hlt : s < t := wf.hbForward s t (Hb.po hjt)
          omega
        · rw [if_neg hc1] at hmatch; cases hmatch
      | _ => simp only [hev] at hmatch; cases hmatch
  | none =>
    have hsws_nil : (List.range i).filterMap (fun s => match x.event s with
        | some (.switchDomain c' d shp) =>
            if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
        | _ => none) = [] := hnil_of_none hsws
    refine Or.inr ⟨?_, ?_⟩
    · intro s d' shp hpo hev
      by_cases hcb : x.CrashBetween s i
      · exact hcb
      · exfalso
        have hmem : (s, d') ∈ (List.range i).filterMap (fun s => match x.event s with
            | some (.switchDomain c' d shp) =>
                if c' == c && decide (x.po s i) && decide (¬ x.CrashBetween s i) then some (s, d) else none
            | _ => none) :=
          List.mem_filterMap.mpr ⟨s, List.mem_range.mpr (wf.hbForward s i (Hb.po hpo)),
            by rw [hev]; exact if_pos (by
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
              refine ⟨⟨?_, hpo⟩, hcb⟩ <;> first | rfl | trivial)⟩
        rw [hsws_nil] at hmem
        cases hmem
    · cases hsps : ((List.range i).filterMap fun s => match x.event s with
          | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
          | _ => none).getLast? with
      | some p =>
        obtain ⟨s, d⟩ := p
        have hmem : (s, d) ∈ (List.range i).filterMap (fun s => match x.event s with
            | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
            | _ => none) := hmem_last hsps
        obtain ⟨j, hj, hmatch⟩ := List.mem_filterMap.mp hmem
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
              obtain ⟨hcc, hhb⟩ := hcond
              subst hcc
              obtain ⟨rfl, rfl⟩ := Option.some.inj hmatch
              refine Or.inl ⟨s, c0, hev, hhb, ?_⟩
              intro t c1 d'' hevt hjt
              intro hti
              have htmem : (t, d'') ∈ (List.range i).filterMap (fun s => match x.event s with
                  | some (.spawn c0 c'' d) => if c'' == c' && decide (Hb x s i) then some (s, d) else none
                  | _ => none) := by
                exact List.mem_filterMap.mpr ⟨t, List.mem_range.mpr (wf.hbForward t i hti),
                  by rw [hevt]; exact if_pos (by
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                    refine ⟨?_, hti⟩ <;> first | rfl | trivial)⟩
              have hle := hmax hfsp hsps (t, d'') htmem
              have hlt : s < t := wf.hbForward s t hjt
              omega
            · rw [if_neg hc1] at hmatch; cases hmatch
          | _ => simp only [hev] at hmatch; cases hmatch
      | none =>
        have hsps_nil : (List.range i).filterMap (fun s => match x.event s with
            | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
            | _ => none) = [] := hnil_of_none hsps
        refine Or.inr ⟨?_, ?_⟩
        · intro s c0 d' hev hhb
          exfalso
          have hmem : (s, d') ∈ (List.range i).filterMap (fun s => match x.event s with
              | some (.spawn c0 c' d) => if c' == c && decide (Hb x s i) then some (s, d) else none
              | _ => none) :=
            List.mem_filterMap.mpr ⟨s, List.mem_range.mpr (wf.hbForward s i hhb),
              by rw [hev]; exact if_pos (by
                simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
                refine ⟨?_, hhb⟩ <;> first | rfl | trivial)⟩
          rw [hsps_nil] at hmem
          cases hmem
        · rfl

/-- A two-event execution satisfying the B clock prefix leg at domain `0`, with its clock read. -/
def clockGoodX : Execution := Execution.ofList [.tick 0 5 false, .clockRead 0 5] (fun _ => 0)

/-- A two-event execution breaking the B clock prefix leg at domain `0`: a tick of duration `5`
    before the read, yet the read shows `7`, not the prefix sum `5` — the prefix dependence itself. -/
def clockBadX : Execution := Execution.ofList [.tick 0 5 false, .clockRead 0 7] (fun _ => 0)

/-- Satisfiable: an execution satisfying the B clock prefix leg at domain `0`, with a clock read. -/
theorem clockPrefix_satisfiable :
    ∃ x : Execution, (∀ i c v, x.event i = some (.clockRead c v) → x.domainAtDet c i = 0 →
        v = (((List.range i).filterMap fun j => (x.event j).bind fun e =>
          if x.domainAtDet e.ctx j = x.domainAtDet c i then some (Ev.duration e) else none)).sum) ∧
      ∃ i c v, x.event i = some (.clockRead c v) := by
  refine ⟨clockGoodX, ?_, 1, 0, 5, rfl⟩
  intro i c v hev _
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hev).1
  interval_cases i
  · have hev0 : clockGoodX.event 0 = some (.tick 0 5 false) := rfl
    rw [hev0] at hev
    cases hev
  · have hev1 : clockGoodX.event 1 = some (.clockRead 0 5) := rfl
    rw [hev1] at hev
    simp only [Option.some.injEq, Ev.clockRead.injEq] at hev
    obtain ⟨rfl, rfl⟩ := hev
    rfl

/-- Refutable: an execution breaking the B clock prefix leg at domain `0`. -/
theorem clockPrefix_refutable :
    ∃ x : Execution, ∃ i c v, x.event i = some (.clockRead c v) ∧ x.domainAtDet c i = 0 ∧
      v ≠ (((List.range i).filterMap fun j => (x.event j).bind fun e =>
        if x.domainAtDet e.ctx j = x.domainAtDet c i then some (Ev.duration e) else none)).sum := by
  refine ⟨clockBadX, 1, 0, 7, rfl, rfl, ?_⟩
  show (7 : Nat) ≠ 5
  exact fun h => by cases h

end Gabbro.Core.Axiomatic
