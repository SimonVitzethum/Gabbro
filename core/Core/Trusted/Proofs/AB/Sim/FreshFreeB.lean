module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Mathlib.Data.List.Induction
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Sim.Base
public import Core.Trusted.Proofs.AB.Sim.FreshFreeA


/-!
  Unwritten fresh content agrees on A and B: a word is in `State.freshFree` after a run exactly
  when the reading of the run has it unwritten fresh (`Execution.FreshIn`), and a device write is
  pending exactly when a qualifying device write stands un-drained. Both are proved by induction
  on the run from the empty start, appending one step at a time. The transport lemmas say the
  index-bounded predicates (`KeepsAt`, `Updates`, `FreshIn`) only read the events below their
  index, so they agree on a list and on any pointwise-equal prefix of it.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- The last event keeps its contents in the reading exactly when A keeps them. -/
theorem keepsIn_last_iff_keeps {s : State} {pre : List Ev} {dur : Option (Nat × Nat)}
    (hvis : VisInv s pre) (hdur : s.durRegion = dur)
    {c base size gen owner label purpose d shp : Nat} {exec : Bool} {kind : Kind}
    {ly : Nat → Option (Nat × Nat)} {e : Ev}
    (he : e = .alloc c base size gen owner label (toCellKind kind exec) purpose d ly shp ∨
          ∃ cv, e = .allocFresh c base size gen owner label (toCellKind kind exec) purpose d ly shp cv)
    (hown : owner = s.dom c) :
    keepsIn dur (pre ++ [e]) pre.length = true ↔ s.keeps c base size label kind exec = true := by
  have hevlen : (pre ++ [e])[pre.length]? = some e := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  have hallocKey : allocKey (pre ++ [e])[pre.length]? =
      some (label, owner, (toCellKind kind exec)) := by
    rw [hevlen]
    rcases he with rfl | ⟨cv, rfl⟩ <;> rfl
  have hallocAt : ∀ b, allocAt b (pre ++ [e])[pre.length]? = decide (base = b) := by
    intro b
    rw [hevlen]
    rcases he with rfl | ⟨cv, rfl⟩ <;> rfl
  have hallocExtent : allocExtent (pre ++ [e])[pre.length]? = some size := by
    rw [hevlen]
    rcases he with rfl | ⟨cv, rfl⟩ <;> rfl
  have hlast : lastKeyAt (pre ++ [e]) base pre.length = lastKeyAt pre base pre.length :=
    lastKeyAt_snoc (le_refl _)
  constructor
  · intro hkin
    cases hd : dur with
    | none =>
      simp only [hd, keepsIn, reduceCtorEq] at hkin
    | some bn =>
      obtain ⟨b, n⟩ := bn
      rw [hd] at hkin
      have hkin' : allocAt b (pre ++ [e])[pre.length]? &&
          decide (allocExtent (pre ++ [e])[pre.length]? = some n) &&
          keyFlowsInto (lastKeyAt (pre ++ [e]) b pre.length) (allocKey (pre ++ [e])[pre.length]?) = true := hkin
      simp only [Bool.and_eq_true] at hkin'
      obtain ⟨h12, h3⟩ := hkin'
      obtain ⟨h1, h2⟩ := h12
      rw [hallocAt] at h1
      have hb : base = b := decide_eq_true_iff.mp h1
      rw [hallocExtent] at h2
      have hn : size = n := Option.some.inj (decide_eq_true_iff.mp h2)
      subst hb
      subst hn
      rw [hlast, hallocKey] at h3
      have hlk : ∃ l' o' k', lastKeyAt pre base pre.length = some (l', o', k') ∧
          Flows l' label ∧ o' = owner ∧ k' = (toCellKind kind exec) := by
        by_cases hl : lastKeyAt pre base pre.length = none
        · rw [hl] at h3
          simp only [keyFlowsInto, reduceCtorEq] at h3
        · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists.mp hl
          obtain ⟨l', o', k'⟩ := t
          refine ⟨l', o', k', ht.symm, ?_, ?_, ?_⟩ <;> simp only [keyFlowsInto, Bool.and_eq_true, decide_eq_true_eq, ← ht] at h3 ⊢ <;> first | exact h3.1.1 | exact (Prod.mk.inj h3.1.2).1 | exact h3.2 | tauto
      obtain ⟨l', o', k', hl', hfl, how2, hkind2⟩ := hlk
      have hcells : ∃ cell, s.cells base = some cell ∧ cellKey cell = (l', o', k') := by
        have h := hvis.labels base
        rw [hl'] at h
        obtain ⟨cell, hcell, hkey⟩ := Option.map_eq_some_iff.mp h
        exact ⟨cell, hcell, hkey⟩
      obtain ⟨cell, hcell, hkey⟩ := hcells
      have hcell1 : cell.label = l' ∧ cell.owner = o' ∧ toCellKind cell.kind cell.exec = k' := by
        simp only [cellKey, Prod.mk.injEq] at hkey
        exact hkey
      have hkindParts : cell.kind = kind ∧ (kind = .data → cell.exec = exec) := by
        have hk2 : toCellKind cell.kind cell.exec = toCellKind kind exec := hcell1.2.2.trans hkind2
        obtain ⟨szc, ownc, genc, labc, kindc, purpc, stc, layc, execc⟩ := cell
        cases kindc <;> cases kind <;> cases execc <;> cases exec <;>
          simp only [toCellKind, CellKind.withExec, ↓reduceCtorEq, and_true, true_and, imp_true_iff] at hk2 ⊢ <;> tauto
      unfold State.keeps
      rw [hdur, hdur] at *
      rw [hcell, hd]
      simp only [Cell.keepsFor, hcell1.1, hcell1.2.1, decide_eq_true hfl,
        decide_eq_true (how2.trans hown), decide_eq_true hkindParts.1, decide_eq_true hkindParts.2,
        decide_true, Bool.true_and]
  · intro hkeeps
    have hdurS : ∃ b n, s.durRegion = some (b, n) := by
      cases hd2 : s.durRegion with
      | none =>
        simp only [State.keeps, hd2, reduceCtorEq] at hkeeps
      | some bn => exact ⟨bn.1, bn.2, rfl⟩
    obtain ⟨b, n, hdb⟩ := hdurS
    have hcell : ∃ cell, s.cells base = some cell ∧
        Flows cell.label label ∧ cell.owner = s.dom c ∧ cell.kind = kind ∧
        (kind = .data → cell.exec = exec) ∧ base = b ∧ size = n := by
      unfold State.keeps at hkeeps
      rw [hdb] at hkeeps
      cases hc : s.cells base with
      | none =>
        rw [hc] at hkeeps
        cases hkeeps
      | some cell =>
        rw [hc] at hkeeps
        simp only [Cell.keepsFor, Bool.and_eq_true, decide_eq_true_eq] at hkeeps
        exact ⟨cell, rfl, hkeeps.2.1.1.1, hkeeps.2.1.1.2, hkeeps.2.1.2, hkeeps.2.2,
          hkeeps.1.1, hkeeps.1.2⟩
    obtain ⟨cell, hcell, hfl, how2, hkind1, hexec, hb, hn⟩ := hcell
    have hdurE : dur = some (b, n) := by rw [← hdur]; exact hdb
    rw [hdurE]
    show allocAt b (pre ++ [e])[pre.length]? &&
        decide (allocExtent (pre ++ [e])[pre.length]? = some n) &&
        keyFlowsInto (lastKeyAt (pre ++ [e]) b pre.length) (allocKey (pre ++ [e])[pre.length]?) = true
    rw [← hb, hallocAt, hallocExtent, hlast, hallocKey]
    have hlk : lastKeyAt pre base pre.length = some (cell.label, cell.owner, toCellKind cell.kind cell.exec) := by
      have h := hvis.labels base
      rw [hcell] at h
      simpa only [cellKey, Option.map_some] using h.symm
    rw [hlk]
    have hkind2 : toCellKind cell.kind cell.exec = toCellKind kind exec := by
      rw [hkind1]
      cases kind with
      | data => simp only [toCellKind, CellKind.withExec, hexec]
      | key => simp only [toCellKind, CellKind.withExec]
      | nonce => simp only [toCellKind, CellKind.withExec]
    simp only [decide_true, Bool.true_and, keyFlowsInto, Prod.mk.injEq,
      decide_eq_true hfl, decide_eq_true (how2.trans hown.symm), hkind2, hn, how2, hown]


/-- Memory safety of an appended run restricts to the prefix and the last step. -/
theorem memorySafe_snoc {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {run : Run} {r : Step}
    (hs : MemorySafe (State.empty dom dur) (run ++ [r])) :
    MemorySafe (State.empty dom dur) run ∧ memorySafeAt ((State.empty dom dur).after run) r := by
  constructor
  · intro k st hk
    have hklen : k < run.length := (List.getElem?_eq_some_iff.mp hk).1
    have hk2 : (run ++ [r])[k]? = some st := by
      rw [List.getElem?_append_left hklen]
      exact hk
    have h := hs k st hk2
    rwa [List.take_append_of_le_length (Nat.le_of_lt hklen)] at h
  · have h := hs run.length r (by rw [List.getElem?_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem?_singleton, if_true])
    rwa [List.take_append_of_le_length (le_refl _), List.take_length] at h

/-- A recorded cell was created by the last allocation at its base before the current index. -/
theorem cellsAt_some_creation {evs : List Ev} {domB : Ctx → Nat} :
    ∀ τ b sz g st, (Execution.ofList evs domB dR).cellsAt τ b = some (sz, g, st) →
    ∃ a c o l k p du ly shp, a < τ ∧ lastKeyAt evs b τ = some (l, o, k) ∧
      (evs[a]? = some (.alloc c b sz g o l k p du ly shp) ∨
       ∃ cv, evs[a]? = some (.allocFresh c b sz g o l k p du ly shp cv)) := by
  intro τ
  induction τ with
  | zero =>
    intro b sz g st h
    cases h
  | succ τ ih =>
    intro b sz g st h
    have hlast : lastKeyAt evs b (τ + 1) =
        if allocAt b evs[τ]? then allocKey evs[τ]? else lastKeyAt evs b τ := by
      unfold lastKeyAt
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.find?_append, List.find?_cons]
      by_cases h1 : allocAt b evs[τ]? = true <;> simp only [h1, ↓reduceIte] <;> rfl
    have hstep : (Execution.ofList evs domB dR).cellsAt (τ + 1) b =
        Execution.cellsStep ((Execution.ofList evs domB dR).event τ)
          ((Execution.ofList evs domB dR).cellsAt τ) b := rfl
    rw [hstep] at h
    have hevE : (Execution.ofList evs domB dR).event τ = evs[τ]? := rfl
    rw [hevE] at h
    by_cases halloc : allocAt b evs[τ]? = true
    · cases hev : evs[τ]? with
      | none =>
        simp only [allocAt, hev, reduceCtorEq] at halloc
      | some e =>
        cases e with
        | alloc c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp =>
          simp only [allocAt, hev] at halloc
          have hb1 : b₁ = b := by
            have := decide_eq_true_iff.mp halloc
            exact this
          subst hb1
          simp only [Execution.cellsStep, hev, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_true] at h
          obtain ⟨rfl, rfl, -⟩ := h
          refine ⟨τ, c₁, o₁, l₁, k₁, p₁, du, ly, shp, by omega, ?_, Or.inl hev⟩
          rw [hlast]
          simp only [allocAt, hev, allocKey, ↓reduceIte, decide_eq_true_eq, eq_self_iff_true]
        | allocFresh c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp cv =>
          simp only [allocAt, hev] at halloc
          have hb1 : b₁ = b := by
            have := decide_eq_true_iff.mp halloc
            exact this
          subst hb1
          simp only [Execution.cellsStep, hev, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_true] at h
          obtain ⟨rfl, rfl, -⟩ := h
          refine ⟨τ, c₁, o₁, l₁, k₁, p₁, du, ly, shp, by omega, ?_, Or.inr ⟨cv, hev⟩⟩
          rw [hlast]
          simp only [allocAt, hev, allocKey, ↓reduceIte, decide_eq_true_eq, eq_self_iff_true]
        | _ => simp only [allocAt, hev, reduceCtorEq] at halloc
    · have hτ : ∃ st', (Execution.ofList evs domB dR).cellsAt τ b = some (sz, g, st') := by
        cases hev : evs[τ]? with
        | none =>
          refine ⟨st, ?_⟩
          simpa only [Execution.cellsStep, hev, Option.map_some, Option.some.injEq] using h
        | some e =>
          cases e with
          | alloc c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp =>
            by_cases hb1 : b = b₁
            · subst hb1
              exact absurd halloc (by simp only [allocAt, hev, decide_eq_true_eq, eq_self_iff_true, not_not])
            · refine ⟨st, ?_⟩
              simpa only [Execution.cellsStep, hev, hb1, ↓reduceIte, Option.map_some, Option.some.injEq] using h
          | allocFresh c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp cv =>
            by_cases hb1 : b = b₁
            · subst hb1
              exact absurd halloc (by simp only [allocAt, hev, decide_eq_true_eq, eq_self_iff_true, not_not])
            · refine ⟨st, ?_⟩
              simpa only [Execution.cellsStep, hev, hb1, ↓reduceIte, Option.map_some, Option.some.injEq] using h
          | free c₁ hh d shp =>
            by_cases hb1 : b = hh.base
            · cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
              | none =>
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_none, reduceCtorEq] at h
              | some cell =>
                obtain ⟨sz', g', st'⟩ := cell
                refine ⟨st', ?_⟩
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                first | exact hcτ | rfl
            · refine ⟨st, ?_⟩
              simpa only [Execution.cellsStep, hev, hb1, ↓reduceIte, Option.map_some, Option.some.injEq] using h
          | quarantine c₁ hh =>
            by_cases hb1 : b = hh.base
            · cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
              | none =>
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_none, reduceCtorEq] at h
              | some cell =>
                obtain ⟨sz', g', st'⟩ := cell
                refine ⟨st', ?_⟩
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                first | exact hcτ | rfl
            · refine ⟨st, ?_⟩
              simpa only [Execution.cellsStep, hev, hb1, ↓reduceIte, Option.map_some, Option.some.injEq] using h
          | revoke c₁ hh =>
            by_cases hb1 : b = hh.base
            · cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
              | none =>
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_none, reduceCtorEq] at h
              | some cell =>
                obtain ⟨sz', g', st'⟩ := cell
                refine ⟨st', ?_⟩
                simp only [Execution.cellsStep, hev, if_pos hb1, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, -⟩ := h
                first | exact hcτ | rfl
            · refine ⟨st, ?_⟩
              simpa only [Execution.cellsStep, hev, hb1, ↓reduceIte, Option.map_some, Option.some.injEq] using h
          | crash =>
            cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
            | none =>
              simp only [Execution.cellsStep, hev, hcτ, Option.map_none, reduceCtorEq] at h
            | some cell =>
              obtain ⟨sz', g', st'⟩ := cell
              refine ⟨st', ?_⟩
              simp only [Execution.cellsStep, hev, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              first | exact hcτ | rfl
          | crashWarm =>
            cases hcτ : (Execution.ofList evs domB dR).cellsAt τ b with
            | none =>
              simp only [Execution.cellsStep, hev, hcτ, Option.map_none, reduceCtorEq] at h
            | some cell =>
              obtain ⟨sz', g', st'⟩ := cell
              refine ⟨st', ?_⟩
              simp only [Execution.cellsStep, hev, hcτ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, -⟩ := h
              first | exact hcτ | rfl
          | _ =>
            refine ⟨st, ?_⟩
            simpa only [Execution.cellsStep, hev, Option.map_some, Option.some.injEq] using h
      obtain ⟨st', hτ⟩ := hτ
      obtain ⟨a, c, o, l, k, pp, du, ly, shp, ha, hlk, hev'⟩ := ih b sz g st' hτ
      refine ⟨a, c, o, l, k, pp, du, ly, shp, by omega, ?_, hev'⟩
      rw [hlast]
      simp only [halloc, hlk, allocKey, ↓reduceIte, reduceCtorEq]

/-- Erasures in a reading erase cells created below their index: the creation is unique by
    fresh-generation, and the erased handle's cell was created before the erasure. -/
theorem eraseCreatedBound_append {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : Run} {r : Step} (hs : MemorySafe (State.empty dom dur) (run ++ [r]))
    (hfres : FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur))
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    EraseCreatedBound dur
      (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB
      (readRun (State.empty dom dur) [] run).length := by
  obtain ⟨hsrun, hmsr⟩ := memorySafe_snoc hs
  intro w c hh hw hev n size owner label kind purpose hcr
  have hpre : (readRun (State.empty dom dur) [] run)[w]? = some (.erase c hh) := by
    have h1 : (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[w]? =
        some (.erase c hh) := hev
    rwa [List.getElem?_append_left hw] at h1
  obtain ⟨hwlen, hstep⟩ := reading_at hpre
  have hms := (allSteps_at hsrun hwlen)
  obtain ⟨st, hstw, hstev⟩ : ∃ st, run[w] = st ∧ readStep ((State.empty dom dur).after (run.take w))
      (readRun (State.empty dom dur) [] (run.take w)) st = .erase c hh := by
    refine ⟨run[w], rfl, ?_⟩
    have h1 : (readRun (State.empty dom dur) [] run)[w]? =
        readStep ((State.empty dom dur).after (run.take w)) (readRun (State.empty dom dur) [] (run.take w)) run[w] := by
      rw [readRun_get _ run w hwlen]
    rw [hpre] at h1
    exact (Option.some.inj h1).symm
  subst hstw
  obtain ⟨a0, c₀, o₀, l₀, k₀, p₀, du₀, ly₀, shp₀, szc, ha0, hev0⟩ :
      ∃ a0 c₀ o₀ l₀ k₀ p₀ du₀ ly₀ shp₀ szc, a0 < w ∧
        ((readRun (State.empty dom dur) [] run)[a0]? =
          some (.alloc c₀ hh.base szc hh.gen o₀ l₀ k₀ p₀ du₀ ly₀ shp₀) ∨
         ∃ cv, (readRun (State.empty dom dur) [] run)[a0]? =
          some (.allocFresh c₀ hh.base szc hh.gen o₀ l₀ k₀ p₀ du₀ ly₀ shp₀ cv)) := by
    cases hstw2 : run[w] with
    | erase c' via =>
      rw [hstw2] at hstev hms
      simp only [readStep, Ev.erase.injEq] at hstev
      obtain ⟨rfl, hvia⟩ := hstev
      obtain ⟨⟨_, cell, hcell, -, hgen⟩, -⟩ := hms
      obtain ⟨szc, ownc, genc, labc, kindc, purpc, stc, layc, execc⟩ := cell
      have hhgen : hh.gen = genc := by
        rw [← hvia]
        exact hgen
      have hhbase : hh.base = via.loc := by
        rw [← hvia]
        rfl
      have hcells : (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).cellsAt w hh.base =
          some (szc, hh.gen, stc) := by
        rw [cellsAt_after dom domB run hres w (Nat.le_of_lt hwlen) hh.base, hhbase, hcell]
        simp only [hhgen]
        rfl
      obtain ⟨a1, c1, o1, l1, k1, p1, du1, ly1, shp1, ha1, -, hev1⟩ :=
        cellsAt_some_creation w hh.base szc hh.gen stc hcells
      exact ⟨a1, c1, o1, l1, k1, p1, du1, ly1, shp1, szc, ha1, hev1⟩
    | _ =>
      simp only [readStep, hstw2, reduceCtorEq] at hstev
  have ha0app : ∃ (c₁ : Ctx) (o₁ l₁ p₁ du₁ shp₁ : Nat) (k₁ : CellKind) (ly₁ : Nat → Option (Nat × Nat)), (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).Created
      a0 hh.base szc hh.gen o₁ l₁ k₁ p₁ := by
    rcases hev0 with hev0 | ⟨cv0, hev0⟩
    · exact ⟨c₀, o₀, l₀, p₀, du₀, shp₀, k₀, ly₀, by
        unfold Execution.Created
        exact Or.inl ⟨c₀, du₀, ly₀, shp₀, by
          show (readRun (State.empty dom dur) [] run ++
            [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[a0]? =
            some (.alloc c₀ hh.base szc hh.gen o₀ l₀ k₀ p₀ du₀ ly₀ shp₀)
          rw [List.getElem?_append_left (by omega : a0 < (readRun (State.empty dom dur) [] run).length)]
          exact hev0⟩⟩
    · exact ⟨c₀, o₀, l₀, p₀, du₀, shp₀, k₀, ly₀, by
        unfold Execution.Created
        exact Or.inr ⟨c₀, du₀, ly₀, shp₀, cv0, by
          show (readRun (State.empty dom dur) [] run ++
            [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[a0]? =
            some (.allocFresh c₀ hh.base szc hh.gen o₀ l₀ k₀ p₀ du₀ ly₀ shp₀ cv0)
          rw [List.getElem?_append_left (by omega : a0 < (readRun (State.empty dom dur) [] run).length)]
          exact hev0⟩⟩
  obtain ⟨c₁, o₁, l₁, p₁, du₁, shp₁, k₁, ly₁, hcr0⟩ := ha0app
  have hna : n = a0 := by
    by_contra hne2
    rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev2⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev2⟩ <;>
      rcases hcr0 with ⟨c₃, du₃, ly₃, shp₃, hev3⟩ | ⟨c₃, du₃, ly₃, shp₃, cv₃, hev3⟩
    · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
        (fun _ => 0) (fun _ => 0) hne2 (Or.inl hev2) (Or.inl hev3)
    · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
        (fun _ => 0) cv₃ hne2 (Or.inl hev2) (Or.inr hev3)
    · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
        cv₂ (fun _ => 0) hne2 (Or.inr hev2) (Or.inl hev3)
    · exact hfres n a0 c₂ c₃ hh.base size szc hh.gen owner o₁ label l₁ kind k₁ purpose p₁ du₂ du₃ ly₂ ly₃ shp₂ shp₃
        cv₂ cv₃ hne2 (Or.inr hev2) (Or.inr hev3)
  omega

/-- A partial reset zeroes a word in the reading exactly when it zeroes a word of a cell the
    device context created, as recorded in A. -/
theorem resetZeroes_iff_devCell {s : State} {pre : List Ev} {d l : Nat} (hvis : VisInv s pre) :
    resetZeroes pre d l pre.length = true ↔
    ∃ b cell, b ≤ l ∧ s.cells b = some cell ∧ s.creator b cell.gen = d ∧ l < b + cell.size := by
  unfold resetZeroes
  constructor
  · intro h
    obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp h
    have hb1 : b ≤ l := by
      have := List.mem_range.mp hbmem
      omega
    have hcr : lastCreationAt pre b pre.length =
        (s.cells b).map (fun cell => (s.creator b cell.gen, cell.size)) := (hvis.creator b).symm
    cases hc : s.cells b with
    | none =>
      rw [hc] at hcr
      simp only [Option.map_none] at hcr
      rw [hcr] at hb
      cases hb
    | some cell =>
      rw [hc] at hcr
      simp only [Option.map_some] at hcr
      rw [hcr] at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact ⟨b, cell, hb1, hc, hb.1, hb.2⟩
  · rintro ⟨b, cell, hb1, hc, hcd, hlt⟩
    apply List.any_eq_true.mpr
    refine ⟨b, List.mem_range.mpr (by omega), ?_⟩
    have hcr : lastCreationAt pre b pre.length = some (s.creator b cell.gen, cell.size) := by
      have h := hvis.creator b
      rw [hc] at h
      simpa only [Option.map_some] using h.symm
    rw [hcr]
    simp only [hcd, hlt, Bool.and_eq_true, decide_eq_true_eq] <;> exact ⟨True.intro, True.intro⟩

end Gabbro.Core.AB
