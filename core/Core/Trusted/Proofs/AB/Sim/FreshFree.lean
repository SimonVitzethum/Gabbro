module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Mathlib.Data.List.Induction
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Sim.Base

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

/-- `lastCreationAt` only reads the events below its index. -/
theorem lastCreationAt_congr {evs pre : List Ev} {b : Nat} :
    ∀ τ, (∀ a, a < τ → evs[a]? = pre[a]?) → lastCreationAt evs b τ = lastCreationAt pre b τ := by
  intro τ
  induction τ with
  | zero => intro _; rfl
  | succ τ ih =>
    intro h
    unfold lastCreationAt
    rw [h τ (by omega), ih (fun a ha => h a (by omega))]

/-- `cellsAt` only reads the events below its index. -/
theorem cellsAt_congr {evs pre : List Ev} {domB : Ctx → Nat} :
    ∀ τ, (∀ a, a < τ → evs[a]? = pre[a]?) → ∀ b,
      (Execution.ofList evs domB dR).cellsAt τ b = (Execution.ofList pre domB dR).cellsAt τ b := by
  intro τ
  induction τ with
  | zero => intro _ b; rfl
  | succ τ ih =>
    intro h b
    show Execution.cellsStep ((Execution.ofList evs domB dR).event τ)
        ((Execution.ofList evs domB dR).cellsAt τ) b =
      Execution.cellsStep ((Execution.ofList pre domB dR).event τ)
        ((Execution.ofList pre domB dR).cellsAt τ) b
    rw [show (Execution.ofList evs domB dR).event τ = evs[τ]? from rfl,
      show (Execution.ofList pre domB dR).event τ = pre[τ]? from rfl, h τ (by omega)]
    congr 1
    funext b
    exact ih (fun a ha => h a (by omega)) b

/-- One step at the end of `lastKeyAt`: the last allocation at or before the index. -/
theorem lastKeyAt_succ {evs : List Ev} {b τ : Nat} :
    lastKeyAt evs b (τ + 1) =
      if allocAt b evs[τ]? then allocKey evs[τ]? else lastKeyAt evs b τ := by
  unfold lastKeyAt
  rw [List.range_succ, List.reverse_append]
  simp only [List.reverse_singleton, List.find?_append, List.find?_cons]
  by_cases h1 : allocAt b evs[τ]? = true <;> simp [h1]

/-- `lastKeyAt` only reads the events below its index. -/
theorem lastKeyAt_congr {evs pre : List Ev} {b : Nat} :
    ∀ τ, (∀ a, a < τ → evs[a]? = pre[a]?) → lastKeyAt evs b τ = lastKeyAt pre b τ := by
  intro τ
  induction τ with
  | zero => intro _; rfl
  | succ τ ih =>
    intro h
    rw [lastKeyAt_succ, lastKeyAt_succ, h τ (by omega), ih (fun a ha => h a (by omega))]

/-- `keepsIn` only reads the events at or below its index. -/
theorem keepsIn_congr {evs pre : List Ev} {τ u : Nat} (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hu : u < τ) :
    keepsIn dR evs u = keepsIn dR pre u := by
  cases hd : dR with
  | none => rfl
  | some bn =>
    obtain ⟨b, n⟩ := bn
    show (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?)) =
      (allocAt b pre[u]? && decide (allocExtent pre[u]? = some n) &&
        keyFlowsInto (lastKeyAt pre b u) (allocKey pre[u]?))
    rw [h u hu, lastKeyAt_congr u (fun a ha => h a (by omega))]

/-- `KeepsAt` only reads the events at or below its index. -/
theorem keepsAt_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ u : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length) (hu : u < τ) :
    (Execution.ofList evs domB dR).KeepsAt u ↔ (Execution.ofList pre domB dR).KeepsAt u := by
  have hu1 : u < evs.length := by omega
  have hu2 : u < pre.length := by omega
  rw [keepsAt_iff (R := evs) (evs := evs) (fun i _ => rfl) hu1,
    keepsAt_iff (R := pre) (evs := pre) (fun i _ => rfl) hu2, keepsIn_congr h hu]

/-- `Created` at an index below the bound only reads that event. -/
theorem created_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ n base size gen owner label purpose : Nat} {kind : CellKind}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hn : n < τ) :
    (Execution.ofList evs domB dR).Created n base size gen owner label kind purpose ↔
    (Execution.ofList pre domB dR).Created n base size gen owner label kind purpose := by
  unfold Execution.Created
  have heq : (Execution.ofList evs domB dR).event n = (Execution.ofList pre domB dR).event n := h n hn
  rw [heq]

/-- `FreshAt` only reads the events at or below its index. -/
theorem freshAt_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ u l : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length) (hu : u < τ) :
    (Execution.ofList evs domB dR).FreshAt u l ↔ (Execution.ofList pre domB dR).FreshAt u l := by
  unfold Execution.FreshAt
  constructor <;> rintro ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, hev, hb1, hb2, hnk⟩
  · refine ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, ?_, hb1, hb2, ?_⟩
    · show pre[u]? = some (.allocFresh c base size gen owner label kind purpose d ly shp content)
      rw [← h u hu]
      exact hev
    · exact (fun hk => hnk ((keepsAt_congr h hle hle' hu).mpr hk))
  · refine ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, ?_, hb1, hb2, ?_⟩
    · show evs[u]? = some (.allocFresh c base size gen owner label kind purpose d ly shp content)
      rw [h u hu]
      exact hev
    · exact (fun hk => hnk ((keepsAt_congr h hle hle' hu).mp hk))

/-- Erasures in the longer list erase cells created below the bound (the hypothesis the
    transport of `Updates` needs for its erasure arm). -/
def EraseCreatedBound (dR : Option (Nat × Nat)) (evs : List Ev) (domB : Ctx → Nat) (τ : Nat) : Prop :=
  ∀ (w : Nat) (c : Ctx) (hh : Handle), w < τ →
    (Execution.ofList evs domB dR).event w = some (.erase c hh) →
    ∀ n size owner label kind purpose,
      (Execution.ofList evs domB dR).Created n hh.base size hh.gen owner label kind purpose → n < τ

/-- `Updates` only reads the events at or below its index, given that erasures below the bound
    erase cells created below the bound and the shorter list has exactly the bound's length. -/
theorem updates_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ w l : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length) (hw : w < τ)
    (herase : EraseCreatedBound dR evs domB τ) (hprelen : pre.length = τ) :
    (Execution.ofList evs domB dR).Updates w l ↔ (Execution.ofList pre domB dR).Updates w l := by
  have heq : ∀ a, a < τ → (Execution.ofList evs domB dR).event a = (Execution.ofList pre domB dR).event a :=
    fun a ha => h a ha
  unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
  constructor <;> intro hup
  · rcases hup with (⟨hh, e, a, d, hev, hw2, hl⟩ | ⟨l', w', hh, ee, hev, hl', hew, hw2, hl, hlt⟩) |
      (⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, hev, hb1, hb2, hnk⟩ |
       ⟨c, hh, hev, hcov⟩) | hF | hR | ⟨v, hfv⟩
    · exact Or.inl (Or.inl ⟨hh, e, a, d, by rw [← heq w hw]; exact hev, hw2, hl⟩)
    · exact Or.inl (Or.inr ⟨l', w', hh, ee, by rw [← heq w hw]; exact hev, hl',
        by rw [← heq w' (by omega)]; exact hew, hw2, hl, hlt⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp,
        by rw [← heq w hw]; exact hev, hb1, hb2, (fun hk => hnk ((keepsAt_congr h hle hle' hw).mpr hk))⟩))
    · obtain ⟨n, size, owner, label, kind, purpose, hcr, hb1, hb2⟩ := hcov
      have hn : n < τ := herase w c hh hw hev n size owner label kind purpose hcr
      exact Or.inr (Or.inl (Or.inr ⟨c, hh, by rw [← heq w hw]; exact hev,
        ⟨n, size, owner, label, kind, purpose, (created_congr h hn).mp hcr, hb1, hb2⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ((freshAt_congr h hle hle' hw).mp hF)))
    · obtain ⟨d, a, c, base, size, gen, owner, label, kind, purpose, hevU, hcd, hb1, hb2, hcr, hau, hno⟩ := hR
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨d, a, c, base, size, gen, owner, label, kind, purpose,
        by rw [← heq w hw]; exact hevU, hcd, hb1, hb2, ?_, hau, ?_⟩)))
      · rcases hcr with ⟨du, ly, shp, hea⟩ | ⟨du, ly, shp, cv, hea⟩
        · exact Or.inl ⟨du, ly, shp, by rw [← heq a (by omega)]; exact hea⟩
        · exact Or.inr ⟨du, ly, shp, cv, by rw [← heq a (by omega)]; exact hea⟩
      · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        obtain ⟨h5, h6⟩ := hno a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        refine ⟨fun hev' => h5 ?_, fun content' hev' => h6 content' ?_⟩
        · rw [← heq a' (by omega)] at hev'
          exact hev'
        · rw [← heq a' (by omega)] at hev'
          exact hev'
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, by rw [← heq w hw]; exact hfv⟩)))
  · rcases hup with (⟨hh, e, a, d, hev, hw2, hl⟩ | ⟨l', w', hh, ee, hev, hl', hew, hw2, hl, hlt⟩) |
      (⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, hev, hb1, hb2, hnk⟩ |
       ⟨c, hh, hev, hcov⟩) | hF | hR | ⟨v, hfv⟩
    · exact Or.inl (Or.inl ⟨hh, e, a, d, by rw [heq w hw]; exact hev, hw2, hl⟩)
    · exact Or.inl (Or.inr ⟨l', w', hh, ee, by rw [heq w hw]; exact hev, hl',
        by rw [heq w' (by omega)]; exact hew, hw2, hl, hlt⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp,
        by rw [heq w hw]; exact hev, hb1, hb2, (fun hk => hnk ((keepsAt_congr h hle hle' hw).mp hk))⟩))
    · obtain ⟨n, size, owner, label, kind, purpose, hcr, hb1, hb2⟩ := hcov
      have hn : n < τ := by
        have hlt : n < pre.length := by
          rcases hcr with ⟨c₂, du, ly, shp, hev2⟩ | ⟨c₂, du, ly, shp, cv, hev2⟩ <;>
            exact (List.getElem?_eq_some_iff.mp hev2).1
        omega
      exact Or.inr (Or.inl (Or.inr ⟨c, hh, by rw [heq w hw]; exact hev,
        ⟨n, size, owner, label, kind, purpose, (created_congr h hn).mpr hcr, hb1, hb2⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ((freshAt_congr h hle hle' hw).mpr hF)))
    · obtain ⟨d, a, c, base, size, gen, owner, label, kind, purpose, hevU, hcd, hb1, hb2, hcr, hau, hno⟩ := hR
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨d, a, c, base, size, gen, owner, label, kind, purpose,
        by rw [heq w hw]; exact hevU, hcd, hb1, hb2, ?_, hau, ?_⟩)))
      · rcases hcr with ⟨du, ly, shp, hea⟩ | ⟨du, ly, shp, cv, hea⟩
        · exact Or.inl ⟨du, ly, shp, by rw [heq a (by omega)]; exact hea⟩
        · exact Or.inr ⟨du, ly, shp, cv, by rw [heq a (by omega)]; exact hea⟩
      · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        obtain ⟨h5, h6⟩ := hno a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        refine ⟨fun hev' => h5 ?_, fun content' hev' => h6 content' ?_⟩
        · rw [heq a' (by omega)] at hev'
          exact hev'
        · rw [heq a' (by omega)] at hev'
          exact hev'
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, by rw [heq w hw]; exact hfv⟩)))

/-- `FreshIn` only reads the events below its index. -/
theorem freshIn_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ l : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length)
    (hprelen : pre.length = τ) (herase : EraseCreatedBound dR evs domB τ) :
    (Execution.ofList evs domB dR).FreshIn τ l ↔ (Execution.ofList pre domB dR).FreshIn τ l := by
  unfold Execution.FreshIn
  constructor <;> rintro ⟨u, hF, hu, hcrash, hupd⟩
  · refine ⟨u, (freshAt_congr h hle hle' hu).mp hF, hu, ?_, ?_⟩
    · intro k hk1 hk2
      have hkτ : k < τ := by omega
      have hev := hcrash k hk1 hk2
      rwa [show (Execution.ofList evs domB dR).event k = evs[k]? from rfl, h k hkτ] at hev
    · intro w hw1 hw2
      obtain ⟨h1, h2, h3⟩ := hupd w hw1 hw2
      refine ⟨?_, ?_, ?_⟩
      · intro hdrain hU
        exact h1 (fun l' hl' => hdrain l' (by
          rw [show (Execution.ofList pre domB dR).event w = pre[w]? from rfl, ← h w hw2]
          exact hl')) ((updates_congr h hle hle' hw2 herase hprelen).mpr hU)
      · intro c base size gen owner label kind purpose d ly shp content hev' hcov
        exact h2 c base size gen owner label kind purpose d ly shp content (by
          rw [show (Execution.ofList evs domB dR).event w = evs[w]? from rfl, h w hw2]
          exact hev') hcov
      · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
        obtain ⟨k, hk1, hk2, hk3⟩ := h3 l' (by
          rw [show (Execution.ofList evs domB dR).event w = evs[w]? from rfl, h w hw2]
          exact hev') hl' w' hh' ee' (by
          rw [show (Execution.ofList evs domB dR).event w' = evs[w']? from rfl, h w' (by omega)]
          exact hev'') hw' hloc' hwlt
        refine ⟨k, hk1, hk2, ?_⟩
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
        · exact Or.inl (by
            show pre[k]? = some (.drainDev l)
            rw [← h k (by omega)]
            exact hk3)
        · exact Or.inr (Or.inl (by
            show pre[k]? = some .crash
            rw [← h k (by omega)]
            exact hk3))
        · exact Or.inr (Or.inr ⟨d, by
            show pre[k]? = some (.resetDev d)
            rw [← h k (by omega)]
            exact hk3⟩)
  · refine ⟨u, (freshAt_congr h hle hle' hu).mpr hF, hu, ?_, ?_⟩
    · intro k hk1 hk2
      have hkτ : k < τ := by omega
      have hev := hcrash k hk1 hk2
      rwa [show (Execution.ofList pre domB dR).event k = pre[k]? from rfl, ← h k hkτ] at hev
    · intro w hw1 hw2
      obtain ⟨h1, h2, h3⟩ := hupd w hw1 hw2
      refine ⟨?_, ?_, ?_⟩
      · intro hdrain hU
        exact h1 (fun l' hl' => hdrain l' (by
          rw [show (Execution.ofList evs domB dR).event w = evs[w]? from rfl, h w hw2]
          exact hl')) ((updates_congr h hle hle' hw2 herase hprelen).mp hU)
      · intro c base size gen owner label kind purpose d ly shp content hev' hcov
        exact h2 c base size gen owner label kind purpose d ly shp content (by
          rw [show (Execution.ofList pre domB dR).event w = pre[w]? from rfl, ← h w hw2]
          exact hev') hcov
      · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
        obtain ⟨k, hk1, hk2, hk3⟩ := h3 l' (by
          rw [show (Execution.ofList pre domB dR).event w = pre[w]? from rfl, ← h w hw2]
          exact hev') hl' w' hh' ee' (by
          rw [show (Execution.ofList pre domB dR).event w' = pre[w']? from rfl, ← h w' (by omega)]
          exact hev'') hw' hloc' hwlt
        refine ⟨k, hk1, hk2, ?_⟩
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
        · exact Or.inl (by
            show evs[k]? = some (.drainDev l)
            rw [h k (by omega)]
            exact hk3)
        · exact Or.inr (Or.inl (by
            show evs[k]? = some .crash
            rw [h k (by omega)]
            exact hk3))
        · exact Or.inr (Or.inr ⟨d, by
            show evs[k]? = some (.resetDev d)
            rw [h k (by omega)]
            exact hk3⟩)

/-- Freshness over an appended event, in index order. -/
theorem freshIn_append {evs : List Ev} {domB : Ctx → Nat} {e : Ev} {l : Loc}
    (herase : EraseCreatedBound dR (evs ++ [e]) domB evs.length) :
    (Execution.ofList (evs ++ [e]) domB dR).FreshIn (evs.length + 1) l ↔
    (((Execution.ofList evs domB dR).FreshIn evs.length l ∧ e ≠ .crash ∧
      ((∀ l', e = .drainDev l' → l' ≠ l) → ¬ (Execution.ofList (evs ++ [e]) domB dR).Updates evs.length l) ∧
      (¬ ∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size) ∧
      (∀ l', e = .drainDev l' → l' = l →
        ∀ w' hh' ee', evs[w']? = some (.devWrite hh' ee') → ee'.kind.writes = true → ee'.loc = l →
          w' < evs.length →
          ∃ k, w' < k ∧ k < evs.length ∧ (evs[k]? = some (.drainDev l) ∨ evs[k]? = some .crash ∨
            ∃ d, evs[k]? = some (.resetDev d)))) ∨
     (∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size ∧ ¬ (Execution.ofList (evs ++ [e]) domB dR).KeepsAt evs.length)) := by
  have hpt : ∀ a, a < evs.length → (evs ++ [e])[a]? = evs[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList (evs ++ [e]) domB dR).event evs.length = some e := by
    show (evs ++ [e])[evs.length]? = some e
    rw [List.getElem?_append_right (by simp)]
    simp
  have hle1 : evs.length + 1 ≤ (evs ++ [e]).length := by simp
  have hle2 : evs.length ≤ evs.length := le_rfl
  unfold Execution.FreshIn
  constructor
  · rintro ⟨u, hF, hu, hcrash, hupd⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · left
      have hF' : (Execution.ofList evs domB dR).FreshAt u l :=
        (freshAt_congr hpt (by simp) hle2 hlt).mp hF
      refine ⟨⟨u, hF', hlt, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        have hev := hcrash k hk1 (by omega)
        have hev' : (evs ++ [e])[k]? ≠ some .crash := hev
        rwa [hpt k hk2] at hev'
      · intro w hw1 hw2
        obtain ⟨h1, h2, h3⟩ := hupd w hw1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro hdrain hU
          exact h1 (fun l' hl' => hdrain l' (by
            show evs[w]? = some (.drainDev l')
            rw [← hpt w (by omega)]
            exact hl')) ((updates_congr hpt (by simp) le_rfl hw2 herase rfl).mpr hU)
        · intro c base size gen owner label kind purpose d ly shp content hev' hcov
          exact h2 c base size gen owner label kind purpose d ly shp content (by
            show (evs ++ [e])[w]? = some (.allocFresh c base size gen owner label kind purpose d ly shp content)
            rw [hpt w (by omega)]
            exact hev') hcov
        · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
          obtain ⟨k, hk1, hk2, hk3⟩ := h3 l' (by
            show (evs ++ [e])[w]? = some (.drainDev l')
            rw [hpt w (by omega)]
            exact hev') hl' w' hh' ee' (by
            show (evs ++ [e])[w']? = some (.devWrite hh' ee')
            rw [hpt w' (by omega)]
            exact hev'') hw' hloc' hwlt
          refine ⟨k, hk1, by omega, ?_⟩
          rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
          · exact Or.inl (by
              show evs[k]? = some (.drainDev l)
              rw [← hpt k (by omega)]
              exact hk3)
          · exact Or.inr (Or.inl (by
              show evs[k]? = some .crash
              rw [← hpt k (by omega)]
              exact hk3))
          · exact Or.inr (Or.inr ⟨d, by
              show evs[k]? = some (.resetDev d)
              rw [← hpt k (by omega)]
              exact hk3⟩)
      · intro hec
        subst hec
        exact hcrash evs.length hlt (by omega) hevlen
      · intro hdrain
        exact (hupd evs.length hlt (by omega)).1 (fun l' hl' => hdrain l' (by
          rw [hevlen] at hl'
          exact Option.some.inj hl'))
      · rintro ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, rfl, hb1, hb2⟩
        exact (hupd evs.length hlt (by omega)).2.1 c base size gen owner label kind purpose d ly shp content hevlen ⟨hb1, hb2⟩
      · intro l' hec hl' w' hh' ee' hev'' hw' hloc' hwlt
        have hlen' : evs.length < evs.length + 1 := by omega
        obtain ⟨k, hk1, hk2, hk3⟩ := (hupd evs.length hlt hlen').2.2 l' (by rw [hevlen]; exact congrArg some hec) hl'
          w' hh' ee' (by
            show (evs ++ [e])[w']? = some (.devWrite hh' ee')
            rw [hpt w' (by omega)]
            exact hev'') hw' hloc' hwlt
        refine ⟨k, hk1, by omega, ?_⟩
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
        · exact Or.inl (by rw [← hpt k (by omega)]; exact hk3)
        · exact Or.inr (Or.inl (by rw [← hpt k (by omega)]; exact hk3))
        · exact Or.inr (Or.inr ⟨d, by rw [← hpt k (by omega)]; exact hk3⟩)
    · right
      obtain ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, hev, hb1, hb2, hnk⟩ := hF
      rw [hevlen] at hev
      obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := Option.some.inj hev
      exact ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, rfl, hb1, hb2, hnk⟩
  · rintro (⟨⟨u, hF, hu, hcrash, hupd⟩, hecrash, hupdlen, hnoalloc, hdrain⟩ |
      ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, rfl, hb1, hb2, hnk⟩)
    · refine ⟨u, (freshAt_congr hpt (by simp) hle2 hu).mpr hF, by omega, ?_, ?_⟩
      · intro k hk1 hk2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
        · have hev := hcrash k hk1 hlt
          have hev' : evs[k]? ≠ some .crash := hev
          rwa [← hpt k hlt] at hev'
        · rw [hevlen]
          exact fun h => hecrash (Option.some.inj h)
      · intro w hw1 hw2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw2 with hlt | rfl
        · obtain ⟨h1, h2, h3⟩ := hupd w hw1 hlt
          refine ⟨?_, ?_, ?_⟩
          · intro hdrain hU
            exact h1 (fun l' hl' => hdrain l' (by
              show (evs ++ [e])[w]? = some (.drainDev l')
              rw [hpt w hlt]
              exact hl')) ((updates_congr hpt (by simp) le_rfl hlt herase rfl).mp hU)
          · intro c base size gen owner label kind purpose d ly shp content hev' hcov
            exact h2 c base size gen owner label kind purpose d ly shp content (by
              show evs[w]? = some (.allocFresh c base size gen owner label kind purpose d ly shp content)
              rw [← hpt w hlt]
              exact hev') hcov
          · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
            obtain ⟨k, hk1, hk2, hk3⟩ := h3 l' (by
              show evs[w]? = some (.drainDev l')
              rw [← hpt w hlt]
              exact hev') hl' w' hh' ee' (by
              show evs[w']? = some (.devWrite hh' ee')
              rw [← hpt w' (by omega)]
              exact hev'') hw' hloc' hwlt
            refine ⟨k, hk1, by omega, ?_⟩
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
            · exact Or.inl (by
                show (evs ++ [e])[k]? = some (.drainDev l)
                rw [hpt k (by omega)]
                exact hk3)
            · exact Or.inr (Or.inl (by
                show (evs ++ [e])[k]? = some .crash
                rw [hpt k (by omega)]
                exact hk3))
            · exact Or.inr (Or.inr ⟨d, by
                show (evs ++ [e])[k]? = some (.resetDev d)
                rw [hpt k (by omega)]
                exact hk3⟩)
        · refine ⟨?_, ?_, ?_⟩
          · intro hdrain
            exact hupdlen (fun l' hl' => hdrain l' (by rw [hevlen]; exact congrArg some hl'))
          · intro c base size gen owner label kind purpose d ly shp content hev' hcov
            exact hnoalloc ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
              Option.some.inj (hevlen.symm.trans hev'), hcov.1, hcov.2⟩
          · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
            obtain ⟨k, hk1, hk2, hk3⟩ := hdrain l' (by rw [hevlen] at hev'; exact Option.some.inj hev') hl' w' hh' ee' (by show evs[w']? = some (.devWrite hh' ee'); rw [← hpt w' (by omega)]; exact hev'') hw' hloc' hwlt
            refine ⟨k, hk1, by omega, ?_⟩
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩
            · exact Or.inl (by
                show (evs ++ [e])[k]? = some (.drainDev l)
                rw [hpt k (by omega)]
                exact hk3)
            · exact Or.inr (Or.inl (by
                show (evs ++ [e])[k]? = some .crash
                rw [hpt k (by omega)]
                exact hk3))
            · exact Or.inr (Or.inr ⟨d, by
                show (evs ++ [e])[k]? = some (.resetDev d)
                rw [hpt k (by omega)]
                exact hk3⟩)
    · refine ⟨evs.length, ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
        by rw [hevlen], hb1, hb2, hnk⟩, by omega, fun k hk1 hk2 => by omega, fun w hw1 hw2 => by omega⟩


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
    rw [List.getElem?_append_right (by simp)]
    simp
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
          simp [keyFlowsInto] at h3
        · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists.mp hl
          obtain ⟨l', o', k'⟩ := t
          refine ⟨l', o', k', ht.symm, ?_, ?_, ?_⟩ <;> simp [keyFlowsInto, Bool.and_eq_true, decide_eq_true_eq, ← ht] at h3 ⊢ <;> tauto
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
          simp [toCellKind, CellKind.withExec] at hk2 ⊢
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
      simpa [cellKey] using h.symm
    rw [hlk]
    have hkind2 : toCellKind cell.kind cell.exec = toCellKind kind exec := by
      rw [hkind1]
      cases kind with
      | data => simp [toCellKind, CellKind.withExec, hexec]
      | key => simp [toCellKind, CellKind.withExec]
      | nonce => simp [toCellKind, CellKind.withExec]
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
  · have h := hs run.length r (by simp [List.getElem?_append_right])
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
      by_cases h1 : allocAt b evs[τ]? = true <;> simp [h1]
    have hstep : (Execution.ofList evs domB dR).cellsAt (τ + 1) b =
        Execution.cellsStep ((Execution.ofList evs domB dR).event τ)
          ((Execution.ofList evs domB dR).cellsAt τ) b := rfl
    rw [hstep] at h
    have hevE : (Execution.ofList evs domB dR).event τ = evs[τ]? := rfl
    rw [hevE] at h
    by_cases halloc : allocAt b evs[τ]? = true
    · cases hev : evs[τ]? with
      | none =>
        simp [allocAt, hev] at halloc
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
          simp [allocAt, hev, allocKey]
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
          simp [allocAt, hev, allocKey]
        | _ => simp [allocAt, hev] at halloc
    · have hτ : ∃ st', (Execution.ofList evs domB dR).cellsAt τ b = some (sz, g, st') := by
        cases hev : evs[τ]? with
        | none =>
          refine ⟨st, ?_⟩
          simpa [Execution.cellsStep, hev] using h
        | some e =>
          cases e with
          | alloc c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp =>
            by_cases hb1 : b = b₁
            · subst hb1
              simp [allocAt, hev] at halloc
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
          | allocFresh c₁ b₁ s₁ g₁ o₁ l₁ k₁ p₁ du ly shp cv =>
            by_cases hb1 : b = b₁
            · subst hb1
              simp [allocAt, hev] at halloc
            · refine ⟨st, ?_⟩
              simpa [Execution.cellsStep, hev, hb1] using h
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
              simpa [Execution.cellsStep, hev, hb1] using h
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
              simpa [Execution.cellsStep, hev, hb1] using h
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
              simpa [Execution.cellsStep, hev, hb1] using h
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
          | _ =>
            refine ⟨st, ?_⟩
            simpa [Execution.cellsStep, hev] using h
      obtain ⟨st', hτ⟩ := hτ
      obtain ⟨a, c, o, l, k, pp, du, ly, shp, ha, hlk, hev'⟩ := ih b sz g st' hτ
      refine ⟨a, c, o, l, k, pp, du, ly, shp, by omega, ?_, hev'⟩
      rw [hlast]
      simp [halloc, hlk]

/-- Erasures in a reading erase cells created below their index: the creation is unique by
    fresh-generation, and the erased handle's cell was created before the erasure. -/
theorem eraseCreatedBound_append {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat}
    {run : Run} {r : Step} (hs : MemorySafe (State.empty dom dur) (run ++ [r])) :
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
        rw [cellsAt_after dom domB run w (Nat.le_of_lt hwlen) hh.base, hhbase, hcell]
        simp only [hhgen]
        rfl
      obtain ⟨a1, c1, o1, l1, k1, p1, du1, ly1, shp1, ha1, -, hev1⟩ :=
        cellsAt_some_creation w hh.base szc hh.gen stc hcells
      exact ⟨a1, c1, o1, l1, k1, p1, du1, ly1, shp1, szc, ha1, hev1⟩
    | _ =>
      simp [readStep, hstw2] at hstev
  have hfres : FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
      [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur) := by
    have h := reading_freshGen (dR := dur) (State.empty dom dur) (run ++ [r]) dom
    rwa [readRun_snoc] at h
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
      simp at hcr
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
      simpa using h.symm
    rw [hcr]
    simp [hcd, hlt]


/-- A device write for `l` stands pending among the first `n` events: written, not yet drained,
    crashed or reset away. -/
def PendingAt (evs : List Ev) (n l : Nat) : Prop :=
  ∃ w', w' < n ∧ (∃ hh ee, evs[w']? = some (.devWrite hh ee) ∧ ee.kind.writes = true ∧ ee.loc = l) ∧
    ∀ k, w' < k → k < n → evs[k]? ≠ some (.drainDev l) ∧ evs[k]? ≠ some .crash ∧
      ∀ d, evs[k]? ≠ some (.resetDev d)

/-- Pendingness over an appended event. -/
theorem pending_append {pre : List Ev} {e : Ev} {l : Nat} :
    PendingAt (pre ++ [e]) (pre.length + 1) l ↔
    (PendingAt pre pre.length l ∧ e ≠ .drainDev l ∧ e ≠ .crash ∧ ∀ d, e ≠ .resetDev d) ∨
    (∃ hh ee, e = .devWrite hh ee ∧ ee.kind.writes = true ∧ ee.loc = l) := by
  have hpt : ∀ a, a < pre.length → (pre ++ [e])[a]? = pre[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (pre ++ [e])[pre.length]? = some e := by
    rw [List.getElem?_append_right (by simp)]
    simp
  unfold PendingAt
  constructor
  · rintro ⟨w', hw', ⟨hh, ee, hev, hw2, hl⟩, hclear⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with hlt | rfl
    · left
      refine ⟨⟨w', hlt, ⟨hh, ee, by rwa [hpt w' hlt] at hev, hw2, hl⟩, ?_⟩, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        obtain ⟨h1, h2, h3⟩ := hclear k hk1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · rwa [hpt k hk2] at h1
        · rwa [hpt k hk2] at h2
        · intro d
          have := h3 d
          rwa [hpt k hk2] at this
      · intro h
        exact (hclear pre.length hlt (by omega)).1 (by rw [hevlen]; exact congrArg some h)
      · intro h
        exact (hclear pre.length hlt (by omega)).2.1 (by rw [hevlen]; exact congrArg some h)
      · intro d h
        exact (hclear pre.length hlt (by omega)).2.2 d (by rw [hevlen]; exact congrArg some h)
    · right
      rw [hevlen] at hev
      exact ⟨hh, ee, Option.some.inj hev, hw2, hl⟩
  · rintro (⟨⟨w', hw', hdev, hclear⟩, hne1, hne2, hne3⟩ | ⟨hh, ee, rfl, hw2, hl⟩)
    · refine ⟨w', by omega, ?_, ?_⟩
      · obtain ⟨hh, ee, hev, hw3, hl3⟩ := hdev
        exact ⟨hh, ee, by rw [hpt w' hw']; exact hev, hw3, hl3⟩
      · intro k hk1 hk2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
        · obtain ⟨h1, h2, h3⟩ := hclear k hk1 hlt
          refine ⟨?_, ?_, ?_⟩
          · rwa [← hpt k hlt] at h1
          · rwa [← hpt k hlt] at h2
          · intro d
            have := h3 d
            rwa [← hpt k hlt] at this
        · refine ⟨?_, ?_, ?_⟩
          · rw [hevlen]
            exact fun h => hne1 (Option.some.inj h)
          · rw [hevlen]
            exact fun h => hne2 (Option.some.inj h)
          · intro d
            rw [hevlen]
            exact fun h => hne3 d (Option.some.inj h)
    · refine ⟨pre.length, by omega, ⟨hh, ee, hevlen, hw2, hl⟩, ?_⟩
      intro k hk1 hk2
      omega

/-- A partial reset at the end zeroes a word exactly when the reset's zeroing reaches it. -/
theorem resetsAt_append {pre : List Ev} {domB : Ctx → Nat} {dur : Option (Nat × Nat)} {d l : Nat} :
    (Execution.ofList (pre ++ [.resetDev d]) domB dur).ResetsAt pre.length l ↔
    resetZeroes pre d l pre.length = true := by
  have hevlen : (Execution.ofList (pre ++ [.resetDev d]) domB dur).event pre.length =
      some (.resetDev d) := by
    show (pre ++ [.resetDev d])[pre.length]? = some (.resetDev d)
    rw [List.getElem?_append_right (by simp)]
    simp
  have hpt : ∀ a, a < pre.length → (pre ++ [.resetDev d])[a]? = pre[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  unfold resetZeroes
  constructor
  · rintro ⟨d', a, c, base, size, gen, owner, label, kind, purpose, hevU, hcdeq, hb1, hb2, hcr, hau, hno⟩
    have hd' : d' = d := by
      rw [hevlen] at hevU
      injection Option.some.inj hevU with hdd
      exact hdd.symm
    apply List.any_eq_true.mpr
    refine ⟨base, List.mem_range.mpr (by omega), ?_⟩
    have hlast : lastCreationAt pre base pre.length = some (c, size) := by
      apply lastCreationAt_stable hau
      · unfold lastCreationAt
        rcases hcr with ⟨du, ly, shp, hea⟩ | ⟨du, ly, shp, cv, hea⟩
        · have hea' : pre[a]? = some (.alloc c base size gen owner label kind purpose du ly shp) := by
            rw [← hpt a hau]
            exact hea
          simp [hea']
        · have hea' : pre[a]? = some (.allocFresh c base size gen owner label kind purpose du ly shp cv) := by
            rw [← hpt a hau]
            exact hea
          simp [hea']
      · intro i hi1 hi2 c' sz' g' o' l' k' p' d' y' q'
        obtain ⟨h5, h6⟩ := hno i c' sz' g' o' l' k' p' d' y' q' hi1 hi2
        refine ⟨fun hev' => h5 ?_, fun content' hev' => h6 content' ?_⟩ <;>
          · show (pre ++ [.resetDev d])[i]? = _
            rw [hpt i (by omega)]
            exact hev'
    rw [hlast]
    rw [hd'] at hcdeq
    simp [hcdeq, hb2]
  · intro h
    obtain ⟨b, hbmem, hb⟩ := List.any_eq_true.mp h
    have hb1 : b ≤ l := by
      have := List.mem_range.mp hbmem
      omega
    cases hl : lastCreationAt pre b pre.length with
    | none =>
      rw [hl] at hb
      cases hb
    | some p =>
      obtain ⟨c, size⟩ := p
      rw [hl] at hb
      have hb' : (decide (c = d) && decide (l < b + size)) = true := hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨a, hau, -, hcr, hno⟩ := lastCreationAt_spec hl
      rcases hcr with ⟨g', o', l', k', p', du, ly, shp, hea⟩ | ⟨g', o', l', k', p', du, ly, shp, cv', hea⟩
      · refine ⟨d, a, c, b, size, g', o', l', k', p', hevlen, hb'.1, hb1, hb'.2,
          Or.inl ⟨du, ly, shp, by
            show (pre ++ [.resetDev d])[a]? =
              some (.alloc c b size g' o' l' k' p' du ly shp)
            rw [hpt a hau]
            exact hea⟩, hau, ?_⟩
        intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        obtain ⟨h5, h6⟩ := hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q''
        refine ⟨fun hev' => h5 (by
          show pre[a']? = some (.alloc c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'')
          rw [← hpt a' (by omega)]
          exact hev'), fun content' hev' => h6 content' (by
          show pre[a']? = some (.allocFresh c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'' content')
          rw [← hpt a' (by omega)]
          exact hev')⟩
      · refine ⟨d, a, c, b, size, g', o', l', k', p', hevlen, hb'.1, hb1, hb'.2,
          Or.inr ⟨du, ly, shp, cv', by
            show (pre ++ [.resetDev d])[a]? =
              some (.allocFresh c b size g' o' l' k' p' du ly shp cv')
            rw [hpt a hau]
            exact hea⟩, hau, ?_⟩
        intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' h1 h2
        obtain ⟨h5, h6⟩ := hno a' h1 h2 c'' s'' g'' o'' l'' k'' p'' d'' y'' q''
        refine ⟨fun hev' => h5 (by
          show pre[a']? = some (.alloc c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'')
          rw [← hpt a' (by omega)]
          exact hev'), fun content' hev' => h6 content' (by
          show pre[a']? = some (.allocFresh c'' b s'' g'' o'' l'' k'' p'' d'' y'' q'' content')
          rw [← hpt a' (by omega)]
          exact hev')⟩


/-- Fresh content and pending device writes agree on A and on the reading, by induction on the
    run from the empty start. -/
theorem freshFree_iff {dom : Ctx → Domain} {dur : Option (Nat × Nat)} {domB : Ctx → Nat} (run : Run)
    (hs : MemorySafe (State.empty dom dur) run) (l : Loc) :
    (l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur).FreshIn
        (readRun (State.empty dom dur) [] run).length l) ∧
    (((State.empty dom dur).after run).devPending.find? (fun p => p.2.loc = l) ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l) := by
  induction run using List.reverseRecOn with
  | nil =>
    constructor
    · constructor
      · intro h
        simp [State.after, State.empty] at h
      · intro h
        obtain ⟨u, -, hu, -⟩ := h
        rw [show (readRun (State.empty dom dur) [] []).length = 0 from rfl] at hu
        omega
    · constructor
      · intro h
        rw [show ((State.empty dom dur).after []).devPending = [] from rfl] at h
        simp at h
      · intro h
        obtain ⟨w', hw', -⟩ := h
        rw [show (readRun (State.empty dom dur) [] []).length = 0 from rfl] at hw'
        omega
  | append_singleton run r ih =>
    obtain ⟨hsrun, hmsr⟩ := memorySafe_snoc hs
    obtain ⟨ih1, ih2⟩ := ih hsrun
    have hstate : (State.empty dom dur).after (run ++ [r]) =
        Step.apply ((State.empty dom dur).after run) r := by
      show List.foldl Step.apply (State.empty dom dur) (run ++ [r]) =
        Step.apply (List.foldl Step.apply (State.empty dom dur) run) r
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
    have hread : readRun (State.empty dom dur) [] (run ++ [r]) =
        readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r] :=
      readRun_snoc _ _ _ _
    have hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) := by
      have h := (vis_run dom run hsrun run.length le_rfl).1
      simpa using h
    have hcov : CovInv (readRun (State.empty dom dur) [] run) := by
      have h := (vis_run dom run hsrun run.length le_rfl).2
      simpa using h
    have hdurS : ((State.empty dom dur).after run).durRegion = dur := by
      rw [after_durRegion]
      rfl
    have hfres : FreshGen (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur) := by
      have h := reading_freshGen (dR := dur) (State.empty dom dur) (run ++ [r]) dom
      rwa [readRun_snoc] at h
    have herase : EraseCreatedBound dur (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB
      (readRun (State.empty dom dur) [] run).length := eraseCreatedBound_append hs
    have hevlen : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
        some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r) := by
      show (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[(readRun (State.empty dom dur) [] run).length]? =
        some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r)
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hstate, hread]
    have hlen2 : (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]).length =
        (readRun (State.empty dom dur) [] run).length + 1 := by simp
    rw [hlen2, freshIn_append herase, pending_append]
    have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length →
        (readRun (State.empty dom dur) [] run ++
          [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r])[a]? =
        (readRun (State.empty dom dur) [] run)[a]? := fun a ha => by
      rw [List.getElem?_append_left ha]
    have hevlen' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
        [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r]) domB dur).event
        (readRun (State.empty dom dur) [] run).length =
        some (readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) r) := hevlen
    constructor
    · cases r with
      | alloc c base size label kind purpose dstep layout exec shp =>
        have hevlen'' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
            [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
              (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).event
            (readRun (State.empty dom dur) [] run).length =
            some (.alloc c base size (Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1)) (((State.empty dom dur).after run).dom c) label
              (toCellKind kind exec) purpose dstep layout shp) := hevlen
        have hkeepsiff : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).KeepsAt
              (readRun (State.empty dom dur) [] run).length ↔
            ((State.empty dom dur).after run).keeps c base size label kind exec = true := by
          rw [keepsAt_iff (R := readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.alloc c base size label kind purpose dstep layout exec shp)])
            (evs := readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.alloc c base size label kind purpose dstep layout exec shp)]) (fun i _ => rfl) (by simp)]
          exact keepsIn_last_iff_keeps hvis hdurS (Or.inl (Option.some.inj (hevlen.symm.trans hevlen''))) rfl
        have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.alloc c base size label kind purpose dstep layout exec shp)]) domB dur).Updates
              (readRun (State.empty dom dur) [] run).length l ↔
            ¬ ((State.empty dom dur).after run).keeps c base size label kind exec = true ∧
              base ≤ l ∧ l < base + size := by
          unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
          simp only [hevlen'', reduceCtorEq, or_false, false_or, exists_false, Execution.FreshAt, Execution.ResetsAt]
          constructor
          · intro hU
            rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh, ee, hev', -, -, -, -, -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', hb1, hb2, hnk⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · simp at hev'
            · simp at hev'
            · obtain ⟨rfl, rfl, rfl, -, -, -, -, -, -, -, -⟩ := Option.some.inj hev'
              exact ⟨fun hk => hnk (hkeepsiff.mpr hk), hb1, hb2⟩
            · simp at hev'
            · simp at hF
            · simp at hR
            · simp at hfv
          · rintro ⟨hkeep, hb1, hb2⟩
            exact Or.inr (Or.inl (Or.inl ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
              (toCellKind kind exec), purpose, dstep, layout, shp, rfl, hb1, hb2,
              fun hk => hkeep (hkeepsiff.mp hk)⟩))
        by_cases hkeep : ((State.empty dom dur).after run).keeps c base size label kind exec = true
        · simp only [Step.apply, hkeep, ↓reduceIte, List.mem_filter, ih1]
          constructor
          · intro hold
            refine Or.inl ⟨hold.1, ?_, ?_, ?_, ?_⟩
            · exact fun h => by simp only [readStep, reduceCtorEq] at h
            · intro _ hU
              exact (hupd.mp hU).1 hkeep
            · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
              simp only [readStep, reduceCtorEq] at heq
            · intro l' heq' _ w' hh' ee' hev'' hw' hloc' hwlt
              simp only [readStep, reduceCtorEq] at heq'
          · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
              d', ly', shp', content', heq, -, -, -⟩)
            · refine ⟨holdF, ?_⟩
              simp only [Bool.true_or, eq_self_iff_true]
            · simp only [readStep, reduceCtorEq] at heq
        · have hkf : ((State.empty dom dur).after run).keeps c base size label kind exec = false := by
            cases hk : ((State.empty dom dur).after run).keeps c base size label kind exec with
            | false => rfl
            | true => exact absurd hk hkeep
          simp only [Step.apply, hkf, List.mem_filter, ih1, hupd, readStep, hevlen'', reduceCtorEq,
            Execution.FreshAt]
          constructor
          · intro hold
            obtain ⟨hold1, hold2⟩ := hold
            simp only [Bool.false_or] at hold2
            have hncov : ¬ (base ≤ l ∧ l < base + size) := by
              intro hcov
              rw [decide_eq_true hcov] at hold2
              simp only [Bool.not_true, Bool.false_eq_true] at hold2
            refine Or.inl ⟨hold1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
            · intro _ hU
              exact hncov ⟨(hupd.mp hU).2.1, (hupd.mp hU).2.2⟩
            · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
              simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
            · intro l' heq' _ w' hh' ee' hev'' hw' hloc' hwlt
              simp only [readStep, Option.some.injEq, reduceCtorEq] at heq'
          · rintro (⟨holdF, -, hcl1, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
              d', ly', shp', content', heq, -, -, -⟩)
            · refine ⟨holdF, ?_⟩
              by_cases hcov : base ≤ l ∧ l < base + size
              · exfalso
                exact hcl1 (fun l' hl' => by simp only [readStep, Option.some.injEq, reduceCtorEq] at hl') (hupd.mpr ⟨hkeep, hcov.1, hcov.2⟩)
              · simp only [decide_eq_false hcov, Bool.false_or, Bool.not_false, eq_self_iff_true]
            · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      | allocFresh c base size label kind purpose dstep layout exec shp content =>
        have hevlen' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
            [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
              (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB dur).event
            (readRun (State.empty dom dur) [] run).length =
            some (.allocFresh c base size (Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1)) (((State.empty dom dur).after run).dom c) label
              (toCellKind kind exec) purpose dstep layout shp content) := hevlen
        have hkeepsiff : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.allocFresh c base size label kind purpose dstep layout exec shp content)]) domB dur).KeepsAt
              (readRun (State.empty dom dur) [] run).length ↔
            ((State.empty dom dur).after run).keeps c base size label kind exec = true := by
          rw [keepsAt_iff (R := readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.allocFresh c base size label kind purpose dstep layout exec shp content)])
            (evs := readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.allocFresh c base size label kind purpose dstep layout exec shp content)]) (fun i _ => rfl) (by simp)]
          exact keepsIn_last_iff_keeps hvis hdurS (Or.inr ⟨content, Option.some.inj (hevlen.symm.trans hevlen')⟩) rfl
        by_cases hkeep : ((State.empty dom dur).after run).keeps c base size label kind exec = true
        · simp only [Step.apply, hkeep, ↓reduceIte, List.mem_filter, ih1, readStep, hevlen', reduceCtorEq,
            Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt,
            Execution.Faults, hkeepsiff]
          constructor
          · intro hold
            refine Or.inl ⟨hold.1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
            · intro _ hU
              rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
                (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
                 ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
              · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
              · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
              · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
              · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
              · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', hb1, hb2, hnk⟩ := hF
                exact hnk (hkeepsiff.mpr hkeep)
              · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
                exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
              · exact absurd (hevlen'.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2⟩
              obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -⟩ := heq
              obtain ⟨hold1, hold2⟩ := hold
              exact absurd (show base ≤ l ∧ l < base + size from ⟨hb1, hb2⟩) (by
                intro hcov
                rw [decide_eq_true hcov] at hold2
                simp only [Bool.not_true, Bool.false_eq_true] at hold2)
            · intro l' heq' _ w' hh' ee' hev'' hw' hloc' hwlt
              exact heq'.elim
          · rintro (⟨holdF, -, hcl1, hcl2, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2, hnk⟩)
            · refine ⟨holdF, ?_⟩
              by_cases hcov : base ≤ l ∧ l < base + size
              · exfalso
                exact hcl2 ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
                  (toCellKind kind exec), purpose, dstep, layout, shp, content,
                  Option.some.inj (hevlen.symm.trans hevlen'), hcov.1, hcov.2⟩
              · simp only [decide_eq_false hcov, hcov, decide_false, Bool.not_false, not_false_eq_true, eq_self_iff_true]
            · obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := Eq.symm heq
              exact absurd hkeep (fun hk => hnk (hkeepsiff.mpr hk))
        · have hkf : ((State.empty dom dur).after run).keeps c base size label kind exec = false := by
            cases hk : ((State.empty dom dur).after run).keeps c base size label kind exec with
            | false => rfl
            | true => exact absurd hk hkeep
          have happly : (Step.apply ((State.empty dom dur).after run)
              (.allocFresh c base size label kind purpose dstep layout exec shp content)).freshFree =
              (List.range size).map (fun k => base + k) ++
                ((State.empty dom dur).after run).freshFree.filter (fun l => !decide (base ≤ l ∧ l < base + size)) := by
            simp only [Step.apply, hkf, ↓reduceIte] <;> rfl
          constructor
          · intro hold
            rw [happly] at hold
            simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter] at hold
            rcases hold with ⟨k, hk1, hk2⟩ | ⟨hold1, hold2⟩
            · have hk2' : base + k = l := hk2
              exact Or.inr ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
                (toCellKind kind exec), purpose, dstep, layout, shp, content, rfl,
                by rw [← hk2']; exact Nat.le_add_right base k,
                by rw [← hk2']; exact Nat.add_lt_add_left hk1 base,
                fun hk => by have hkk := hkeepsiff.mp hk; rw [hkf] at hkk; cases hkk⟩
            · have hncov : ¬ (base ≤ l ∧ l < base + size) := by
                intro hcov
                rw [decide_eq_true hcov] at hold2
                simp only [Bool.not_true, Bool.false_eq_true] at hold2
              refine Or.inl ⟨ih1.mp hold1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
              · intro _ hU
                simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt,
                  Execution.ResetsAt, Execution.Faults, hevlen', reduceCtorEq, or_false, false_or] at hU
                rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
                  (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
                   ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
                · simp at hev'
                · simp at hev'
                · simp at hev'
                · simp at hev'
                · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', hb1, hb2, -⟩ := hF
                  obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := Option.some.inj hev'
                  exact hncov ⟨hb1, hb2⟩
                · simp at hR
                · simp at hfv
              · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2⟩
                simp only [readStep] at heq
                obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -⟩ := heq
                exact hncov ⟨hb1, hb2⟩
              · intro l' heq' _ w' hh' ee' hev'' hw' hloc' hwlt
                simp only [readStep, reduceCtorEq] at heq'
          · have happly : (Step.apply ((State.empty dom dur).after run)
                (.allocFresh c base size label kind purpose dstep layout exec shp content)).freshFree =
                (List.range size).map (fun k => base + k) ++
                  ((State.empty dom dur).after run).freshFree.filter (fun l => !decide (base ≤ l ∧ l < base + size)) := by
              simp only [Step.apply, hkf, ↓reduceIte] <;> rfl
            rintro (⟨holdF, -, hcl1, hcl2, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, hb1, hb2, hnk⟩)
            · rw [happly]
              simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_filter]
              refine Or.inr ⟨ih1.mpr holdF, ?_⟩
              by_cases hcov : base ≤ l ∧ l < base + size
              · exfalso
                exact hcl1 (fun l' hl' => by simp only [readStep, Option.some.injEq, reduceCtorEq] at hl')
                  (Or.inr (Or.inr (Or.inl ⟨c, base, size, Option.elim (((State.empty dom dur).after run).cells base) (0 : Nat) (fun cell : Cell => cell.gen + 1), ((State.empty dom dur).after run).dom c, label,
                    (toCellKind kind exec), purpose, dstep, layout, shp, content, hevlen', hcov.1, hcov.2,
                    fun hk => by have hkk := hkeepsiff.mp hk; rw [hkf] at hkk; cases hkk⟩)))
              · simp only [hcov, decide_false, Bool.not_false]
            · simp only [readStep] at heq
              obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -, -⟩ := heq
              rw [happly]
              simp only [List.mem_append, List.mem_map, List.mem_range]
              exact Or.inl ⟨l - base, by omega, by omega⟩

      | access c via ev authBy dstep =>
        have hevlen' := hevlen
        have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.access c via ev authBy dstep)]) domB dur).Updates
              (readRun (State.empty dom dur) [] run).length l ↔
            ev.kind.writes = true ∧ ev.loc = l := by
          unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
          constructor
          · intro hU
            rcases hU with (⟨hh, e', a', d', hev', hw', hl'⟩ | ⟨l', w', hh, ee, hev', -, -, -, -, -⟩) |
              (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
               ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
            · obtain ⟨-, -, -, -⟩ := Option.some.inj (hevlen'.symm.trans hev')
              exact ⟨hw', hl'⟩
            · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', hev', -, -, -⟩ := hF
              exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · obtain ⟨d', a', c', b', s', g', o', lab', k', p', hev', -⟩ := hR
              exact absurd (hevlen'.symm.trans hev') (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
            · exact absurd (hevlen'.symm.trans hfv) (by simp only [readStep, Option.some.injEq, reduceCtorEq, not_false_eq_true])
          · rintro ⟨hw', hl'⟩
            exact Or.inl (Or.inl ⟨toHandle via, _, _, _, hevlen', hw', hl'⟩)
        by_cases hw : ev.kind.writes = true
        · simp only [Step.apply, hw, List.mem_filter, ih1, hupd, readStep, hevlen', reduceCtorEq]
          constructor
          · rintro ⟨hold1, hold2⟩
            exact Or.inl ⟨hold1, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun _ hU => hold2 (hupd.mp hU).2,
              fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun _ _ _ _ _ _ _ _ => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at *)⟩
          · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
              d', ly', shp', content', heq, -, -, -⟩)
            · refine ⟨holdF, ?_⟩
              by_contra hloc
              exact (Or.inl ⟨toHandle via, _, _, _, hevlen', hw, hloc.symm⟩ :
                (Execution.ofList (readRun (State.empty dom dur) [] run ++
                  [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                    (.access c via ev authBy dstep)]) domB dur).Updates
                  (readRun (State.empty dom dur) [] run).length l) |>.elim (fun _ => by
                have hU := Or.inl (Or.inl ⟨toHandle via, _, _, _, hevlen', hw, hloc.symm⟩ :
                  (Execution.ofList (readRun (State.empty dom dur) [] run ++
                    [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                      (.access c via ev authBy dstep)]) domB dur).Updates
                    (readRun (State.empty dom dur) [] run).length l)
                exact absurd hloc (by simp [hloc] at hU ⊢; exact hU))
            · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
        · have hrf : ev.kind.writes = false := by
            cases h : ev.kind.writes with
            | false => rfl
            | true => exact absurd h hw
          simp only [Step.apply, hrf, ih1, hupd, readStep, hevlen', reduceCtorEq]
          constructor
          · intro hold
            exact Or.inl ⟨hold, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun _ hU => (hupd.mp hU).1 (by simp [hrf] at hw), fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), fun _ _ _ _ _ _ _ _ => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at *)⟩
          · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose',
              d', ly', shp', content', heq, -, -, -⟩)
            · exact holdF
            · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      | devWrite c via ev =>
        have hupd : ¬ (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.devWrite c via ev)]) domB dur).Updates
              (readRun (State.empty dom dur) [] run).length l := by
          intro hU
          have hevlen' : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.devWrite c via ev)]) domB dur).event
              (readRun (State.empty dom dur) [] run).length =
              some (.devWrite (toHandle via) ev) := hevlen
          unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults at hU
          simp only [hevlen', reduceCtorEq, or_false, false_or, exists_false, Execution.FreshAt, Execution.ResetsAt] at hU
          rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
            (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
             ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
          · simp at hev'
          · simp at hev'
          · simp at hev'
          · simp at hev'
          · simp at hF
          · simp at hR
          · simp at hfv
        simp only [Step.apply, ih1, hupd, readStep, hevlen, reduceCtorEq]
        tauto

      | drainDev l0 =>
        by_cases hl : l0 = l
        · subst hl
          by_cases hfind : ((State.empty dom dur).after run).devPending.find? (fun p => p.2.loc = l) = none
          · simp only [Step.apply, hfind, ih1, readStep, Execution.Updates, Execution.WritesAt,
              Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
            constructor
            · intro hold
              refine Or.inl ⟨hold, fun h => (by simp only [readStep, Option.some.injEq, reduceCtorEq] at h), ?_, ?_, ?_⟩
              · intro hdrain hU
                simp only [Execution.Updates, Execution.WritesAt, Execution.Zeroes, Execution.FreshAt,
                  Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq] at hU
                rcases hU with (⟨hh, e', a', d', hev', -, -⟩ | ⟨l', w', hh', ee', hev', -, -, -, -, -⟩) |
                  (⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', hev', -, -, -⟩ |
                   ⟨cc, hh2, hev', -⟩) | hF | hR | ⟨v, hfv⟩
                · simp at hev'
                · obtain ⟨rfl, -, -, -, -, -⟩ := Option.some.inj hev'
                  have hpend : PendingAt (readRun (State.empty dom dur) [] run)
                      (readRun (State.empty dom dur) [] run).length l :=
                    ih2.mpr (by simp [hfind])
                  obtain ⟨w', hw', ⟨hhx, eex, hevx, hw3, hlx⟩, hclearx⟩ := hpend
                  exact (hclearx w' (by omega) hlt).elim
                · simp at hev'
                · simp at hev'
                · simp at hF
                · simp at hR
                · simp at hfv
              · rintro ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -⟩
                simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
              · intro l' heq' hl' w' hh' ee' hev'' hw' hloc' hwlt
                by_cases hcl : ∃ k, w' < k ∧ k < (readRun (State.empty dom dur) [] run).length ∧
                    ((readRun (State.empty dom dur) [] run)[k]? = some (.drainDev l) ∨
                      (readRun (State.empty dom dur) [] run)[k]? = some .crash ∨
                      ∃ d, (readRun (State.empty dom dur) [] run)[k]? = some (.resetDev d))
                · exact hcl
                · exfalso
                  apply ih2.mp (s := ((State.empty dom dur).after run)) (l := l) |>.mpr
                  exact ⟨w', hwlt, ⟨hh', ee', hev'', hw', hloc'⟩, fun k hk1 hk2 => by
                    have hk3 : ¬ (((readRun (State.empty dom dur) [] run)[k]? = some (.drainDev l)) ∨
                        ((readRun (State.empty dom dur) [] run)[k]? = some .crash) ∨
                        ∃ d, (readRun (State.empty dom dur) [] run)[k]? = some (.resetDev d)) :=
                      fun h => hcl ⟨k, hk1, hk2, h⟩
                    simp only [not_or] at hk3
                    exact hk3⟩
            · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
              · exact holdF
              · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
          · simp only [Step.apply, hfind, ih1, readStep, Execution.Updates, Execution.WritesAt,
              Execution.Zeroes, Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
              Option.isSome_iff_ne_none]
            constructor
            · intro hold
              exact absurd hold (by simp)
            · rintro (⟨holdF, -, -, -, -⟩ | ⟨c', base', size', gen', owner', label', kind', purpose', d', ly', shp', content', heq, -, -, -⟩)
              · obtain ⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩ : PendingAt (readRun (State.empty dom dur) [] run)
                    (readRun (State.empty dom dur) [] run).length l :=
                  ih2.mpr (by simp [hfind])
                exact absurd ⟨w', hwlt, ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩ (by simp [hfind] at hfind ⊢; exact hfind)
              · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
        · simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
            Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq, ih2]
          tauto
      | erase c via =>
        have hmsr' : memorySafeAt ((State.empty dom dur).after run) (.erase c via) := hmsr
        obtain ⟨⟨-, cell, hcell, -, hgen⟩, -⟩ := hmsr'
        have hsize : (((State.empty dom dur).after run).cells via.loc).elim 1 (fun cell => cell.size) = cell.size := by
          rw [hcell]
          rfl
        have hcov : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.erase c via)]) domB dur).Covers (toHandle via) l ↔ via.loc ≤ l ∧ l < via.loc + cell.size := by
          have hcells : (Execution.ofList (readRun (State.empty dom dur) [] run ++
                [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                  (.erase c via)]) domB dur).cellsAt (readRun (State.empty dom dur) [] run).length via.loc =
              some (cell.size, via.gen, cell.state) := by
            rw [cellsAt_congr hpt]
            rw [cellsAt_after dom domB run (readRun (State.empty dom dur) [] run).length (by
              rw [readRun_length]
              simp) via.loc]
            simp only [readRun_length, List.length_nil, hcell, Option.map_some, hgen]
            rfl
          obtain ⟨a0, c₀, o₀, l₀, k₀, p₀, du₀, ly₀, shp₀, ha0, -, hev0⟩ :=
            cellsAt_some_creation (readRun (State.empty dom dur) [] run).length via.loc cell.size via.gen cell.state hcells
          constructor
          · rintro ⟨n, size, owner, label, kind, purpose, hcr, hb1, hb2⟩
            have hn : n < (readRun (State.empty dom dur) [] run).length + 1 :=
              herase (readRun (State.empty dom dur) [] run).length c (toHandle via) (by omega) hevlen
                n size owner label kind purpose hcr
            have hna : n = a0 := by
              by_contra hne2
              rcases hcr with ⟨c₂, du₂, ly₂, shp₂, hev2⟩ | ⟨c₂, du₂, ly₂, shp₂, cv₂, hev2⟩ <;>
                rcases hev0 with hev0 | ⟨cv0, hev0⟩
              · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
                  du₂ du₀ ly₂ ly₀ shp₂ shp₀ (fun _ => 0) (fun _ => 0) hne2 (Or.inl hev2) (Or.inl hev0)
              · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
                  du₂ du₀ ly₂ ly₀ shp₂ shp₀ (fun _ => 0) cv0 hne2 (Or.inl hev2) (Or.inr hev0)
              · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
                  du₂ du₀ ly₂ ly₀ shp₂ shp₀ cv₂ (fun _ => 0) hne2 (Or.inr hev2) (Or.inl hev0)
              · exact hfres n a0 c₂ c₀ via.loc size cell.size via.gen owner o₀ label l₀ kind k₀ purpose p₀
                  du₂ du₀ ly₂ ly₀ shp₂ shp₀ cv₂ cv0 hne2 (Or.inr hev2) (Or.inr hev0)
            subst hna
            constructor
            · exact hb1
            · have hsizeeq : size = cell.size := by
                rcases hev0 with hev0 | ⟨cv0, hev0⟩ <;> simp at hev0 ⊢ <;> tauto
              omega
          · rintro ⟨hb1, hb2⟩
            refine ⟨a0, cell.size, o₀, l₀, k₀, p₀, ?_, hb1, hb2⟩
            rcases hev0 with hev0 | ⟨cv0, hev0⟩
            · exact Or.inl ⟨du₀, ly₀, shp₀, by rw [List.getElem?_append_left (by omega : a0 < (readRun (State.empty dom dur) [] run).length)]; exact hev0⟩
            · exact Or.inr ⟨du₀, ly₀, shp₀, cv0, by rw [List.getElem?_append_left (by omega : a0 < (readRun (State.empty dom dur) [] run).length)]; exact hev0⟩
        simp only [Step.apply, hsize, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
          Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq, hcov]
        tauto
      | fault l₀ v =>
        simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
          Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
          and_true, true_and, or_false]
      | crash =>
        simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
          Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq]
      | resetDev d =>
        have hupd : (Execution.ofList (readRun (State.empty dom dur) [] run ++
              [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
                (.resetDev d)]) domB dur).Updates (readRun (State.empty dom dur) [] run).length l ↔
            resetZeroes (readRun (State.empty dom dur) [] run) d l (readRun (State.empty dom dur) [] run).length = true := by
          unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
          simp only [hevlen, reduceCtorEq, or_false, false_or, exists_false, Execution.FreshAt, Execution.ResetsAt,
            resetsAt_append]
          tauto
        simp only [Step.apply, ih1, readStep, hevlen, hupd, reduceCtorEq, resetZeroes_iff_devCell hvis]
        simp only [List.mem_filter, List.any_eq_true]
        tauto
      | _ =>
        simp only [Step.apply, ih1, readStep, Execution.Updates, Execution.WritesAt, Execution.Zeroes,
          Execution.FreshAt, Execution.ResetsAt, Execution.Faults, hevlen, reduceCtorEq,
          and_true, true_and, or_false]
    · cases r with
      | devWrite c via ev =>
        by_cases hl : ev.loc = l
        · have hmsr' : memorySafeAt ((State.empty dom dur).after run) (.devWrite c via ev) := hmsr
          have hwk : ev.kind = .write := hmsr'
          simp only [Step.apply, hl, List.find?_cons, decide_eq_true_eq, reduceCtorEq, ih2, PendingAt, readStep, hevlen]
          constructor
          · intro _
            exact Or.inr ⟨toHandle via, ev, rfl, by simp [AccessKind.writes, hwk], hl⟩
          · rintro (⟨-, -, -, -⟩ | ⟨hh, ee, heq, hw3, hl3⟩)
            · simp [hl, readStep] at heq
            · simp [hl] at hl3
              rw [hl] at hl3
              simp [hl3] at heq
              exact (by simp : (ev.loc = l → ev.loc = l) hl3).elim
        · simp only [Step.apply, hl, List.find?_cons, decide_eq_false, ih2, PendingAt, readStep, hevlen,
            reduceCtorEq]
          constructor
          · intro h
            obtain ⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩ := ih2.mpr h
            refine Or.inl ⟨⟨w', by omega, ⟨hh', ee', by rw [hpt w' (by omega)]; exact hev', hw3, hl3⟩, ?_⟩, ?_, ?_, ?_⟩
            · intro k hk1 hk2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
              · obtain ⟨h1, h2, h3⟩ := hclearx k hk1 hlt
                refine ⟨?_, ?_, ?_⟩
                · rwa [hpt k hlt] at h1
                · rwa [hpt k hlt] at h2
                · intro d
                  have := h3 d
                  rwa [hpt k hlt] at this
              · refine ⟨?_, ?_, ?_⟩
                · rw [hevlen]
                  exact fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h
                · rw [hevlen]
                  exact fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h
                · intro d
                  rw [hevlen]
                  exact fun h => by simp only [readStep, Option.some.injEq, reduceCtorEq] at h
            · simp [readStep]
            · simp [readStep]
            · intro d
              simp [readStep]
          · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
            · exact ih2.mp ⟨w', by omega, ⟨hh', ee', by rwa [hpt w' (by omega)] at hev'; exact hev', hw3, hl3⟩, fun k hk1 hk2 => by
                obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
                exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
                  fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
            · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
              rw [← heq] at hl3
              exact absurd hl3 hl
      | drainDev l₀ =>
        by_cases hl : l₀ = l
        · subst hl
          simp only [Step.apply, List.find?_eq_none, List.mem_filter, PendingAt, readStep, hevlen, ih2,
            reduceCtorEq]
          constructor
          · intro h
            exact absurd h (by simp)
          · rintro (⟨⟨w', hw', -, hclearx⟩, hne1, -, -⟩ | ⟨hh, ee, heq, -, -⟩)
            · exact absurd rfl hne1
            · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
        · simp only [Step.apply, List.find?_eq_none, List.mem_filter, ih2, PendingAt, readStep, hevlen,
            reduceCtorEq, hl]
          constructor
          · intro h
            refine Or.inl ⟨?_, ?_, ?_, ?_⟩
            · obtain ⟨w', hw', hdev, hclearx⟩ := h
              exact ⟨w', by omega, hdev, fun k hk1 hk2 => by
                obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
                exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
                  fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
            · simp [readStep, hl]
            · simp [readStep]
            · intro d
              simp [readStep]
          · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
            · refine ⟨w', by omega, ⟨hh', ee', by rwa [hpt w' (by omega)] at hev'; exact hev', hw3, hl3⟩, fun k hk1 hk2 => by
                obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
                exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
                  fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
            · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      | crash =>
        simp only [Step.apply, ih2, PendingAt, readStep, hevlen, reduceCtorEq]
        constructor
        · intro h
          simp at h
        · rintro (⟨-, -, -, hne, -⟩ | ⟨hh, ee, heq, -, -⟩)
          · exact absurd rfl hne
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      | resetDev d =>
        simp only [Step.apply, ih2, PendingAt, readStep, hevlen, reduceCtorEq]
        constructor
        · intro h
          simp at h
        · rintro (⟨-, -, -, -, hne⟩ | ⟨hh, ee, heq, -, -⟩)
          · exact absurd rfl (hne d)
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
      | _ =>
        simp only [Step.apply, ih2, PendingAt, readStep, hevlen, reduceCtorEq, hpt]
        constructor
        · intro h
          obtain ⟨w', hw', hdev, hclearx⟩ := ih2.mp h
          refine Or.inl ⟨⟨w', by omega, ?_, ?_⟩, by simp [readStep], by simp [readStep], by intro d; simp [readStep]⟩
          · obtain ⟨hh', ee', hev', hw3, hl3⟩ := hdev
            exact ⟨hh', ee', by rw [hpt w' (by omega)]; exact hev', hw3, hl3⟩
          · intro k hk1 hk2
            obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
            refine ⟨?_, ?_, ?_⟩
            · rwa [hpt k (by omega)] at h1
            · rwa [hpt k (by omega)] at h2
            · intro d
              have := h3 d
              rwa [hpt k (by omega)] at this
        · rintro (⟨⟨w', hw', ⟨hh', ee', hev', hw3, hl3⟩, hclearx⟩, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
          · exact ih2.mpr ⟨w', by omega, ⟨hh', ee', by rwa [hpt w' (by omega)] at hev'; exact hev', hw3, hl3⟩,
              fun k hk1 hk2 => by
                obtain ⟨h1, h2, h3⟩ := hclearx k hk1 (by omega)
                exact ⟨fun h => h1 (by rwa [hpt k (by omega)] at h), fun h => h2 (by rwa [hpt k (by omega)] at h),
                  fun d h => h3 d (by rwa [hpt k (by omega)] at h)⟩⟩
          · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
end Gabbro.Core.AB
