module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Mathlib.Data.List.Induction
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Sim.Base


/-
  Congruence of the cell-table readings under a common prefix, split out of `FreshFreeA`
  for size.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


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
      (Execution.ofList evs domB dR (ua0 := ua)).cellsAt τ b = (Execution.ofList pre domB dR (ua0 := ua)).cellsAt τ b := by
  intro τ
  induction τ with
  | zero => intro _ b; rfl
  | succ τ ih =>
    intro h b
    show Execution.cellsStep ((Execution.ofList evs domB dR (ua0 := ua)).event τ)
        ((Execution.ofList evs domB dR (ua0 := ua)).cellsAt τ) b =
      Execution.cellsStep ((Execution.ofList pre domB dR (ua0 := ua)).event τ)
        ((Execution.ofList pre domB dR (ua0 := ua)).cellsAt τ) b
    rw [show (Execution.ofList evs domB dR (ua0 := ua)).event τ = evs[τ]? from rfl,
      show (Execution.ofList pre domB dR (ua0 := ua)).event τ = pre[τ]? from rfl, h τ (by omega)]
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
  by_cases h1 : allocAt b evs[τ]? = true <;> simp only [h1, ↓reduceIte] <;> rfl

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
    (Execution.ofList evs domB dR (ua0 := ua)).KeepsAt u ↔ (Execution.ofList pre domB dR (ua0 := ua)).KeepsAt u := by
  have hu1 : u < evs.length := by omega
  have hu2 : u < pre.length := by omega
  rw [keepsAt_iff (R := evs) (evs := evs) (fun i _ => rfl) hu1,
    keepsAt_iff (R := pre) (evs := pre) (fun i _ => rfl) hu2, keepsIn_congr h hu]

/-- `Created` at an index below the bound only reads that event. -/
theorem created_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ n base size gen owner label purpose : Nat} {kind : CellKind}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hn : n < τ) :
    (Execution.ofList evs domB dR (ua0 := ua)).Created n base size gen owner label kind purpose ↔
    (Execution.ofList pre domB dR (ua0 := ua)).Created n base size gen owner label kind purpose := by
  unfold Execution.Created
  have heq : (Execution.ofList evs domB dR (ua0 := ua)).event n = (Execution.ofList pre domB dR (ua0 := ua)).event n := h n hn
  rw [heq]

/-- `FreshAt` only reads the events at or below its index. -/
theorem freshAt_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ u l : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length) (hu : u < τ) :
    (Execution.ofList evs domB dR (ua0 := ua)).FreshAt u l ↔ (Execution.ofList pre domB dR (ua0 := ua)).FreshAt u l := by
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
def EraseCreatedBound (dR : Option (Nat × Nat)) (ua : Nat → Nat) (evs : List Ev) (domB : Ctx → Nat) (τ : Nat) : Prop :=
  ∀ (w : Nat) (c : Ctx) (hh : Handle), w < τ →
    (Execution.ofList evs domB dR (ua0 := ua)).event w = some (.erase c hh) →
    ∀ n size owner label kind purpose,
      (Execution.ofList evs domB dR (ua0 := ua)).Created n hh.base size hh.gen owner label kind purpose → n < τ

/-- `Updates` only reads the events at or below its index, given that erasures below the bound
    erase cells created below the bound and the shorter list has exactly the bound's length. -/
theorem updates_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ w l : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length) (hw : w < τ)
    (herase : EraseCreatedBound dR ua evs domB τ) (hprelen : pre.length = τ) :
    (Execution.ofList evs domB dR (ua0 := ua)).Updates w l ↔ (Execution.ofList pre domB dR (ua0 := ua)).Updates w l := by
  have heq : ∀ a, a < τ → (Execution.ofList evs domB dR (ua0 := ua)).event a = (Execution.ofList pre domB dR (ua0 := ua)).event a :=
    fun a ha => h a ha
  unfold Execution.Updates Execution.WritesAt Execution.Zeroes Execution.Faults
  constructor <;> intro hup
  · rcases hup with (⟨hh, e, a, d, hev, hw2, hl⟩ | ⟨l', w', hh, ee, hev, hl', hew, hw2, hl, hlt⟩ |
      ⟨hh, ee, vv, w', hev, hl', hew, hww, hlw, hltw, hseg⟩ | ⟨l', vv, hev, hl'⟩) |
      (⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, hev, hb1, hb2, hnk⟩ |
       ⟨c, hh, hev, hcov⟩) | hF | hR | ⟨v, hfv⟩
    · exact Or.inl (Or.inl ⟨hh, e, a, d, by rw [← heq w hw]; exact hev, hw2, hl⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨l', w', hh, ee, by rw [← heq w hw]; exact hev, hl',
        by rw [← heq w' (by omega)]; exact hew, hw2, hl, hlt.1,
        fun w' h' e' h1 h2 hev' hw'w => by
          rcases hlt.2.1 w' h' e' h1 h2 ((heq w' (by omega)).trans hev') hw'w with hh | ⟨k, hk1, hk2, hkEv⟩
          · exact Or.inl hh
          · refine Or.inr ⟨k, hk1, hk2, ?_⟩
            rcases hkEv with hd | hc | ⟨d, hd⟩ | ⟨v', hd, hdId⟩
            · exact Or.inl ((heq k (by omega)).symm.trans hd)
            · exact Or.inr (Or.inl ((heq k (by omega)).symm.trans hc))
            · exact Or.inr (Or.inr (Or.inl ⟨d, (heq k (by omega)).symm.trans hd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨v', (heq k (by omega)).symm.trans hd, by
                have h1 := hdId
                unfold identAlive at h1 ⊢
                rw [← identState_congr (f := (Execution.ofList pre domB dR (ua0 := ua)).event)
                  (g := (Execution.ofList evs domB dR (ua0 := ua)).event)
                  (fun j hj => (heq j (by omega)).symm)] at h1
                exact h1⟩)),
        fun k h1 h2 hk => hlt.2.2.1 k h1 h2 ((heq k (by omega)).trans hk),
        fun k h1 h2 hk => hlt.2.2.2.1 k h1 h2 ((heq k (by omega)).trans hk),
        fun k h1 h2 d hk => hlt.2.2.2.2.1 k h1 h2 d ((heq k (by omega)).trans hk),
        by
          unfold identAlive at hlt ⊢
          rw [identState_congr (f := (Execution.ofList pre domB dR (ua0 := ua)).event)
            (g := (Execution.ofList evs domB dR (ua0 := ua)).event) (fun j hj => (heq j (by omega)).symm)]
          exact hlt.2.2.2.2.2⟩))
    · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w', ?_, hl',
        ⟨?_, hww, hlw, hltw, ?_⟩⟩)))
      · rw [← heq w hw]; exact hev
      · rw [← heq w' (by omega)]; exact hew
      refine ⟨fun k hk1 hk2 => ⟨?_, ?_, ?_⟩, ?_⟩
      · intro hkEv
        exact absurd ((heq k (by omega)).trans hkEv) ((hseg.1 k hk1 hk2).1)
      · intro hkEv
        exact absurd ((heq k (by omega)).trans hkEv) ((hseg.1 k hk1 hk2).2.1)
      · intro d hkEv
        exact absurd ((heq k (by omega)).trans hkEv) ((hseg.1 k hk1 hk2).2.2 d)
      · have h1 := hseg.2
        unfold identAlive at h1 ⊢
        rw [← identState_congr (f := (Execution.ofList pre domB dR (ua0 := ua)).event)
          (g := (Execution.ofList evs domB dR (ua0 := ua)).event) (fun j hj => (heq j (by omega)).symm)] at h1
        exact h1
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨l', vv, by rw [← heq w hw]; exact hev, hl'⟩)))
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
  · rcases hup with (⟨hh, e, a, d, hev, hw2, hl⟩ | ⟨l', w', hh, ee, hev, hl', hew, hw2, hl, hlt⟩ |
      ⟨hh, ee, vv, w', hev, hl', hew, hww, hlw, hltw, hseg⟩ | ⟨l', vv, hev, hl'⟩) |
      (⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, hev, hb1, hb2, hnk⟩ |
       ⟨c, hh, hev, hcov⟩) | hF | hR | ⟨v, hfv⟩
    · exact Or.inl (Or.inl ⟨hh, e, a, d, by rw [heq w hw]; exact hev, hw2, hl⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨l', w', hh, ee, by rw [heq w hw]; exact hev, hl',
        by rw [heq w' (by omega)]; exact hew, hw2, hl, hlt.1,
        fun w' h' e' h1 h2 hev' hw'w => by
          rcases hlt.2.1 w' h' e' h1 h2 ((heq w' (by omega)).symm.trans hev') hw'w with hh | ⟨k, hk1, hk2, hkEv⟩
          · exact Or.inl hh
          · refine Or.inr ⟨k, hk1, hk2, ?_⟩
            rcases hkEv with hd | hc | ⟨d, hd⟩ | ⟨v', hd, hdId⟩
            · exact Or.inl ((heq k (by omega)).trans hd)
            · exact Or.inr (Or.inl ((heq k (by omega)).trans hc))
            · exact Or.inr (Or.inr (Or.inl ⟨d, (heq k (by omega)).trans hd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨v', (heq k (by omega)).trans hd, by
                have h1 := hdId
                unfold identAlive at h1 ⊢
                rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
                  (g := (Execution.ofList pre domB dR (ua0 := ua)).event)
                  (fun j hj => heq j (by omega))]
                exact h1⟩)),
        fun k h1 h2 hk => hlt.2.2.1 k h1 h2 ((heq k (by omega)).symm.trans hk),
        fun k h1 h2 hk => hlt.2.2.2.1 k h1 h2 ((heq k (by omega)).symm.trans hk),
        fun k h1 h2 d hk => hlt.2.2.2.2.1 k h1 h2 d ((heq k (by omega)).symm.trans hk),
        by
          unfold identAlive at hlt ⊢
          rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
            (g := (Execution.ofList pre domB dR (ua0 := ua)).event) (fun j hj => heq j (by omega))]
          exact hlt.2.2.2.2.2⟩))
    · refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w', ?_, hl',
        ⟨?_, hww, hlw, hltw, ?_⟩⟩)))
      · rw [heq w hw]; exact hev
      · rw [heq w' (by omega)]; exact hew
      refine ⟨fun k hk1 hk2 => ⟨?_, ?_, ?_⟩, ?_⟩
      · intro hkEv
        exact absurd ((heq k (by omega)).symm.trans hkEv) ((hseg.1 k hk1 hk2).1)
      · intro hkEv
        exact absurd ((heq k (by omega)).symm.trans hkEv) ((hseg.1 k hk1 hk2).2.1)
      · intro d hkEv
        exact absurd ((heq k (by omega)).symm.trans hkEv) ((hseg.1 k hk1 hk2).2.2 d)
      · have h1 := hseg.2
        unfold identAlive at h1 ⊢
        rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
          (g := (Execution.ofList pre domB dR (ua0 := ua)).event) (fun j hj => heq j (by omega))]
        exact h1
    · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨l', vv, by rw [heq w hw]; exact hev, hl'⟩)))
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

end Gabbro.Core.AB
