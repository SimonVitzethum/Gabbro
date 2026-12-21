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
  · rcases hup with (⟨hh, e, a, d, hev, hw2, hl⟩ | ⟨l', w', hh, ee, hev, hl', hew, hw2, hl, hlt⟩ |
      ⟨hh, ee, vv, w', hev, hl', hew, hww, hlw, hltw, hseg⟩ | ⟨l', vv, hev, hl'⟩) |
      (⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, hev, hb1, hb2, hnk⟩ |
       ⟨c, hh, hev, hcov⟩) | hF | hR | ⟨v, hfv⟩
    · exact Or.inl (Or.inl ⟨hh, e, a, d, by rw [← heq w hw]; exact hev, hw2, hl⟩)
    · have hdrainTo : ∀ k, w' < k → k < w → ∀ h' e' v',
          (Execution.ofList pre domB dR).event k ≠ some (.drainDevTo h' e' v') ∨ e'.loc ≠ l := by
        intro k h1 h2 h' e' v'
        rcases hlt.2.2.2.2.2 k h1 h2 h' e' v' with hh | hh
        · exact Or.inl (fun hev => hh ((heq k (by omega)).trans hev))
        · exact Or.inr hh
      exact Or.inl (Or.inr (Or.inl ⟨l', w', hh, ee, by rw [← heq w hw]; exact hev, hl',
        by rw [← heq w' (by omega)]; exact hew, hw2, hl, hlt.1,
        fun w' h' e' h1 h2 hev' hw'w hloc => hlt.2.1 w' h' e' h1 h2 ((heq w' (by omega)).trans hev') hw'w hloc,
        fun k h1 h2 hk => hlt.2.2.1 k h1 h2 ((heq k (by omega)).trans hk),
        fun k h1 h2 hk => hlt.2.2.2.1 k h1 h2 ((heq k (by omega)).trans hk),
        fun k h1 h2 d hk => hlt.2.2.2.2.1 k h1 h2 d ((heq k (by omega)).trans hk),
        hdrainTo⟩))
    · have hdrainTo : ∀ k, w' < k → k < w → ∀ h' e' v',
          (Execution.ofList pre domB dR).event k ≠ some (.drainDevTo h' e' v') ∨ e'.loc ≠ l := by
        intro k h1 h2 h' e' v'
        by_cases hh : (Execution.ofList pre domB dR).event k = some (.drainDevTo h' e' v')
        · exact Or.inr (fun hh2 => (hseg k h1 h2).2.2.2 h' e' v' ((heq k (by omega)).trans hh) (hh2.trans hl'.symm))
        · exact Or.inl hh
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w', ?_, hl',
        ⟨?_, hww, hlw, hltw, ?_⟩⟩)))
      · rw [← heq w hw]; exact hev
      · rw [← heq w' (by omega)]; exact hew
      intro k hk1 hk2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hkEv
        exact absurd ((heq k (by omega)).trans hkEv) ((hseg k hk1 hk2).1)
      · intro hkEv
        exact absurd ((heq k (by omega)).trans hkEv) ((hseg k hk1 hk2).2.1)
      · intro d hkEv
        exact absurd ((heq k (by omega)).trans hkEv) ((hseg k hk1 hk2).2.2.1 d)
      · intro h' e' v' heq2
        exact (hseg k hk1 hk2).2.2.2 h' e' v' ((heq k (by omega)).trans heq2)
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
    · have hdrainTo : ∀ k, w' < k → k < w → ∀ h' e' v',
          (Execution.ofList evs domB dR).event k ≠ some (.drainDevTo h' e' v') ∨ e'.loc ≠ l := by
        intro k h1 h2 h' e' v'
        rcases hlt.2.2.2.2.2 k h1 h2 h' e' v' with hh | hh
        · exact Or.inl (fun hev => hh ((heq k (by omega)).symm.trans hev))
        · exact Or.inr hh
      exact Or.inl (Or.inr (Or.inl ⟨l', w', hh, ee, by rw [heq w hw]; exact hev, hl',
        by rw [heq w' (by omega)]; exact hew, hw2, hl, hlt.1,
        fun w' h' e' h1 h2 hev' hw'w hloc => hlt.2.1 w' h' e' h1 h2 ((heq w' (by omega)).symm.trans hev') hw'w hloc,
        fun k h1 h2 hk => hlt.2.2.1 k h1 h2 ((heq k (by omega)).symm.trans hk),
        fun k h1 h2 hk => hlt.2.2.2.1 k h1 h2 ((heq k (by omega)).symm.trans hk),
        fun k h1 h2 d hk => hlt.2.2.2.2.1 k h1 h2 d ((heq k (by omega)).symm.trans hk),
        hdrainTo⟩))
    · have hdrainTo : ∀ k, w' < k → k < w → ∀ h' e' v',
          (Execution.ofList evs domB dR).event k ≠ some (.drainDevTo h' e' v') ∨ e'.loc ≠ l := by
        intro k h1 h2 h' e' v'
        by_cases hh : (Execution.ofList evs domB dR).event k = some (.drainDevTo h' e' v')
        · exact Or.inr (fun hh2 => (hseg k h1 h2).2.2.2 h' e' v' ((heq k (by omega)).symm.trans hh) (hh2.trans hl'.symm))
        · exact Or.inl hh
      refine Or.inl (Or.inr (Or.inr (Or.inl ⟨hh, ee, vv, w', ?_, hl',
        ⟨?_, hww, hlw, hltw, ?_⟩⟩)))
      · rw [heq w hw]; exact hev
      · rw [heq w' (by omega)]; exact hew
      intro k hk1 hk2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hkEv
        exact absurd ((heq k (by omega)).symm.trans hkEv) ((hseg k hk1 hk2).1)
      · intro hkEv
        exact absurd ((heq k (by omega)).symm.trans hkEv) ((hseg k hk1 hk2).2.1)
      · intro d hkEv
        exact absurd ((heq k (by omega)).symm.trans hkEv) ((hseg k hk1 hk2).2.2.1 d)
      · intro h' e' v' heq2
        exact (hseg k hk1 hk2).2.2.2 h' e' v' ((heq k (by omega)).symm.trans heq2)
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
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hloc3⟩
        · exact Or.inl (by
            show pre[k]? = some (.drainDev l)
            rw [← h k (by omega)]
            exact hk3)
        · exact Or.inr (Or.inl (by
            show pre[k]? = some .crash
            rw [← h k (by omega)]
            exact hk3))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by
            show pre[k]? = some (.resetDev d)
            rw [← h k (by omega)]
            exact hk3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h', e', v', by
            show pre[k]? = some (.drainDevTo h' e' v')
            rw [← h k (by omega)]
            exact hk3, hloc3⟩))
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
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hloc3⟩
        · exact Or.inl (by
            show evs[k]? = some (.drainDev l)
            rw [h k (by omega)]
            exact hk3)
        · exact Or.inr (Or.inl (by
            show evs[k]? = some .crash
            rw [h k (by omega)]
            exact hk3))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by
            show evs[k]? = some (.resetDev d)
            rw [h k (by omega)]
            exact hk3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h', e', v', by
            show evs[k]? = some (.drainDevTo h' e' v')
            rw [h k (by omega)]
            exact hk3, hloc3⟩))

/-- Freshness over an appended event, in index order. -/
theorem freshIn_append {evs : List Ev} {domB : Ctx → Nat} {e : Ev} {l : Loc}
    (herase : EraseCreatedBound dR (evs ++ [e]) domB evs.length) :
    (Execution.ofList (evs ++ [e]) domB dR).FreshIn (evs.length + 1) l ↔
    (((Execution.ofList evs domB dR).FreshIn evs.length l ∧ e ≠ .crash ∧ e ≠ .crashWarm ∧
      ((∀ l', e = .drainDev l' → l' ≠ l) → ¬ (Execution.ofList (evs ++ [e]) domB dR).Updates evs.length l) ∧
      (¬ ∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size) ∧
      (∀ l', e = .drainDev l' → l' = l →
        ∀ w' hh' ee', evs[w']? = some (.devWrite hh' ee') → ee'.kind.writes = true → ee'.loc = l →
          w' < evs.length →
          ∃ k, w' < k ∧ k < evs.length ∧ (evs[k]? = some (.drainDev l) ∨ evs[k]? = some .crash ∨
            (∃ d, evs[k]? = some (.resetDev d)) ∨
            ∃ h' e' v, evs[k]? = some (.drainDevTo h' e' v) ∧ e'.loc = l))) ∨
     (∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size ∧ ¬ (Execution.ofList (evs ++ [e]) domB dR).KeepsAt evs.length)) := by
  have hpt : ∀ a, a < evs.length → (evs ++ [e])[a]? = evs[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList (evs ++ [e]) domB dR).event evs.length = some e := by
    show (evs ++ [e])[evs.length]? = some e
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_singleton, if_true]
  have hle1 : evs.length + 1 ≤ (evs ++ [e]).length := by simp only [List.length_append, List.length_singleton]; omega
  have hle2 : evs.length ≤ evs.length := le_rfl
  unfold Execution.FreshIn
  constructor
  · rintro ⟨u, hF, hu, hcrash, hupd⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
    · left
      have hF' : (Execution.ofList evs domB dR).FreshAt u l :=
        (freshAt_congr hpt (by simp only [List.length_append, List.length_singleton]; omega) hle2 hlt).mp hF
      refine ⟨⟨u, hF', hlt, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk1 hk2
        refine ⟨fun hc => ?_, fun hw => ?_⟩
        · have hc' : (evs ++ [e])[k]? = some .crash := by
            rw [hpt k (by omega)]
            exact hc
          exact (hcrash k hk1 (by omega)).1 hc'
        · have hw' : (evs ++ [e])[k]? = some .crashWarm := by
            rw [hpt k (by omega)]
            exact hw
          exact (hcrash k hk1 (by omega)).2 hw'
      · intro w hw1 hw2
        obtain ⟨h1, h2, h3⟩ := hupd w hw1 (by omega)
        refine ⟨?_, ?_, ?_⟩
        · intro hdrain hU
          exact h1 (fun l' hl' => hdrain l' (by
            show evs[w]? = some (.drainDev l')
            rw [← hpt w (by omega)]
            exact hl')) ((updates_congr hpt (by simp only [List.length_append, List.length_singleton]; omega) le_rfl hw2 herase rfl).mpr hU)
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
          rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hloc3⟩
          · exact Or.inl (by
              show evs[k]? = some (.drainDev l)
              rw [← hpt k (by omega)]
              exact hk3)
          · exact Or.inr (Or.inl (by
              show evs[k]? = some .crash
              rw [← hpt k (by omega)]
              exact hk3))
          · exact Or.inr (Or.inr (Or.inl ⟨d, by
              show evs[k]? = some (.resetDev d)
              rw [← hpt k (by omega)]
              exact hk3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨h', e', v', by
              show evs[k]? = some (.drainDevTo h' e' v')
              rw [← hpt k (by omega)]
              exact hk3, hloc3⟩))
      · intro hec
        subst hec
        exact (hcrash evs.length hlt (by omega)).1 hevlen
      · exact fun hc => (hcrash evs.length hlt (by omega)).2 (by rw [hevlen, hc])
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
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hloc3⟩
        · exact Or.inl (by rw [← hpt k (by omega)]; exact hk3)
        · exact Or.inr (Or.inl (by rw [← hpt k (by omega)]; exact hk3))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by rw [← hpt k (by omega)]; exact hk3⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h', e', v', by rw [← hpt k (by omega)]; exact hk3, hloc3⟩))
    · right
      obtain ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, hev, hb1, hb2, hnk⟩ := hF
      rw [hevlen] at hev
      obtain ⟨rfl, -, -, -, -, -, -, -, -, -, -⟩ := Option.some.inj hev
      exact ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, rfl, hb1, hb2, hnk⟩
  · rintro (⟨⟨u, hF, hu, hcrash, hupd⟩, hecrash, hecrashWarm, hupdlen, hnoalloc, hdrain⟩ |
      ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, rfl, hb1, hb2, hnk⟩)
    · refine ⟨u, (freshAt_congr hpt (by simp only [List.length_append, List.length_singleton]; omega) hle2 hu).mpr hF, by omega, ?_, ?_⟩
      · intro k hk1 hk2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with hlt | rfl
        · have hev := hcrash k hk1 hlt
          refine ⟨fun hc => ?_, fun hw => ?_⟩
          · have hc' : evs[k]? = some .crash := by
              rw [← hpt k hlt]
              exact hc
            exact hev.1 hc'
          · have hw' : evs[k]? = some .crashWarm := by
              rw [← hpt k hlt]
              exact hw
            exact hev.2 hw'
        · refine ⟨fun hc => ?_, fun hw => ?_⟩
          · rw [hevlen] at hc
            exact hecrash (Option.some.inj hc)
          · rw [hevlen] at hw
            exact hecrashWarm (Option.some.inj hw)
      · intro w hw1 hw2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw2 with hlt | rfl
        · obtain ⟨h1, h2, h3⟩ := hupd w hw1 hlt
          refine ⟨?_, ?_, ?_⟩
          · intro hdrain hU
            exact h1 (fun l' hl' => hdrain l' (by
              show (evs ++ [e])[w]? = some (.drainDev l')
              rw [hpt w hlt]
              exact hl')) ((updates_congr hpt (by simp only [List.length_append, List.length_singleton]; omega) le_rfl hlt herase rfl).mp hU)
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
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hloc3⟩
            · exact Or.inl (by
                show (evs ++ [e])[k]? = some (.drainDev l)
                rw [hpt k (by omega)]
                exact hk3)
            · exact Or.inr (Or.inl (by
                show (evs ++ [e])[k]? = some .crash
                rw [hpt k (by omega)]
                exact hk3))
            · exact Or.inr (Or.inr (Or.inl ⟨d, by
                show (evs ++ [e])[k]? = some (.resetDev d)
                rw [hpt k (by omega)]
                exact hk3⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨h', e', v', by
                show (evs ++ [e])[k]? = some (.drainDevTo h' e' v')
                rw [hpt k (by omega)]
                exact hk3, hloc3⟩))
        · refine ⟨?_, ?_, ?_⟩
          · intro hdrain
            exact hupdlen (fun l' hl' => hdrain l' (by rw [hevlen]; exact congrArg some hl'))
          · intro c base size gen owner label kind purpose d ly shp content hev' hcov
            exact hnoalloc ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
              Option.some.inj (hevlen.symm.trans hev'), hcov.1, hcov.2⟩
          · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
            obtain ⟨k, hk1, hk2, hk3⟩ := hdrain l' (by rw [hevlen] at hev'; exact Option.some.inj hev') hl' w' hh' ee' (by show evs[w']? = some (.devWrite hh' ee'); rw [← hpt w' (by omega)]; exact hev'') hw' hloc' hwlt
            refine ⟨k, hk1, by omega, ?_⟩
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hloc3⟩
            · exact Or.inl (by
                show (evs ++ [e])[k]? = some (.drainDev l)
                rw [hpt k (by omega)]
                exact hk3)
            · exact Or.inr (Or.inl (by
                show (evs ++ [e])[k]? = some .crash
                rw [hpt k (by omega)]
                exact hk3))
            · exact Or.inr (Or.inr (Or.inl ⟨d, by
                show (evs ++ [e])[k]? = some (.resetDev d)
                rw [hpt k (by omega)]
                exact hk3⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨h', e', v', by
                show (evs ++ [e])[k]? = some (.drainDevTo h' e' v')
                rw [hpt k (by omega)]
                exact hk3, hloc3⟩))
    · refine ⟨evs.length, ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
        by rw [hevlen], hb1, hb2, hnk⟩, by omega, fun k hk1 hk2 => by omega, fun w hw1 hw2 => by omega⟩

end Gabbro.Core.AB
