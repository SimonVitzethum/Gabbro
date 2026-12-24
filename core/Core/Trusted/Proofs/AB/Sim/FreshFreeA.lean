module

public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Mathlib.Data.List.Induction
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Sim.Base
public import Core.Trusted.Proofs.AB.Inv.FreshFreeABase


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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}


/-- Whether an event writes a whole word is its own matter. -/
theorem wholeAt_congr {evs pre : List Ev} {domB : Ctx → Nat} {w : Nat} (h : evs[w]? = pre[w]?)
    (hw : (Execution.ofList pre domB dR (ua0 := ua)).WholeAt w) :
    (Execution.ofList evs domB dR (ua0 := ua)).WholeAt w :=
  fun k e a d he => hw k e a d (h.symm.trans he)

/-- `FreshIn` only reads the events below its index. -/
theorem freshIn_congr {evs pre : List Ev} {domB : Ctx → Nat} {τ l : Nat}
    (h : ∀ a, a < τ → evs[a]? = pre[a]?) (hle : τ ≤ evs.length) (hle' : τ ≤ pre.length)
    (hprelen : pre.length = τ) (herase : EraseCreatedBound dR ua evs domB τ) :
    (Execution.ofList evs domB dR (ua0 := ua)).FreshIn τ l ↔ (Execution.ofList pre domB dR (ua0 := ua)).FreshIn τ l := by
  unfold Execution.FreshIn
  constructor <;> rintro ⟨u, hF, hu, hcrash, hupd⟩
  · refine ⟨u, (freshAt_congr h hle hle' hu).mp hF, hu, ?_, ?_⟩
    · intro k hk1 hk2
      have hkτ : k < τ := by omega
      have hev := hcrash k hk1 hk2
      rwa [show (Execution.ofList evs domB dR (ua0 := ua)).event k = evs[k]? from rfl, h k hkτ] at hev
    · intro w hw1 hw2
      obtain ⟨h1, h2, h3⟩ := hupd w hw1 hw2
      refine ⟨?_, ?_, ?_⟩
      · intro hdrain hwh hU
        exact h1 (fun l' hl' => hdrain l' (by
          rw [show (Execution.ofList pre domB dR (ua0 := ua)).event w = pre[w]? from rfl, ← h w hw2]
          exact hl')) (wholeAt_congr (h w hw2) hwh)
          ((updates_congr h hle hle' hw2 herase hprelen).mpr hU)
      · intro c base size gen owner label kind purpose d ly shp content hev' hcov
        exact h2 c base size gen owner label kind purpose d ly shp content (by
          rw [show (Execution.ofList evs domB dR (ua0 := ua)).event w = evs[w]? from rfl, h w hw2]
          exact hev') hcov
      · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
        obtain ⟨k, hk1, hk2, hk3⟩ := h3 l' (by
          rw [show (Execution.ofList evs domB dR (ua0 := ua)).event w = evs[w]? from rfl, h w hw2]
          exact hev') hl' w' hh' ee' (by
          rw [show (Execution.ofList evs domB dR (ua0 := ua)).event w' = evs[w']? from rfl, h w' (by omega)]
          exact hev'') hw' hloc' hwlt
        refine ⟨k, hk1, hk2, ?_⟩
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hh3, he3⟩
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
        · refine Or.inr (Or.inr (Or.inr ⟨h', e', v', ?_, hh3, he3.1, ?_⟩))
          · show pre[k]? = some (.drainDevTo h' e' v')
            rw [← h k (by omega)]
            exact hk3
          · unfold identAlive at he3 ⊢
            rw [identState_congr (f := (Execution.ofList pre domB dR (ua0 := ua)).event)
              (g := (Execution.ofList evs domB dR (ua0 := ua)).event) (fun j hj => (h j (by omega)).symm)]
            exact he3.2
  · refine ⟨u, (freshAt_congr h hle hle' hu).mpr hF, hu, ?_, ?_⟩
    · intro k hk1 hk2
      have hkτ : k < τ := by omega
      have hev := hcrash k hk1 hk2
      rwa [show (Execution.ofList pre domB dR (ua0 := ua)).event k = pre[k]? from rfl, ← h k hkτ] at hev
    · intro w hw1 hw2
      obtain ⟨h1, h2, h3⟩ := hupd w hw1 hw2
      refine ⟨?_, ?_, ?_⟩
      · intro hdrain hwh hU
        exact h1 (fun l' hl' => hdrain l' (by
          rw [show (Execution.ofList evs domB dR (ua0 := ua)).event w = evs[w]? from rfl, h w hw2]
          exact hl')) (wholeAt_congr (h w hw2).symm hwh)
          ((updates_congr h hle hle' hw2 herase hprelen).mp hU)
      · intro c base size gen owner label kind purpose d ly shp content hev' hcov
        exact h2 c base size gen owner label kind purpose d ly shp content (by
          rw [show (Execution.ofList pre domB dR (ua0 := ua)).event w = pre[w]? from rfl, ← h w hw2]
          exact hev') hcov
      · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
        obtain ⟨k, hk1, hk2, hk3⟩ := h3 l' (by
          rw [show (Execution.ofList pre domB dR (ua0 := ua)).event w = pre[w]? from rfl, ← h w hw2]
          exact hev') hl' w' hh' ee' (by
          rw [show (Execution.ofList pre domB dR (ua0 := ua)).event w' = pre[w']? from rfl, ← h w' (by omega)]
          exact hev'') hw' hloc' hwlt
        refine ⟨k, hk1, hk2, ?_⟩
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hh3, he3⟩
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
        · refine Or.inr (Or.inr (Or.inr ⟨h', e', v', ?_, hh3, he3.1, ?_⟩))
          · show evs[k]? = some (.drainDevTo h' e' v')
            rw [h k (by omega)]
            exact hk3
          · unfold identAlive at he3 ⊢
            rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
              (g := (Execution.ofList pre domB dR (ua0 := ua)).event) (fun j hj => h j (by omega))]
            exact he3.2

/-- Freshness over an appended event, in index order. -/
theorem freshIn_append {evs : List Ev} {domB : Ctx → Nat} {e : Ev} {l : Loc}
    (herase : EraseCreatedBound dR ua (evs ++ [e]) domB evs.length) :
    (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).FreshIn (evs.length + 1) l ↔
    (((Execution.ofList evs domB dR (ua0 := ua)).FreshIn evs.length l ∧ e ≠ .crash ∧ e ≠ .crashWarm ∧
      ((∀ l', e = .drainDev l' → l' ≠ l) → (∀ h ev a d, e = .access h ev a d → ev.part = {}) →
        ¬ (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).Updates evs.length l) ∧
      (¬ ∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size) ∧
      (∀ l', e = .drainDev l' → l' = l →
        ∀ w' hh' ee', evs[w']? = some (.devWrite hh' ee') → ee'.kind.writes = true → ee'.loc = l →
          w' < evs.length →
          ∃ k, w' < k ∧ k < evs.length ∧ (evs[k]? = some (.drainDev l) ∨ evs[k]? = some .crash ∨
            (∃ d, evs[k]? = some (.resetDev d)) ∨
            ∃ h' e' v, evs[k]? = some (.drainDevTo h' e' v) ∧ h' = hh' ∧ e' = ee' ∧
              identAlive (fun j => evs[j]?) l hh' ee' w' (k + 1) = false))) ∨
     (∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size ∧ ¬ (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).KeepsAt evs.length)) := by
  have hpt : ∀ a, a < evs.length → (evs ++ [e])[a]? = evs[a]? := fun a ha => by
    rw [List.getElem?_append_left ha]
  have hevlen : (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).event evs.length = some e := by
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
      have hF' : (Execution.ofList evs domB dR (ua0 := ua)).FreshAt u l :=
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
        · intro hdrain hwh hU
          exact h1 (fun l' hl' => hdrain l' (by
            show evs[w]? = some (.drainDev l')
            rw [← hpt w (by omega)]
            exact hl')) (wholeAt_congr (hpt w (by omega)) hwh) ((updates_congr hpt
              (by simp only [List.length_append, List.length_singleton]; omega) le_rfl hw2 herase rfl).mpr hU)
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
          rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hh3, he3⟩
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
          · refine Or.inr (Or.inr (Or.inr ⟨h', e', v', ?_, hh3, he3.1, ?_⟩))
            · show evs[k]? = some (.drainDevTo h' e' v')
              rw [← hpt k (by omega)]
              exact hk3
            · unfold identAlive at he3 ⊢
              rw [identState_congr (f := (Execution.ofList evs domB dR (ua0 := ua)).event)
                (g := (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).event) (fun j hj => (hpt j (by omega)).symm)]
              exact he3.2
      · intro hec
        subst hec
        exact (hcrash evs.length hlt (by omega)).1 hevlen
      · exact fun hc => (hcrash evs.length hlt (by omega)).2 (by rw [hevlen, hc])
      · intro hdrain hwh
        exact (hupd evs.length hlt (by omega)).1 (fun l' hl' => hdrain l' (by
          rw [hevlen] at hl'
          exact Option.some.inj hl')) (fun h ev a d he => hwh h ev a d (Option.some.inj (hevlen.symm.trans he)))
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
        rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hh3, he3⟩
        · exact Or.inl (by rw [← hpt k (by omega)]; exact hk3)
        · exact Or.inr (Or.inl (by rw [← hpt k (by omega)]; exact hk3))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by rw [← hpt k (by omega)]; exact hk3⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨h', e', v', ?_, hh3, he3.1, ?_⟩))
          · rw [← hpt k (by omega)]; exact hk3
          · unfold identAlive at he3 ⊢
            rw [identState_congr (f := fun j_1 => evs[j_1]?)
              (g := (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).event) (fun j hj => (hpt j (by omega)).symm)]
            exact he3.2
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
          · intro hdrain hwh hU
            exact h1 (fun l' hl' => hdrain l' (by
              show (evs ++ [e])[w]? = some (.drainDev l')
              rw [hpt w hlt]
              exact hl')) (wholeAt_congr (hpt w hlt).symm hwh) ((updates_congr hpt
                (by simp only [List.length_append, List.length_singleton]; omega) le_rfl hlt herase rfl).mp hU)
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
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hh3, he3⟩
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
            · refine Or.inr (Or.inr (Or.inr ⟨h', e', v', ?_, hh3, he3.1, ?_⟩))
              · show (evs ++ [e])[k]? = some (.drainDevTo h' e' v')
                rw [hpt k (by omega)]
                exact hk3
              · unfold identAlive at he3 ⊢
                rw [identState_congr (f := (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).event)
                  (g := fun j_1 => evs[j_1]?) (fun j hj => hpt j (by omega))]
                exact he3.2
        · refine ⟨?_, ?_, ?_⟩
          · intro hdrain hwh
            exact hupdlen (fun l' hl' => hdrain l' (by rw [hevlen]; exact congrArg some hl'))
              (fun h ev a d he => hwh h ev a d (hevlen.trans (congrArg some he)))
          · intro c base size gen owner label kind purpose d ly shp content hev' hcov
            exact hnoalloc ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
              Option.some.inj (hevlen.symm.trans hev'), hcov.1, hcov.2⟩
          · intro l' hev' hl' w' hh' ee' hev'' hw' hloc' hwlt
            obtain ⟨k, hk1, hk2, hk3⟩ := hdrain l' (by rw [hevlen] at hev'; exact Option.some.inj hev') hl' w' hh' ee' (by show evs[w']? = some (.devWrite hh' ee'); rw [← hpt w' (by omega)]; exact hev'') hw' hloc' hwlt
            refine ⟨k, hk1, by omega, ?_⟩
            rcases hk3 with hk3 | hk3 | ⟨d, hk3⟩ | ⟨h', e', v', hk3, hh3, he3⟩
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
            · refine Or.inr (Or.inr (Or.inr ⟨h', e', v', ?_, hh3, he3.1, ?_⟩))
              · show (evs ++ [e])[k]? = some (.drainDevTo h' e' v')
                rw [hpt k (by omega)]
                exact hk3
              · unfold identAlive at he3 ⊢
                rw [identState_congr (f := (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).event)
                  (g := fun j_1 => evs[j_1]?) (fun j hj => hpt j (by omega))]
                exact he3.2
    · refine ⟨evs.length, ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content,
        by rw [hevlen], hb1, hb2, hnk⟩, by omega, fun k hk1 hk2 => by omega, fun w hw1 hw2 => by omega⟩

/-- Freshness over an appended event that is no access. -/
theorem freshIn_append_other {evs : List Ev} {domB : Ctx → Nat} {e : Ev} {l : Loc}
    (hne : ∀ h ev a d, e ≠ .access h ev a d) (herase : EraseCreatedBound dR ua (evs ++ [e]) domB evs.length) :
    (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).FreshIn (evs.length + 1) l ↔
    (((Execution.ofList evs domB dR (ua0 := ua)).FreshIn evs.length l ∧ e ≠ .crash ∧ e ≠ .crashWarm ∧
      ((∀ l', e = .drainDev l' → l' ≠ l) → ¬ (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).Updates evs.length l) ∧
      (¬ ∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size) ∧
      (∀ l', e = .drainDev l' → l' = l →
        ∀ w' hh' ee', evs[w']? = some (.devWrite hh' ee') → ee'.kind.writes = true → ee'.loc = l →
          w' < evs.length →
          ∃ k, w' < k ∧ k < evs.length ∧ (evs[k]? = some (.drainDev l) ∨ evs[k]? = some .crash ∨
            (∃ d, evs[k]? = some (.resetDev d)) ∨
            ∃ h' e' v, evs[k]? = some (.drainDevTo h' e' v) ∧ h' = hh' ∧ e' = ee' ∧
              identAlive (fun j => evs[j]?) l hh' ee' w' (k + 1) = false))) ∨
     (∃ c base size gen owner label kind purpose d ly shp content,
        e = .allocFresh c base size gen owner label kind purpose d ly shp content ∧
        base ≤ l ∧ l < base + size ∧ ¬ (Execution.ofList (evs ++ [e]) domB dR (ua0 := ua)).KeepsAt evs.length)) := by
  rw [freshIn_append herase]
  refine or_congr (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ Iff.rfl)))) Iff.rfl
  exact forall_congr' fun _ => ⟨fun h => h fun h' ev a d he => (hne h' ev a d he).elim, fun h _ => h⟩

end Gabbro.Core.AB
