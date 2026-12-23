module

public import Core.Trusted.Proofs.AB.Run.PointA
public import Core.Trusted.Proofs.AB.Inv.Domain
public import Core.Trusted.Proofs.AB.Read.Forward
public import Core.Trusted.Proofs.AB.Runtime.AllocA
public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.Axiomatic.Flow

/- From the reading of a run of A, B's deterministic domain (`domainAtDet`, the last switch or spawn
   in program or happens-before order) is A's domain: on the reading two spawns of one context have a
   crash between them (confinement), so B's `DomainAt` there is unique, and the deterministic domain,
   being one B finds, is the unique one. Stated over `Execution.ofList` of the reading (the module
   does not unfold `readX`). -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Two events of the reading that some steps of A between them cannot reach without a crash have a crash
    between them. -/
theorem crash_between_of {dom : Ctx → Domain} {run : Run} {i j : Nat} (hij : i < j)
    (hi : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true)
    (hj : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true)
    (hc : ∃ k, i < k ∧ k < j ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween i j := by
  obtain ⟨k, h1, h2, h3⟩ := hc
  rcases h3 with h3 | h3
  · obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
    have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crash := by
      rw [readRun_get _ run k hk, hrk]
      rfl
    exact ⟨k, Or.inl hk3, hb_to_crash h1 hi hk3, hb_from_crash h2 hk3 hj⟩
  · obtain ⟨hk, hrk⟩ := List.getElem?_eq_some_iff.mp h3
    have hk3 : (readRun (State.empty dom dR) [] run)[k]? = some .crashWarm := by
      rw [readRun_get _ run k hk, hrk]
      rfl
    exact ⟨k, Or.inr hk3, hb_to_crashWarm h1 hi hk3, hb_from_crashWarm h2 hk3 hj⟩

theorem spawn_crash {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) {i j : Nat}
    {c₁ c₂ c' : Ctx} {d₁ d₂ : Nat}
    (hi : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i = some (.spawn c₁ c' d₁))
    (hj : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.spawn c₂ c' d₂))
    (hij : i < j) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween i j := by
  obtain ⟨hki, hsi⟩ := reading_at (hi : (readRun (State.empty dom dR) [] run)[i]? = _)
  obtain ⟨hkj, hsj⟩ := reading_at (hj : (readRun (State.empty dom dR) [] run)[j]? = _)
  have hri : run[i] = .spawn c₁ c' d₁ := by
    revert hsi
    generalize run[i] = r
    intro hsi
    cases r <;> cases hsi
    rfl
  have hrj : run[j] = .spawn c₂ c' d₂ := by
    revert hsj
    generalize run[j] = r
    intro hsj
    cases r <;> cases hsj
    rfl
  have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[i]? = _ from hi]
    rfl
  have hjS : ((readRun (State.empty dom dR) [] run)[j]?).isSome = true := by
    rw [show (readRun (State.empty dom dR) [] run)[j]? = _ from hj]
    rfl
  by_cases hc : ∃ k, i < k ∧ k < j ∧ (run[k]? = some .crash ∨ run[k]? = some .crashWarm)
  · exact crash_between_of hij hiS hjS hc
  · exfalso
    have hin : ((State.empty dom dR).after (run.take (i + 1))).started c' = true := by
      rw [after_succ _ run hki, hri]
      show (upd _ c' true) c' = true
      unfold upd
      rw [if_pos rfl]
    have hst : ((State.empty dom dR).after (run.take j)).started c' = true := by
      have hgen : ∀ k, i + 1 + k ≤ run.length →
          (∀ m, i + 1 ≤ m → m < i + 1 + k → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm) →
          ((State.empty dom dR).after (run.take (i + 1 + k))).started c' = true := by
        intro k
        induction k with
        | zero => intro _ _; simpa only [Nat.add_zero] using hin
        | succ k ih =>
          intro hk hnc
          rw [← Nat.add_assoc, after_succ _ run (by omega)]
          refine apply_started _ (fun hcr => (hnc (i + 1 + k) (by omega) (by omega)).1 (by
              rw [List.getElem?_eq_getElem (by omega : i + 1 + k < run.length)]; exact congrArg some hcr))
            (fun hcr => (hnc (i + 1 + k) (by omega) (by omega)).2 (by
              rw [List.getElem?_eq_getElem (by omega : i + 1 + k < run.length)]; exact congrArg some hcr))
            (fun snap heq => hres snap (heq ▸ List.getElem_mem (show i + 1 + k < run.length by omega)))
            (ih (by omega) (fun m h1 h2 => hnc m h1 (by omega)))
      have := hgen (j - (i + 1)) (by omega) (fun m h1 h2 => ⟨fun h3 => hc ⟨m, by omega, by omega, Or.inl h3⟩, fun h3 => hc ⟨m, by omega, by omega, Or.inr h3⟩⟩)
      rwa [show i + 1 + (j - (i + 1)) = j by omega] at this
    have hcf := allSteps_at h hkj
    rw [hrj] at hcf
    change ((State.empty dom dR).after (run.take j)).started c' = false at hcf
    rw [hst] at hcf
    cases hcf

/-- Two spawns of one context of the reading have a crash between them (one direction or the other). -/
theorem spawnsCrash_readX {dom : Ctx → Domain} {run : Run} (h : Confinement (State.empty dom dR) run)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ i j c₁ c₂ c' d₁ d₂,
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event i = some (.spawn c₁ c' d₁) →
      (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).event j = some (.spawn c₂ c' d₂) →
      i ≠ j → (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween i j ∨
        (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).CrashBetween j i := by
  intro i j c₁ c₂ c' d₁ d₂ hi hj hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact Or.inl (spawn_crash h hres hi hj hlt)
  · exact Or.inr (spawn_crash h hres hj hi hlt)

/-- The domain a context starts in, as B sees it at an event, is unique when two spawns of one context
    have a crash between them. -/
theorem startDomainAt_unique_of_spawnCrash {x : Execution} {c i d d' : Nat}
    (hsp : ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) →
      x.event j = some (.spawn c₂ c' d₂) → i ≠ j → x.CrashBetween i j ∨ x.CrashBetween j i)
    (h1 : x.StartDomainAt c i d) (h2 : x.StartDomainAt c i d') : d = d' := by
  rcases h1 with ⟨s, c0, hs, hsi, hl⟩ | ⟨hn, h0⟩
  · rcases h2 with ⟨s', c0', hs', hs'i, hl'⟩ | ⟨hn', _⟩
    · by_cases hss : s = s'
      · subst hss
        rw [hs] at hs'
        cases hs'
        rfl
      · rcases hsp s s' c0 c0' c d d' hs hs' hss with ⟨k, _, h1, h2⟩ | ⟨k, _, h1, h2⟩
        · exact (hl s' c0' d' hs' (Hb.trans h1 h2) hs'i).elim
        · exact (hl' s c0 d hs (Hb.trans h1 h2) hsi).elim
    · exact (hn' s c0 d hs hsi).elim
  · rcases h2 with ⟨s', c0', hs', hs'i, _⟩ | ⟨_, h0'⟩
    · exact (hn s' c0' d' hs' hs'i).elim
    · rw [← h0, h0']

/-- The domain of a context at an event, as B reads it, is unique when two spawns of one context have a
    crash between them. -/
theorem domainAt_unique_of_spawnCrash {x : Execution} (wf : x.WellFormed) {c i d d' : Nat}
    (hsp : ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) →
      x.event j = some (.spawn c₂ c' d₂) → i ≠ j → x.CrashBetween i j ∨ x.CrashBetween j i)
    (h1 : x.DomainAt c i d) (h2 : x.DomainAt c i d') : d = d' := by
  rcases h1 with ⟨s, _shp, hsi, hs, hnc, hlast⟩ | ⟨hall, hst⟩
  · rcases h2 with ⟨s', _shp', hs'i, hs', hnc', hlast'⟩ | ⟨hall', _⟩
    · by_cases hss : s = s'
      · subst hss
        rw [hs] at hs'
        cases hs'
        rfl
      · rcases wf.poTotal s s' _ _ hss hs hs' rfl rfl rfl with h | h
        · exact (hlast s' d' _shp' h hs'i hs').elim
        · exact (hlast' s d _shp h hsi hs).elim
    · exact (hnc (hall' s d _shp hsi hs)).elim
  · rcases h2 with ⟨s', _shp', hs'i, hs', hnc', _⟩ | ⟨_, hst'⟩
    · exact (hnc' (hall s' d' _shp' hs'i hs')).elim
    · exact startDomainAt_unique_of_spawnCrash hsp hst hst'

/-- The deterministic domain of the reading at an event is the domain B finds there, when it is unique. -/
theorem domainAtDet_eq_of_domainAt {x : Execution} (hwf : x.WellFormed) {c i d : Nat}
    (hsp : ∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) →
      x.event j = some (.spawn c₂ c' d₂) → i ≠ j → x.CrashBetween i j ∨ x.CrashBetween j i)
    (h : x.DomainAt c i d) : x.domainAtDet c i = d :=
  domainAt_unique_of_spawnCrash hwf hsp (domainAtDet_domainAt hwf c i) h

/-- B's deterministic domain on the reading of a run of A that keeps A's guarantees is the domain B finds
    there (`DomainAt`), hence A's domain wherever B finds A's (as `domainAt_of`, `E.dom` and the tick
    domain lemmas give). -/
theorem domainAtDet_readX_eq {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {c τ d : Nat}
    (h : (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).DomainAt c τ d) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) dom dR (ua0 := ua)).domainAtDet c τ = d :=
  domainAtDet_eq_of_domainAt hR.wf
    (spawnsCrash_readX hR.guar.confinement (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic)) h

end Gabbro.Core.AB
