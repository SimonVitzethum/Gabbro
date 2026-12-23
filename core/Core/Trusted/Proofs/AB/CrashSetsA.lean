module

public import Core.Trusted.Proofs.AB.CrashUpdates

/- A step of A sets a word exactly when B reads it as a zeroing, fresh creation, partial reset
   or fault of the word, and updates of A and B agree. Split out of `Agree/Crash` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The forward direction of `sets_iff`: a zeroing, fresh creation, partial reset, fault or
    undeclared write of the word in the reading comes from a step of A setting the word. -/
theorem sets_iff_forward {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (u l : Nat) : ((((readX dom dR ua run).Zeroes u l ∨ (readX dom dR ua run).FreshAt u l ∨
      (readX dom dR ua run).ResetsAt u l) ∨ ∃ v, (readX dom dR ua run).Faults u l v) ∨
      ∃ l' v, (readX dom dR ua run).event u = some (.undWrite l' v) ∧ l' = l) →
      ∃ r, run[u]? = some r ∧ r.setsWord ((State.empty dom dR).after (run.take u)) l := by
  rintro ((((⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ | ⟨c, hh, he, hcov⟩) |
    ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, content, he, h1, h2, hnk⟩ |
    ⟨d, a, c, base, size, gen, o, lb, kd, p, he, hcd, hb1, hb2, hcrea, hau, huniq⟩) | ⟨v, he⟩) |
    ⟨l', v, he, hl'⟩)
  · obtain ⟨kd', ex, shp, hr, _, _⟩ := run_alloc_of he
    exact ⟨_, hr, Bool.eq_false_iff.mpr fun ht => hnk ((keepsAt_run hR hr).mpr ht), h1, h2⟩
  · obtain ⟨via, hr, hv⟩ := run_erase_of he
    subst hv
    exact ⟨_, hr, (cover_iff hR hr rfl l).mpr hcov⟩
  · obtain ⟨kd', ex, shp, content2, hr, _, _⟩ := run_allocFresh_of he
    exact ⟨_, hr, Bool.eq_false_iff.mpr fun ht => hnk ((crypto_keepsAt_run_fresh hR hr).mpr ht), h1, h2⟩
  · obtain ⟨hul, hsu⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[u]? = _)
    have hr : run[u]? = some (.resetDev d) := by
      rw [List.getElem?_eq_getElem hul]
      revert hsu
      generalize run[u] = st
      intro hsu
      cases st <;> cases hsu
      rfl
    have hpers : ∀ d', a + 1 + d' ≤ u → ∃ cellu, ((State.empty dom dR).after (run.take (a + 1 + d'))).cells base = some cellu ∧
        cellu.gen = gen ∧ cellu.size = size ∧
        ((State.empty dom dR).after (run.take (a + 1 + d'))).creator base cellu.gen = c := by
      intro d'
      induction d' with
      | zero =>
        intro _
        rcases hcrea with ⟨du1, ly1, shp1, hea⟩ | ⟨du1, ly1, shp1, cv1, hea⟩
        · obtain ⟨kd', ex, shp', hr', hgen', -⟩ := run_alloc_of hea
          have hal : a < run.length := (List.getElem?_eq_some_iff.mp hr').1
          refine ⟨⟨size, ((State.empty dom dR).after (run.take a)).dom c, gen, lb, kd', p, .live, ly1, ex⟩, ?_, rfl, rfl, ?_⟩
          · rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
            rw [List.getElem?_eq_getElem hal] at hr'
            rw [Option.some.inj hr', apply_alloc_cells, if_pos rfl, ← hgen']
          · rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
            rw [List.getElem?_eq_getElem hal] at hr'
            rw [Option.some.inj hr']
            show (if base = base ∧ gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0
                (fun cell => cell.gen + 1) then c
              else ((State.empty dom dR).after (run.take a)).creator base gen) = c
            rw [if_pos ⟨rfl, hgen'⟩]
        · obtain ⟨kd', ex, shp', cv', hr', hgen', -⟩ := run_allocFresh_of hea
          have hal : a < run.length := (List.getElem?_eq_some_iff.mp hr').1
          refine ⟨⟨size, ((State.empty dom dR).after (run.take a)).dom c, gen, lb, kd', p, .live, ly1, ex⟩, ?_, rfl, rfl, ?_⟩
          · rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
            rw [List.getElem?_eq_getElem hal] at hr'
            rw [Option.some.inj hr', apply_allocFresh_cells, if_pos rfl, ← hgen']
          · rw [show a + 1 + 0 = a + 1 from rfl, after_succ _ run hal]
            rw [List.getElem?_eq_getElem hal] at hr'
            rw [Option.some.inj hr']
            show (if base = base ∧ gen = (((State.empty dom dR).after (run.take a)).cells base).elim 0
                (fun cell => cell.gen + 1) then c
              else ((State.empty dom dR).after (run.take a)).creator base gen) = c
            rw [if_pos ⟨rfl, hgen'⟩]
      | succ d' ih =>
        intro hd'
        obtain ⟨cellu, hc, hg, hsz, hcr⟩ := ih (by omega)
        have hk : a + 1 + d' < run.length := by omega
        rw [show a + 1 + (d' + 1) = a + 1 + d' + 1 from rfl, after_succ _ run hk]
        have hget : run[a + 1 + d']? = some run[a + 1 + d'] := List.getElem?_eq_getElem hk
        revert hget
        generalize run[a + 1 + d'] = st
        intro hget
        cases st with
        | alloc c₂ b₂ sz₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ =>
          by_cases hb : base = b₂
          · subst hb
            have hev : (readX dom dR ua run).event (a + 1 + d') =
                some (.alloc c₂ base sz₂
                  ((((State.empty dom dR).after (run.take (a + 1 + d'))).cells base).elim 0
                    (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂) :=
              ev_of_run (by rw [hget])
            exact ((huniq (a + 1 + d') c₂ sz₂ _ _ _ _ _ _ _ _ (by omega) (by omega)).1 hev).elim
          · rw [apply_alloc_cells, if_neg hb]
            exact ⟨cellu, hc, hg, hsz, by
              show (if base = b₂ ∧ cellu.gen =
                  (((State.empty dom dR).after (run.take (a + 1 + d'))).cells b₂).elim 0
                    (fun cell => cell.gen + 1) then c₂
                else ((State.empty dom dR).after (run.take (a + 1 + d'))).creator base
                  cellu.gen) = c
              rw [if_neg (fun h => hb h.1)]
              exact hcr⟩
        | allocFresh c₂ b₂ sz₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂ =>
          by_cases hb : base = b₂
          · subst hb
            have hev : (readX dom dR ua run).event (a + 1 + d') =
                some (.allocFresh c₂ base sz₂
                  ((((State.empty dom dR).after (run.take (a + 1 + d'))).cells base).elim 0
                    (fun cell => cell.gen + 1)) _ _ _ _ _ _ shp₂ content₂) :=
              ev_of_run (by rw [hget])
            exact ((huniq (a + 1 + d') c₂ sz₂ _ _ _ _ _ _ _ _ (by omega) (by omega)).2 content₂ hev).elim
          · rw [apply_allocFresh_cells, if_neg hb]
            exact ⟨cellu, hc, hg, hsz, by
              show (if base = b₂ ∧ cellu.gen =
                  (((State.empty dom dR).after (run.take (a + 1 + d'))).cells b₂).elim 0
                    (fun cell => cell.gen + 1) then c₂
                else ((State.empty dom dR).after (run.take (a + 1 + d'))).creator base
                  cellu.gen) = c
              rw [if_neg (fun h => hb h.1)]
              exact hcr⟩
        | free c₂ via du₂ shp₂ =>
          rw [apply_free_cells]
          split
          · next hb =>
            exact ⟨{ cellu with state := .freed }, by rw [← hb, hc]; rfl, hg, hsz, hcr⟩
          · refine ⟨cellu, hc, hg, hsz, ?_⟩
            exact hcr
        | quarantine c₂ via =>
          rw [apply_quarantine_cells]
          split
          · next hb =>
            refine ⟨{ cellu with state := .quarantined }, ?_, hg, hsz, hcr⟩
            rw [← hb, hc]
            rfl
          · refine ⟨cellu, hc, hg, hsz, ?_⟩
            exact hcr
        | revoke c₂ via =>
          rw [apply_revoke_cells]
          split
          · next hb =>
            refine ⟨{ cellu with state := .quarantined }, ?_, hg, hsz, hcr⟩
            rw [← hb, hc]
            rfl
          · refine ⟨cellu, hc, hg, hsz, ?_⟩
            exact hcr
        | crash =>
          rw [apply_crash_cells, hc]
          exact ⟨{ cellu with state := .freed }, rfl, hg, hsz, hcr⟩
        | crashWarm =>
          rw [apply_crashWarm_cells, hc]
          exact ⟨{ cellu with state := .freed }, rfl, hg, hsz, hcr⟩
        | restore snap =>
          have hr : run[a + 1 + d'] = .restore snap :=
            Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
          exact absurd (hr ▸ List.getElem_mem hk) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
        | _ =>
          rw [apply_cells_other _ _ (by rfl)]
          exact ⟨cellu, hc, hg, hsz, hcr⟩
    obtain ⟨cellu, hcellu, hgencell, hszcell, hcr⟩ := hpers (u - (a + 1)) (by omega)
    rw [show a + 1 + (u - (a + 1)) = u by omega] at hcellu hcr
    exact ⟨_, hr, base, cellu, hcellu, by exact hcr.trans hcd, hb1, by rw [hszcell]; exact hb2⟩
  · exact ⟨_, run_fault_of he, rfl⟩
  · obtain ⟨hku, hread⟩ := reading_at he
    have hr : run[u]? = some (.undWrite l' v) := by
      cases hst : run[u] with
      | undWrite l'' v'' =>
        rw [hst] at hread
        dsimp only [readStep] at hread
        injection hread with h1 h2
        subst h1
        subst h2
        exact List.getElem?_eq_some_iff.mpr ⟨hku, hst⟩
      | _ =>
        rw [hst] at hread
        simp only [readStep, ↓reduceCtorEq] at hread
    exact ⟨_, hr, hl'⟩

end Gabbro.Core.AB
