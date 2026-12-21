module

public import Core.Trusted.Proofs.AB.CrashUpdates

/- A step of A sets a word exactly when B reads it as a zeroing, fresh creation, partial reset
   or fault of the word, and updates of A and B agree. Split out of `Agree/Crash` for size. -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A step of A sets a word exactly when B reads it as a zeroing, a fresh creation, a
    partial reset, a fault or an undeclared write of the word. -/
theorem sets_iff {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    (u l : Nat) : ((((readX dom dR run).Zeroes u l ∨ (readX dom dR run).FreshAt u l ∨
      (readX dom dR run).ResetsAt u l) ∨ ∃ v, (readX dom dR run).Faults u l v) ∨
      ∃ l' v, (readX dom dR run).event u = some (.undWrite l' v) ∧ l' = l) ↔
      ∃ r, run[u]? = some r ∧ r.setsWord ((State.empty dom dR).after (run.take u)) l := by
  constructor
  · rintro ((((⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ | ⟨c, hh, he, hcov⟩) |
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
              have hev : (readX dom dR run).event (a + 1 + d') =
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
              have hev : (readX dom dR run).event (a + 1 + d') =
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
  · rintro ⟨r, hr, hs⟩
    cases r with
    | alloc c base size lb kd p du ly ex shp =>
      exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((keepsAt_run hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩)))
    | allocFresh c base size lb kd p du ly ex shp content =>
      exact Or.inl (Or.inl (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, content, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((crypto_keepsAt_run_fresh hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩)))
    | erase c via => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hs⟩)))
    | resetDev d =>
      obtain ⟨b, cellu, hcellu, hcreator, hb1, hb2⟩ := hs
      have hul : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      obtain ⟨a, c₀, du, shp, hau, hev⟩ := cells_created_kind dom run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) u hul.le b cellu hcellu
      have hra : (∃ kd ex shp', run[a]? = some (.alloc c₀ b cellu.size cellu.label kd
            cellu.purpose du cellu.layout ex shp')) ∨
          ∃ content kd ex shp', run[a]? = some (.allocFresh c₀ b cellu.size cellu.label kd
            cellu.purpose du cellu.layout ex shp' content) := by
        rcases hev with hev | ⟨cv, hev⟩
        · have hevX : (readX dom dR run).event a = some (.alloc c₀ b cellu.size cellu.gen
              cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
              cellu.layout shp) := hev
          obtain ⟨kd', ex, shp', hr', _, _⟩ := run_alloc_of hevX
          exact Or.inl ⟨kd', ex, shp', hr'⟩
        · have hevX : (readX dom dR run).event a = some (.allocFresh c₀ b cellu.size cellu.gen
              cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
              cellu.layout shp cv) := hev
          obtain ⟨kd', ex, shp', cv', hr', _, _⟩ := run_allocFresh_of hevX
          exact Or.inr ⟨cv', kd', ex, shp', hr'⟩
      have hgen : cellu.gen = (((State.empty dom dR).after (run.take a)).cells b).elim 0
          (fun cell => cell.gen + 1) := by
        rcases hev with hev | ⟨cv, hev⟩
        · have hevX : (readX dom dR run).event a = some (.alloc c₀ b cellu.size cellu.gen
              cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
              cellu.layout shp) := hev
          obtain ⟨kd', ex, _, _, hgen', _⟩ := run_alloc_of hevX
          exact hgen'
        · have hevX : (readX dom dR run).event a = some (.allocFresh c₀ b cellu.size cellu.gen
              cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
              cellu.layout shp cv) := hev
          obtain ⟨kd', ex, _, cv', _, hgen', _⟩ := run_allocFresh_of hevX
          exact hgen'
      have hmono : ∀ d', a + 1 + d' ≤ u → ∃ g, (((State.empty dom dR).after (run.take (a + 1 + d'))).cells b).map Cell.gen = some g ∧
          cellu.gen ≤ g := by
        intro d'
        induction d' with
        | zero =>
          intro _
          refine ⟨cellu.gen, ?_, Nat.le_refl _⟩
          rw [show a + 1 + 0 = a + 1 from rfl]
          have hal : a < run.length := by omega
          rcases hev with hev | ⟨cv, hev⟩
          · have hevX : (readX dom dR run).event a = some (.alloc c₀ b cellu.size cellu.gen
                cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
                cellu.layout shp) := hev
            obtain ⟨kd', ex, shp', hr', _, _⟩ := run_alloc_of hevX
            rw [List.getElem?_eq_getElem hal] at hr'
            rw [after_succ _ run hal, Option.some.inj hr', apply_alloc_cells, if_pos rfl, ← hgen]
            rfl
          · have hevX : (readX dom dR run).event a = some (.allocFresh c₀ b cellu.size cellu.gen
                cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
                cellu.layout shp cv) := hev
            obtain ⟨kd', ex, shp', cv', hr', _, _⟩ := run_allocFresh_of hevX
            rw [List.getElem?_eq_getElem hal] at hr'
            rw [after_succ _ run hal, Option.some.inj hr', apply_allocFresh_cells, if_pos rfl, ← hgen]
            rfl
        | succ d' ih =>
          intro hd'
          obtain ⟨g, hg, hgg⟩ := ih (by omega)
          have hk : a + 1 + d' < run.length := by omega
          rw [show a + 1 + (d' + 1) = a + 1 + d' + 1 from rfl, after_succ _ run hk]
          have hget : run[a + 1 + d']? = some run[a + 1 + d'] := List.getElem?_eq_getElem hk
          revert hget
          generalize run[a + 1 + d'] = st
          intro hget
          have hcellk : ∃ cellk, ((State.empty dom dR).after (run.take (a + 1 + d'))).cells b = some cellk ∧
              cellk.gen = g := by
            cases hc : ((State.empty dom dR).after (run.take (a + 1 + d'))).cells b with
            | none =>
              rw [hc] at hg
              cases hg
            | some cellk =>
              exact ⟨cellk, rfl, by rw [hc] at hg; exact Option.some.inj hg⟩
          obtain ⟨cellk, hck, hgk⟩ := hcellk
          cases st with
          | alloc c₂ b₂ sz₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ =>
            by_cases hb : b = b₂
            · subst hb
              refine ⟨g + 1, ?_, by omega⟩
              rw [apply_alloc_cells, if_pos rfl, hck]
              show some (cellk.gen + 1) = some (g + 1)
              rw [hgk]
            · exact ⟨g, by rw [apply_alloc_cells, if_neg hb, hck]; exact congrArg some hgk, hgg⟩
          | allocFresh c₂ b₂ sz₂ lb₂ kd₂ p₂ du₂ ly₂ ex₂ shp₂ content₂ =>
            by_cases hb : b = b₂
            · subst hb
              refine ⟨g + 1, ?_, by omega⟩
              rw [apply_allocFresh_cells, if_pos rfl, hck]
              show some (cellk.gen + 1) = some (g + 1)
              rw [hgk]
            · exact ⟨g, by rw [apply_allocFresh_cells, if_neg hb, hck]; exact congrArg some hgk, hgg⟩
          | free c₂ via du₂ shp₂ =>
            refine ⟨g, ?_, hgg⟩
            rw [apply_free_cells]
            split
            · next hb =>
              rw [← hb, hck]
              show some cellk.gen = some g
              rw [hgk]
            · exact hg
          | quarantine c₂ via =>
            refine ⟨g, ?_, hgg⟩
            rw [apply_quarantine_cells]
            split
            · next hb =>
              rw [← hb, hck]
              show some cellk.gen = some g
              rw [hgk]
            · exact hg
          | revoke c₂ via =>
            refine ⟨g, ?_, hgg⟩
            rw [apply_revoke_cells]
            split
            · next hb =>
              rw [← hb, hck]
              show some cellk.gen = some g
              rw [hgk]
            · exact hg
          | crash =>
            refine ⟨g, ?_, hgg⟩
            rw [apply_crash_cells, hck]
            exact congrArg some hgk
          | crashWarm =>
            refine ⟨g, ?_, hgg⟩
            rw [apply_crashWarm_cells, hck]
            exact congrArg some hgk
          | restore snap =>
            have hr : run[a + 1 + d'] = .restore snap :=
              Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hget)
            exact absurd (hr ▸ List.getElem_mem hk) ((not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) snap)
          | _ =>
            refine ⟨g, ?_, hgg⟩
            rw [apply_cells_other _ _ (by rfl), hck]
            exact congrArg some hgk
      have hPa : ∃ sz, (run[a]?).bind Step.allocExtent = some (b, sz) := by
        rcases hra with ⟨kd₀, ex₀, shp₀, hra⟩ | ⟨content, kd₀, ex₀, shp₀, hra⟩
        · exact ⟨cellu.size, by rw [hra]; rfl⟩
        · exact ⟨cellu.size, by rw [hra]; rfl⟩
      letI : DecidablePred (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) :=
        fun k => Classical.propDecidable _
      have hmP : ∃ sz, (run[(Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u)]?).bind Step.allocExtent = some (b, sz) :=
        Nat.findGreatest_spec (P := fun k => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) (by omega : a ≤ u) hPa
      have hle : ∀ k : Nat, k ≤ u → (∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) → k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := fun k hk1 hk2 =>
        Nat.le_findGreatest (P := fun k => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) hk1 hk2
      obtain ⟨szm, hmm⟩ := hmP
      have hmle : (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) ≤ u := Nat.findGreatest_le u
      have ham : a ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle a hau.le hPa
      have hFGltU : (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) < u := by
        apply lt_of_le_of_ne hmle
        intro hFG
        have hmm2 := hmm
        rw [hFG, hr] at hmm2
        simp only [Step.allocExtent, Option.bind_some, Option.some.injEq, reduceCtorEq] at hmm2
      have hcr : (((State.empty dom dR).after (run.take u))).creator b cellu.gen = c₀ := by
        by_cases hFG : a = (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u)
        · rcases hra with ⟨kd₀, ex₀, shp₀, hra'⟩ | ⟨content₀, kd₀, ex₀, shp₀, hra'⟩
          · rcases creator_until (s₀ := State.empty dom dR) (Or.inl hra') (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (u - (a + 1)) (by omega) with hc' |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, hk1, hk2, hk3, hk4⟩ |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, hk1, hk2, hk3, hk4⟩
            · rwa [show a + 1 + (u - (a + 1)) = u by omega, ← hgen] at hc'
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
          · rcases creator_until (s₀ := State.empty dom dR) (Or.inr ⟨content₀, hra'⟩)
                (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (u - (a + 1)) (by omega) with hc' |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, hk1, hk2, hk3, hk4⟩ |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, hk1, hk2, hk3, hk4⟩
            · rwa [show a + 1 + (u - (a + 1)) = u by omega, ← hgen] at hc'
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
        · have hFGlt : a < (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := lt_of_le_of_ne ham hFG
          have hgenu := gen_last_alloc (dom := dom) (dR := dR) hmm (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (u - ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1)) (by
            show (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1 + (u - ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1)) ≤ run.length
            omega) (fun k hk1 hk2 sz hk => by
            have hle1 := hle k (by show k ≤ u; omega) ⟨sz, hk⟩
            omega)
          rw [show (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1 + (u - ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1)) = u by
            show (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1 + (u - ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) + 1)) = u
            omega] at hgenu
          have h1 := hmono ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) - (a + 1)) (by
            show a + 1 + ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) - (a + 1)) ≤ u
            omega)
          rw [show a + 1 + ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) - (a + 1)) = (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) by
            show a + 1 + ((Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) - (a + 1)) = (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u)
            omega] at h1
          obtain ⟨g, hg, hgg⟩ := h1
          have helim : (((State.empty dom dR).after (run.take (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u))).cells b).elim 0 (fun cell => cell.gen + 1) = g + 1 := by
            cases hc : ((State.empty dom dR).after (run.take (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u))).cells b with
            | none => rw [hc] at hg; cases hg
            | some cellk =>
              rw [hc] at hg
              exact congrArg (· + 1) (Option.some.inj hg)
          rw [helim] at hgenu
          have hmapu : (((State.empty dom dR).after (run.take u)).cells b).map Cell.gen = some cellu.gen := by
            rw [hcellu]; rfl
          rw [hmapu] at hgenu
          have hcontra : cellu.gen = g + 1 := Option.some.inj hgenu
          rcases hra with ⟨kd₀, ex₀, shp₀, hra'⟩ | ⟨content₀, kd₀, ex₀, shp₀, hra'⟩
          · rcases creator_until (s₀ := State.empty dom dR) (Or.inl hra') (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (u - (a + 1)) (by omega) with hc' |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, hk1, hk2, hk3, hk4⟩ |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, hk1, hk2, hk3, hk4⟩
            · rwa [show a + 1 + (u - (a + 1)) = u by omega, ← hgen] at hc'
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
          · rcases creator_until (s₀ := State.empty dom dR) (Or.inr ⟨content₀, hra'⟩)
                (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (u - (a + 1)) (by omega) with hc' |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, hk1, hk2, hk3, hk4⟩ |
                ⟨k, c₂, s₂, lb₂, kd₂, p₂, du₂, ly₂, ex₂, shp₂, content₂, hk1, hk2, hk3, hk4⟩
            · rwa [show a + 1 + (u - (a + 1)) = u by omega, ← hgen] at hc'
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
            · exfalso
              have hmge : k ≤ (Nat.findGreatest (fun k : Nat => ∃ sz, (run[k]?).bind Step.allocExtent = some (b, sz)) u) := hle k (by omega) ⟨s₂, by rw [hk3]; rfl⟩
              omega
      refine Or.inl (Or.inl (Or.inr (Or.inr ⟨d, a, c₀, b, cellu.size, cellu.gen, cellu.owner,
        cellu.label, toCellKind cellu.kind cellu.exec, cellu.purpose,
        ev_of_run hr, hcr.symm.trans hcreator, hb1, hb2, ?_, hau, ?_⟩)))
      · rcases hev with hev | ⟨cv, hev⟩
        · have hevX : (readX dom dR run).event a = some (.alloc c₀ b cellu.size cellu.gen
              cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
              cellu.layout shp) := hev
          exact Or.inl ⟨du, cellu.layout, shp, hevX⟩
        · have hevX : (readX dom dR run).event a = some (.allocFresh c₀ b cellu.size cellu.gen
              cellu.owner cellu.label (toCellKind cellu.kind cellu.exec) cellu.purpose du
              cellu.layout shp cv) := hev
          exact Or.inr ⟨du, cellu.layout, shp, cv, hevX⟩
      · intro a' c'' s'' g'' o'' l'' k'' p'' d'' y'' q'' haa' hau'
        constructor
        · intro heq
          exfalso
          obtain ⟨kd', ex, shp', hr', hgen', -⟩ := run_alloc_of heq
          obtain ⟨g', hg', hgg'⟩ := hmono (a' - a - 1) (by omega)
          rw [show a + 1 + (a' - a - 1) = a' by omega] at hg'
          have hcellk : ∃ cellk, ((State.empty dom dR).after (run.take a')).cells b = some cellk ∧
              cellk.gen = g' := by
            cases hc : ((State.empty dom dR).after (run.take a')).cells b with
            | none => rw [hc] at hg'; cases hg'
            | some cellk => exact ⟨cellk, rfl, by rw [hc] at hg'; exact Option.some.inj hg'⟩
          obtain ⟨cellk, hck, hgk⟩ := hcellk
          have ha'lt : a' < run.length := by omega
          rw [List.getElem?_eq_getElem ha'lt] at hr'
          have hga : GenAtLeast b (cellu.gen + 1) ((State.empty dom dR).after (run.take (a' + 1))) := by
            refine ⟨⟨s'', ((State.empty dom dR).after (run.take a')).dom c'',
              (((State.empty dom dR).after (run.take a')).cells b).elim 0
                (fun cell => cell.gen + 1), l'', kd', p'', .live, y'', ex⟩, ?_, ?_⟩
            · rw [after_succ _ run ha'lt, Option.some.inj hr', apply_alloc_cells, if_pos rfl, hck]
            · show cellu.gen + 1 ≤
                (((State.empty dom dR).after (run.take a')).cells b).elim 0
                  (fun cell => cell.gen + 1)
              rw [hck]
              show cellu.gen + 1 ≤ cellk.gen + 1
              omega
          have hgu := after_take_mono (Q := GenAtLeast b (cellu.gen + 1))
            (fun s r hr h => apply_genAtLeast s r hr h) (State.empty dom dR) run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i := a' + 1) (j := u) (by omega) hga
          obtain ⟨cellx, hcellx, hgenx⟩ := hgu
          rw [hcellu] at hcellx
          cases hcellx
          omega
        · intro content heq
          exfalso
          obtain ⟨kd', ex, shp', cv', hr', hgen', -⟩ := run_allocFresh_of heq
          obtain ⟨g', hg', hgg'⟩ := hmono (a' - a - 1) (by omega)
          rw [show a + 1 + (a' - a - 1) = a' by omega] at hg'
          have hcellk : ∃ cellk, ((State.empty dom dR).after (run.take a')).cells b = some cellk ∧
              cellk.gen = g' := by
            cases hc : ((State.empty dom dR).after (run.take a')).cells b with
            | none => rw [hc] at hg'; cases hg'
            | some cellk => exact ⟨cellk, rfl, by rw [hc] at hg'; exact Option.some.inj hg'⟩
          obtain ⟨cellk, hck, hgk⟩ := hcellk
          have ha'lt : a' < run.length := by omega
          rw [List.getElem?_eq_getElem ha'lt] at hr'
          have hga : GenAtLeast b (cellu.gen + 1) ((State.empty dom dR).after (run.take (a' + 1))) := by
            refine ⟨⟨s'', ((State.empty dom dR).after (run.take a')).dom c'',
              (((State.empty dom dR).after (run.take a')).cells b).elim 0
                (fun cell => cell.gen + 1), l'', kd', p'', .live, y'', ex⟩, ?_, ?_⟩
            · rw [after_succ _ run ha'lt, Option.some.inj hr', apply_allocFresh_cells, if_pos rfl, hck]
            · show cellu.gen + 1 ≤
                (((State.empty dom dR).after (run.take a')).cells b).elim 0
                  (fun cell => cell.gen + 1)
              rw [hck]
              show cellu.gen + 1 ≤ cellk.gen + 1
              omega
          have hgu := after_take_mono (Q := GenAtLeast b (cellu.gen + 1))
            (fun s r hr h => apply_genAtLeast s r hr h) (State.empty dom dR) run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (i := a' + 1) (j := u) (by omega) hga
          obtain ⟨cellx, hcellx, hgenx⟩ := hgu
          rw [hcellu] at hcellx
          cases hcellx
          omega
    | fault l' v =>
      have hl : l' = l := hs
      subst hl
      exact Or.inl (Or.inr ⟨v, ev_of_run hr⟩)
    | undWrite l' v => exact Or.inr ⟨l', v, ev_of_run hr, hs⟩
    | _ => exact hs.elim

/-- An update B reads is an update of the same step of A. -/
theorem updates_BA {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : (readX dom dR run).Updates u l) : UpdatesStep (State.empty dom dR) run u l := by
  rcases h with hw' | hz | hfresh | hreset | hf
  · rcases hw' with ⟨hh, e, a, d, he, hw, hl⟩ | ⟨l', w, hh2, e, he, hl', _hew, _hkw, _hloc, _hlt⟩ | ⟨l', v, he, hl⟩
    · obtain ⟨c, v, E, a', d', hr, hl', _, hk', _⟩ := run_access_of he
      exact ⟨_, hr, Or.inl ⟨by rw [← hk']; exact hw, by rw [← hl']; exact hl⟩⟩
    · exact ⟨_, run_drainDev_of he, Or.inl hl'⟩
    · obtain ⟨hku, hread⟩ := reading_at (he : (readRun (State.empty dom dR) [] run)[u]? = _)
      have hstep : run[u]? = some (.undWrite l' v) := by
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
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hstep).1
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [List.getElem?_eq_getElem hlt] at hstep
      rw [Option.some.inj hstep] at hms
      exact (hms : False).elim
  · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, h1, h2, hnk⟩ |
      ⟨c, hh, he, hcov⟩
    · obtain ⟨kd', ex, shp, hr, _, _⟩ := run_alloc_of he
      exact ⟨_, hr, Or.inr ⟨Bool.eq_false_iff.mpr fun ht => hnk ((keepsAt_run hR hr).mpr ht), h1, h2⟩⟩
    · obtain ⟨via, hr, hv⟩ := run_erase_of he
      subst hv
      exact ⟨_, hr, Or.inr ((cover_iff hR hr rfl l).mpr hcov)⟩
  · obtain ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, content, he, h1, h2, hnk⟩ := hfresh
    obtain ⟨kd', ex, shp2, content2, hr, _, _⟩ := run_allocFresh_of he
    exact ⟨_, hr, Or.inr ⟨Bool.eq_false_iff.mpr fun ht => hnk ((crypto_keepsAt_run_fresh hR hr).mpr ht), h1, h2⟩⟩
  · obtain ⟨r, hr, hs⟩ := (sets_iff hR u l).mp (Or.inl (Or.inl (Or.inr (Or.inr hreset))))
    exact ⟨r, hr, Or.inr hs⟩
  · obtain ⟨v, he⟩ := hf
    exact ⟨_, run_fault_of he, Or.inr rfl⟩

/-- An update of a step of A is an update B reads. -/
theorem updates_AB {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run)
    {u l : Nat} (h : UpdatesStep (State.empty dom dR) run u l) : (readX dom dR run).Updates u l := by
  obtain ⟨r, hr, hw | hs⟩ := h
  · cases r with
    | access c v ev a d =>
      obtain ⟨h1, h2⟩ := hw
      unfold Execution.Updates Execution.WritesAt
      refine Or.inl (Or.inl ?_)
      exact ⟨_, _, _, _, ev_of_run hr, h1, h2⟩
    | drainDev l' =>
      have hl' : l' = l := hw
      subst hl'
      have hlt : u < run.length := (List.getElem?_eq_some_iff.mp hr).1
      have hrr : run[u] = Step.drainDev l' := by
        have h2 := hr
        rw [List.getElem?_eq_getElem hlt] at h2
        exact Option.some.inj h2
      have hms := allSteps_at hR.guar.memorySafe hlt
      rw [hrr] at hms
      obtain ⟨c, via, ev, hp0, hlocE⟩ := hms
      obtain ⟨w, h, e, hev, -, hwr, hloc, -, hltw, hlatest, hdrain, hcrash, hreset⟩ :=
        pending_find_reading hR u hlt.le l' c via ev hp0 hlocE.1
      unfold Execution.Updates Execution.WritesAt
      refine Or.inl (Or.inr ?_)
      exact Or.inl ⟨l', w, h, e, ev_of_run hr, rfl, hev, hwr, hloc, hltw, (fun w' h' e' hw1 hw2 hev' hw'w hloc' => hlatest w' h' e' hw1 hw2 hev' hloc' hw'w), hdrain, hcrash, hreset⟩
    | undWrite l' v =>
      unfold Execution.Updates Execution.WritesAt
      exact Or.inl (Or.inr (Or.inr ⟨l', v, ev_of_run hr, hw⟩))
    | _ => exact hw.elim
  · cases r with
    | alloc c base size lb kd p du ly ex shp =>
      exact Or.inr (Or.inl (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((keepsAt_run hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩))
    | allocFresh c base size lb kd p du ly ex shp content =>
      exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, shp, content, ev_of_run hr, hs.2.1, hs.2.2,
        fun hk => absurd ((crypto_keepsAt_run_fresh hR hr).mp hk) (by rw [hs.1]; exact Bool.false_ne_true)⟩))
    | erase c via => exact Or.inr (Or.inl (Or.inr ⟨c, toHandle via, ev_of_run hr, (cover_iff hR hr rfl l).mp hs⟩))
    | resetDev d =>
      rcases (sets_iff hR u l).mpr ⟨Step.resetDev d, hr, hs⟩ with (hcase | hf) | hund
      · rcases hcase with hz | hfr
        · rcases hz with ⟨c, base, size, gen, o, lb, kd, p, du, ly, shp, he, -, -, -⟩ |
            ⟨c, hh, he, -⟩
          · have hev2 : (readX dom dR run).event u = some (.resetDev d) :=
              ev_of_run (dR := dR) (dom := dom) hr
            rw [he] at hev2
            cases hev2
          · have hev2 : (readX dom dR run).event u = some (.resetDev d) :=
              ev_of_run (dR := dR) (dom := dom) hr
            rw [he] at hev2
            cases hev2
        · rcases hfr with hfresh | hreset
          · obtain ⟨c', base', size', gen', o', lb', kd', p', du', ly', shp', content', he',
              -, -, -⟩ := hfresh
            have hev2 : (readX dom dR run).event u = some (.resetDev d) :=
              ev_of_run (dR := dR) (dom := dom) hr
            rw [he'] at hev2
            cases hev2
          · exact Or.inr (Or.inr (Or.inr (Or.inl hreset)))
      · obtain ⟨v, he⟩ := hf
        have heF : (readX dom dR run).event u = some (.fault l v) := he
        have hev2 : (readX dom dR run).event u = some (.resetDev d) :=
          ev_of_run (dR := dR) (dom := dom) hr
        rw [heF] at hev2
        cases hev2
      · obtain ⟨l', v, he, -⟩ := hund
        have heU : (readX dom dR run).event u = some (.undWrite l' v) := he
        have hev2 : (readX dom dR run).event u = some (.resetDev d) :=
          ev_of_run (dR := dR) (dom := dom) hr
        rw [heU] at hev2
        cases hev2
    | fault l' v =>
      have hl : l' = l := hs
      subst hl
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨v, ev_of_run hr⟩)))
    | undWrite l' v =>
      exact Or.inl (Or.inr (Or.inr ⟨l', v, ev_of_run hr, hs⟩))
    | _ => exact hs.elim

end Gabbro.Core.AB
