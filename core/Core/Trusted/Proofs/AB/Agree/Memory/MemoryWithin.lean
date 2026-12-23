module

public import Core.Trusted.Proofs.AB.Agree.Memory.Memory
import Mathlib.Data.List.Nodup

/- The memory-limit component of the agreement, split out of `AB/Agree/Memory` for size: the reading
   of a run of A keeps every memory limit A keeps (allocations and unzeroed creations alike). -/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- The reading of a run of A keeps every memory limit A keeps. -/
theorem agree_memoryWithin {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    MemoryWithin (readX dom dR ua run) decl.memLimit := by
  intro i d lim hlim cs hnd hcs
  have F : ∀ a ∈ cs, ∃ c base size gen lb kind purpose dur ly shp,
      ((readX dom dR ua run).event a = some (.alloc c base size gen d lb kind purpose dur ly shp) ∨
        ∃ content, (readX dom dR ua run).event a =
          some (.allocFresh c base size gen d lb kind purpose dur ly shp content)) ∧ a ≤ i ∧
      i < run.length ∧ ¬ (readX dom dR ua run).CrashBetween a i ∧
      (∀ τ, a < τ → τ ≤ i → ((State.empty dom dR).after (run.take τ)).cells base =
        ((State.empty dom dR).after (run.take (a + 1))).cells base) ∧
      ∃ cell, ((State.empty dom dR).after (run.take (a + 1))).cells base = some cell ∧ cell.state = .live ∧
        cell.owner = d ∧ cell.size = size ∧
        base ∈ ((State.empty dom dR).after (run.take (a + 1))).sinceStart := by
    intro a ha
    obtain ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, _, hlv, hnc⟩ := hcs a ha
    obtain ⟨kd, ex, shp2, hra, hown⟩ : ∃ kd ex shp2, (run[a]? = some (.alloc c base size lb kd purpose dur ly ex shp2) ∨
        ∃ cv, run[a]? = some (.allocFresh c base size lb kd purpose dur ly ex shp2 cv)) ∧
        d = ((State.empty dom dR).after (run.take a)).dom c := by
      rcases he with he | ⟨cv, he⟩
      · obtain ⟨kd, ex, shp2, hra, _, hown⟩ := run_alloc_of he
        exact ⟨kd, ex, shp2, Or.inl hra, hown⟩
      · obtain ⟨kd, ex, shp2, cv2, hra, _, hown⟩ := run_allocFresh_of he
        exact ⟨kd, ex, shp2, Or.inr ⟨cv2, hra⟩, hown⟩
    have hal : a < run.length := by
      rcases hra with hra | ⟨cv, hra⟩ <;> exact (List.getElem?_eq_some_iff.mp hra).1
    have hsince1 : base ∈ ((State.empty dom dR).after (run.take (a + 1))).sinceStart := by
      rcases hra with hra | ⟨cv, hra⟩
      · rw [after_succ _ run hal]
        rw [List.getElem?_eq_getElem hal] at hra
        rw [Option.some.inj hra]
        exact List.mem_cons_self ..
      · rw [after_succ _ run hal]
        rw [List.getElem?_eq_getElem hal] at hra
        rw [Option.some.inj hra]
        exact List.mem_cons_self ..
    rcases hlv with hlv | hai2
    · obtain ⟨hai, hil, _, hst, cell, hc, hl, ho, hsz⟩ := member_facts hR he hlv hnc
      exact ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, Nat.le_of_lt hai, hil, hnc,
        fun τ h1 h2 => hst τ h1 h2, cell, hc, hl, ho, hsz, hsince1⟩
    · subst a
      have hfirst : ((State.empty dom dR).after (run.take (i + 1))).cells base = some ⟨size,
          ((State.empty dom dR).after (run.take i)).dom c,
          (((State.empty dom dR).after (run.take i)).cells base).elim 0 (fun cell => cell.gen + 1),
          lb, kd, purpose, .live, ly, ex⟩ := by
        rcases hra with hra | ⟨cv, hra⟩
        · rw [after_succ _ run hal]
          rw [List.getElem?_eq_getElem hal] at hra
          rw [Option.some.inj hra, apply_alloc_cells, if_pos rfl]
        · rw [after_succ _ run hal]
          rw [List.getElem?_eq_getElem hal] at hra
          rw [Option.some.inj hra, apply_allocFresh_cells, if_pos rfl]
      refine ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, Nat.le_refl i, hal, ?_,
        fun τ h1 h2 => absurd h2 (by omega), ⟨size,
          ((State.empty dom dR).after (run.take i)).dom c,
          (((State.empty dom dR).after (run.take i)).cells base).elim 0 (fun cell => cell.gen + 1),
          lb, kd, purpose, .live, ly, ex⟩, hfirst, rfl, hown.symm, rfl, hsince1⟩
      rintro ⟨k, _, h1, h2⟩
      have h3 := hR.hb _ _ h1
      have h4 := hR.hb _ _ h2
      omega
  cases cs with
  | nil => exact Nat.zero_le _
  | cons a0 rest =>
    have hbase : ∀ a c base size gen lb kind purpose dur ly shp,
        ((readX dom dR ua run).event a = some (.alloc c base size gen d lb kind purpose dur ly shp) ∨
          ∃ content, (readX dom dR ua run).event a =
            some (.allocFresh c base size gen d lb kind purpose dur ly shp content)) →
        allocBase (readX dom dR ua run) a = base ∧ (readX dom dR ua run).allocSize a = size := by
      intro a c base size gen lb kind purpose dur ly shp he
      rcases he with he | ⟨cv, he⟩
      · unfold allocBase Execution.allocSize
        rw [he]
        exact ⟨rfl, rfl⟩
      · unfold allocBase Execution.allocSize
        rw [he]
        exact ⟨rfl, rfl⟩
    have two : ∀ x y, x ∈ a0 :: rest → y ∈ a0 :: rest → x < y →
        allocBase (readX dom dR ua run) x = allocBase (readX dom dR ua run) y → False := by
      intro x y hx hy hlt heq
      obtain ⟨_, bx, _, _, _, _, _, _, _, _, hex, _, _, _, hstx, cellx, hcx, hlx, _⟩ := F x hx
      obtain ⟨cy, by', sy, gy, lby, ky, py, dy, lyy, _, hey, hyi, _, _, _, _, _, _, _, _, _⟩ := F y hy
      rw [(hbase _ _ _ _ _ _ _ _ _ _ _ hex).1, (hbase _ _ _ _ _ _ _ _ _ _ _ hey).1] at heq
      obtain ⟨kd, ex, shp3, hry, _, _⟩ : ∃ kd ex shp3, (run[y]? = some (.alloc cy by' sy lby kd py dy lyy ex shp3) ∨
          ∃ cv, run[y]? = some (.allocFresh cy by' sy lby kd py dy lyy ex shp3 cv)) ∧
          gy = (((State.empty dom dR).after (run.take y)).cells by').elim 0 (fun cell => cell.gen + 1) ∧
          d = ((State.empty dom dR).after (run.take y)).dom cy := by
        rcases hey with hey | ⟨cv, hey⟩
        · obtain ⟨kd, ex, shp3, hry, hg, hown⟩ := run_alloc_of hey
          exact ⟨kd, ex, shp3, Or.inl hry, hg, hown⟩
        · obtain ⟨kd, ex, shp3, cv2, hry, hg, hown⟩ := run_allocFresh_of hey
          exact ⟨kd, ex, shp3, Or.inr ⟨cv2, hry⟩, hg, hown⟩
      have hyl' : y < run.length := by
        rcases hry with hry | ⟨cv, hry⟩ <;> exact (List.getElem?_eq_some_iff.mp hry).1
      have hms := allSteps_at hR.guar.memorySafe hyl'
      have hcy := hstx y hlt hyi
      rw [hcx, heq] at hcy
      rcases hry with hry | ⟨cv, hry⟩
      · rw [List.getElem?_eq_getElem hyl'] at hry
        rw [Option.some.inj hry] at hms
        have h1 := hms.2.1 cellx hcy
        rw [hlx] at h1
        cases h1
      · rw [List.getElem?_eq_getElem hyl'] at hry
        rw [Option.some.inj hry] at hms
        have h1 := hms.2.1 cellx hcy
        rw [hlx] at h1
        cases h1
    have hnodup : ((a0 :: rest).map (allocBase (readX dom dR ua run))).Nodup := by
      refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact two x y hx hy h hxy
      · exact two y x hy hx h hxy.symm
    have tail : ∀ (S : State), LiveWithin S d lim →
        (∀ a ∈ a0 :: rest, ∃ c base size gen lb kind purpose dur ly shp,
          ((readX dom dR ua run).event a = some (.alloc c base size gen d lb kind purpose dur ly shp) ∨
            ∃ content, (readX dom dR ua run).event a =
              some (.allocFresh c base size gen d lb kind purpose dur ly shp content)) ∧
          base ∈ S.sinceStart ∧
          ∃ cell, S.cells base = some cell ∧ cell.state = .live ∧
            cell.owner = d ∧ cell.size = size) →
        ((a0 :: rest).map (readX dom dR ua run).allocSize).sum ≤ lim := by
      intro S hS cellAtS
      have hmem : ∀ b ∈ (a0 :: rest).map (allocBase (readX dom dR ua run)),
          b ∈ S.sinceStart ∧ ∃ cell,
            S.cells b = some cell ∧ cell.state = .live ∧ cell.owner = d := by
        intro b hb
        obtain ⟨a, ha, hab⟩ := List.mem_map.mp hb
        obtain ⟨_, base, _, _, _, _, _, _, _, _, he, hs, cell, hc, hl, ho, _⟩ := cellAtS a ha
        rw [← hab, (hbase _ _ _ _ _ _ _ _ _ _ _ he).1]
        exact ⟨hs, cell, hc, hl, ho⟩
      have hsum := hS _ hnodup hmem
      rw [List.map_map] at hsum
      rw [map_eq_on (a0 :: rest) (fun a ha => ?_)]
      · exact hsum
      · obtain ⟨_, base, size, _, _, _, _, _, _, _, he, _, cell, hc, _, _, hsz⟩ := cellAtS a ha
        obtain ⟨hb, hs⟩ := hbase _ _ _ _ _ _ _ _ _ _ _ he
        show (readX dom dR ua run).allocSize a = (S.cells (allocBase (readX dom dR ua run) a)).elim 0 Cell.size
        rw [hs, hb, hc, ← hsz]
        rfl
    by_cases hcase : i ∈ a0 :: rest
    · obtain ⟨c0, base0, sz0, gn0, lb0, kdF, pu0, du0, ly0, shpF, he0, _, hil0, _, _, _, _, _, _, _, _⟩ := F i hcase
      obtain ⟨kd0, ex0, shp0, hra0, _, _⟩ : ∃ kd ex shp0,
          (run[i]? = some (.alloc c0 base0 sz0 lb0 kd pu0 du0 ly0 ex shp0) ∨
          ∃ cv, run[i]? = some (.allocFresh c0 base0 sz0 lb0 kd pu0 du0 ly0 ex shp0 cv)) ∧
          gn0 = (((State.empty dom dR).after (run.take i)).cells base0).elim 0 (fun cell => cell.gen + 1) ∧
          d = ((State.empty dom dR).after (run.take i)).dom c0 := by
        rcases he0 with he0 | ⟨cv, he0⟩
        · obtain ⟨kd0, ex0, shp0, hra0, hg, hown⟩ := run_alloc_of he0
          exact ⟨kd0, ex0, shp0, Or.inl hra0, hg, hown⟩
        · obtain ⟨kd0, ex0, shp0, cv2, hra0, hg, hown⟩ := run_allocFresh_of he0
          exact ⟨kd0, ex0, shp0, Or.inr ⟨cv2, hra0⟩, hg, hown⟩
      rw [List.getElem?_eq_getElem hil0] at hra0
      have hB1 := (allSteps_at hR.guar.boundsMet hil0).1 d lim hlim
      rw [← after_succ _ run hil0] at hB1
      have cellAt1 : ∀ a ∈ a0 :: rest, ∃ c base size gen lb kind purpose dur ly shp,
          ((readX dom dR ua run).event a = some (.alloc c base size gen d lb kind purpose dur ly shp) ∨
            ∃ content, (readX dom dR ua run).event a =
              some (.allocFresh c base size gen d lb kind purpose dur ly shp content)) ∧
          base ∈ ((State.empty dom dR).after (run.take (i + 1))).sinceStart ∧
          ∃ cell, ((State.empty dom dR).after (run.take (i + 1))).cells base = some cell ∧
            cell.state = .live ∧ cell.owner = d ∧ cell.size = size := by
        intro a ha
        obtain ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, hai, hil, hncF, hst, cell, hc, hl, ho, hsz, hs1⟩ :=
          F a ha
        by_cases hai2 : a = i
        · subst hai2
          exact ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, hs1, cell, hc, hl, ho, hsz⟩
        · have hai' : a < i := by omega
          have haS : ((readRun (State.empty dom dR) [] run)[a]?).isSome = true := by
            rcases he with he | ⟨cv, he⟩
            · rw [show (readRun (State.empty dom dR) [] run)[a]? = _ from he]
              rfl
            · rw [show (readRun (State.empty dom dR) [] run)[a]? = _ from he]
              rfl
          have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true :=
            isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
          have hsi : base ∈ ((State.empty dom dR).after (run.take i)).sinceStart := by
            have h1 := keeps_until_crash (State.empty dom dR) run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (fun s => base ∈ s.sinceStart)
              (fun s r hr hres h => apply_sinceStart_mono s r hr hres h) hs1 (i - (a + 1)) (by omega)
              (fun m h1 h2 => ⟨fun hc => hncF (crash_between_of hai' haS hiS ⟨m, by omega, by omega, Or.inl hc⟩), fun hc => hncF (crash_between_of hai' haS hiS ⟨m, by omega, by omega, Or.inr hc⟩)⟩)
            rwa [show a + 1 + (i - (a + 1)) = i by omega] at h1
          have hbeq : base ≠ base0 := by
            intro hb2
            exact two a i ha hcase hai'
              (by rw [(hbase _ _ _ _ _ _ _ _ _ _ _ he).1, (hbase _ _ _ _ _ _ _ _ _ _ _ he0).1, hb2])
          have hcell1 : ((State.empty dom dR).after (run.take (i + 1))).cells base = some cell := by
            rcases hra0 with hra0 | ⟨cv, hra0⟩
            · rw [after_succ _ run hil, Option.some.inj hra0, apply_alloc_cells, if_neg hbeq,
                hst i hai' (Nat.le_refl i)]
              exact hc
            · rw [after_succ _ run hil, Option.some.inj hra0, apply_allocFresh_cells, if_neg hbeq,
                hst i hai' (Nat.le_refl i)]
              exact hc
          have hs1' : base ∈ ((State.empty dom dR).after (run.take (i + 1))).sinceStart := by
            rcases hra0 with hra0 | ⟨cv, hra0⟩
            · rw [after_succ _ run hil, Option.some.inj hra0]
              exact List.mem_cons_of_mem _ hsi
            · rw [after_succ _ run hil, Option.some.inj hra0]
              exact List.mem_cons_of_mem _ hsi
          exact ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, hs1', cell, hcell1, hl, ho, hsz⟩
      exact tail _ hB1 cellAt1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha0le, hil, _⟩ := F a0 (List.mem_cons_self ..)
      have ha0i : a0 < i := by
        rcases Nat.lt_or_eq_of_le ha0le with h1 | h1
        · exact h1
        · subst a0
          exact absurd (List.mem_cons_self ..) hcase
      have hkl : i - 1 < run.length := by omega
      have hB := (allSteps_at hR.guar.boundsMet hkl).1 d lim hlim
      rw [← after_succ _ run hkl, show i - 1 + 1 = i by omega] at hB
      have cellAt : ∀ a ∈ a0 :: rest, ∃ c base size gen lb kind purpose dur ly shp,
          ((readX dom dR ua run).event a = some (.alloc c base size gen d lb kind purpose dur ly shp) ∨
            ∃ content, (readX dom dR ua run).event a =
              some (.allocFresh c base size gen d lb kind purpose dur ly shp content)) ∧
          base ∈ ((State.empty dom dR).after (run.take i)).sinceStart ∧
          ∃ cell, ((State.empty dom dR).after (run.take i)).cells base = some cell ∧ cell.state = .live ∧
            cell.owner = d ∧ cell.size = size := by
        intro a ha
        obtain ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, hai, hil, hncF, hst, cell, hc, hl, ho, hsz, hs1⟩ :=
          F a ha
        have hai' : a < i := by
          rcases Nat.lt_or_eq_of_le hai with h1 | h1
          · exact h1
          · exact absurd (h1 ▸ ha) hcase
        have haS : ((readRun (State.empty dom dR) [] run)[a]?).isSome = true := by
          rcases he with he | ⟨cv, he⟩
          · rw [show (readRun (State.empty dom dR) [] run)[a]? = _ from he]
            rfl
          · rw [show (readRun (State.empty dom dR) [] run)[a]? = _ from he]
            rfl
        have hiS : ((readRun (State.empty dom dR) [] run)[i]?).isSome = true :=
          isSome_of_lt (by rw [readRun_length]; simp only [List.length_nil]; omega)
        have hsi : base ∈ ((State.empty dom dR).after (run.take i)).sinceStart := by
          have h1 := keeps_until_crash (State.empty dom dR) run (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (fun s => base ∈ s.sinceStart)
            (fun s r hr hres h => apply_sinceStart_mono s r hr hres h) hs1 (i - (a + 1)) (by omega)
            (fun m h1 h2 => ⟨fun hc => hncF (crash_between_of hai' haS hiS ⟨m, by omega, by omega, Or.inl hc⟩), fun hc => hncF (crash_between_of hai' haS hiS ⟨m, by omega, by omega, Or.inr hc⟩)⟩)
          rwa [show a + 1 + (i - (a + 1)) = i by omega] at h1
        exact ⟨c, base, size, gen, lb, kind, purpose, dur, ly, shp, he, hsi, cell,
          by rw [hst i hai' (Nat.le_refl i)]; exact hc, hl, ho, hsz⟩
      exact tail _ hB cellAt


end Gabbro.Core.AB
