module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemClassA
public import Core.Trusted.Proofs.K3.M1.Inout.AllStepsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Runs of `p_mem` over machine A (assignment K3-W2b): the per-step predicate closure
  along a run (`allSteps_reaches_mem`, as for the ask-once family), the reference
  invariant after any prefix of the emitted steps, and the combined per-step
  predicate of the A grants that read the state (memory safety, downward flow,
  cryptographic hygiene, faithfulness, typing, stores within label and reads-from)
  in `MemPredA.lean`.
-/

/-- A per-step predicate proved at every event of a `p_mem` run holds on the emitted
    run. -/
theorem allSteps_reaches_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {P : State → Step → Prop}
    (hP : ∀ {u e v}, MemInv base u → CStep (M.code txt) (M.decl txt) h u e v →
      MemInv base v ∧ AllSteps u.ref (CEv.emit e) P) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, MemInv base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    MemInv base u ∧ AllSteps s.ref (emitted CEv.emit es) P := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    exact ⟨hs, allSteps_nil⟩
  | cons e hstep _ ih =>
    obtain ⟨hinv, hstepP⟩ := hP hs hstep
    obtain ⟨ihinv, ihall⟩ := ih hinv
    refine ⟨ihinv, ?_⟩
    have hafter := ref_after_emit hstep
    rw [hafter] at ihall
    simp only [emitted, List.flatMap_cons]
    exact allSteps_append hstepP ihall

/-- Taking `n` of an append of length at least `n` is taking `n` of the first list. -/
theorem mem_take_append_of_le {α : Type} {l1 l2 : List α} {n : Nat}
    (hn : n ≤ l1.length) : (l1 ++ l2).take n = l1.take n := by
  induction l1 generalizing n with
  | nil =>
    simp only [List.length_nil] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    rfl
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons]
      rw [ih (by simp only [List.length_cons] at hn ⊢; omega)]

/-- Taking a whole list and then `k` more of an append. -/
theorem mem_take_append_length_add {α : Type} (L T : List α) (k : Nat) :
    (L ++ T).take (L.length + k) = L ++ T.take k := by
  induction L generalizing k with
  | nil => simp only [List.length_nil, Nat.zero_add, List.nil_append]
  | cons a L ih =>
    simp only [List.cons_append, List.length_cons]
    rw [show L.length + 1 + k = (L.length + k) + 1 by omega, List.take_succ_cons, ih]

/-- The state after an append is the state after the two parts in order. -/
theorem mem_after_append {s : State} {l1 l2 : Run} :
    s.after (l1 ++ l2) = (s.after l1).after l2 := by
  simp only [State.after, List.foldl_append]

/-- The reference invariant after any prefix of the steps a classified `p_mem` event
    emits. -/
theorem memRefInv_after_emit_take {base : Nat} {u : CSys} {e : Option CEv}
    (hu : MemInv base u) (hev : @MemEvForm base u e) {n : Nat}
    (hn : n ≤ (CEv.emit e).length) : MemRefInv (u.ref.after ((CEv.emit e).take n)) := by
  obtain ⟨href, -, -, -, -, -, -, -, -, -, -, hfreed, hcellInv⟩ := hu
  rcases hev with ⟨d, cell, w, rfl, -⟩ | ⟨b, d, shp, cell, w, rfl, hpc, hb⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ | ⟨b, g, d, cell, w, rfl, hpc, hcap⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ |
    ⟨m, rfl, hl, hp⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pcs, ns, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩ |
    ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨d, cell, w, rfl, -⟩ | ⟨l, rfl⟩
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.alloc 0 b 512 0 .data 0 d
        (fun _ => some (0, 1)) false shp)) false d cell w false)) =
        [.alloc 0 b 512 0 .data 0 d (fun _ => some (0, 1)) false shp, .tick 0 d false,
          .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have halloc : MemRefInv (Step.apply u.ref (.alloc 0 b 512 0 .data 0 d
        (fun _ => some (0, 1)) false shp)) :=
      memRefInv_allocStep href hb (hfreed (Or.inr hpc))
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact halloc
    · exact memRefInv_tick halloc 0 d false
    · exact memRefInv_tick halloc 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ b + 512 ≤ 2 ^ 64 := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', -, -, hb512', -, -, -, -, -⟩ := hs
        exact ⟨b', g', hcap1', hb512'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b', g2, hcap1p, hb512⟩ := hsucc1
    have hbb : b' = b := congrArg Cap.loc (hcap1p.symm.trans hcap)
    have hblt : b < 2 ^ 64 := by
      rw [← hbb]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega))
        hb512
    have hstore : MemRefInv (Step.apply u.ref (.access 0 ⟨b, g, true⟩
        ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) :=
      memRefInv_storeStep href hblt rfl
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact hstore
    · exact memRefInv_tick hstore 0 d false
    · exact memRefInv_tick hstore 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.access 0 ⟨b, g, true⟩
        ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) true d cell w false)) =
        [.access 0 ⟨b, g, true⟩ ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d,
          .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    have hsucc1 : ∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ b + 512 ≤ 2 ^ 64 := by
      rcases hcellInv.2 (by omega) with hs | hf
      · obtain ⟨b', g', hcap1', -, -, hb512', -, -, -, -, -⟩ := hs
        exact ⟨b', g', hcap1', hb512'⟩
      · exfalso
        rw [hcap] at hf
        cases hf.1
    obtain ⟨b', g2, hcap1p, hb512⟩ := hsucc1
    have hbb : b' = b := congrArg Cap.loc (hcap1p.symm.trans hcap)
    have hblt : b < 2 ^ 64 := by
      rw [← hbb]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (show (0 : Nat) < 512 by omega))
        hb512
    have hload : MemRefInv (Step.apply u.ref (.access 0 ⟨b, g, true⟩
        ⟨0, .read, b, .sc, 7, readsFrom u.ref b, 1, 0, 0⟩ none d)) :=
      memRefInv_loadStep href hblt (by omega) rfl
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact hload
    · exact memRefInv_tick hload 0 d false
    · exact memRefInv_tick hload 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 (some (.send 0 ⟨512, 0, 512⟩ 0 false none))
        true d cell w false)) =
        [.send 0 ⟨512, 0, 512⟩ 0 false none, .tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.env (.recv 0 m))) = [.recv 0 m] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_recv href hl hp
  · have hemit : CEv.emit (some (.env .crash)) = [.crash] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_crash href
  · have hemit : CEv.emit (some (.env (.writeBack l))) = [.writeBack l] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_writeBack href l
  · have hemit : CEv.emit (some (.spec 0 pcs ns cell w sc ds)) =
        [.spec 0 pcs ns cell w sc ds] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_spec href 0 pcs ns cell w sc ds
  · have hemit : CEv.emit (some (.noise cell w)) = [.noise cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact href
  · have hemit : CEv.emit (some (.act 0 (some (.allocFail 0 512 0 .data 0 d
        (fun _ => some (0, 1)) false)) false d cell w false)) =
        [.allocFail 0 512 0 .data 0 d (fun _ => some (0, 1)) false, .tick 0 d false,
          .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 3 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact href
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.act 0 none false d cell w false)) =
        [.tick 0 d false, .touch 0 cell w] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 2 := hn
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact href
    · exact memRefInv_tick href 0 d false
    · exact memRefInv_tick href 0 d false
  · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_drainDev href l

  · have hemit : CEv.emit (some (.env (.drainDev l))) = [.drainDev l] := rfl
    rw [hemit] at hn ⊢
    have hn2 : n ≤ 1 := hn
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · exact href
    · exact memRefInv_drainDev href l

/-- The reference invariant after any prefix of the emitted run of a `p_mem` run. -/
theorem memRefInv_after_take_emitted {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false) :
    ∀ {s : CSys} {es : List (Option CEv)} {u : CSys}, MemInv base s →
    ReachesBy (CStep (M.code txt) (M.decl txt) h) s es u →
    ∀ {n : Nat}, n ≤ (emitted CEv.emit es).length →
    MemRefInv (s.ref.after ((emitted CEv.emit es).take n)) := by
  intro s es u hs hr
  induction hr with
  | refl s =>
    intro n hn
    simp only [emitted, List.flatMap_nil, List.length_nil] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact hs.1
  | cons e hstep _ ih =>
    intro n hn
    obtain ⟨hinv, hev, -⟩ := cstep_mem_class F hf hc hs hstep
    simp only [emitted, List.flatMap_cons, List.length_append] at hn
    simp only [emitted, List.flatMap_cons] at ⊢
    by_cases hn1 : n ≤ (CEv.emit e).length
    · rw [mem_take_append_of_le hn1]
      exact memRefInv_after_emit_take hs hev hn1
    · have hn_eq : n = (CEv.emit e).length + (n - (CEv.emit e).length) := by omega
      rw [hn_eq]
      rw [mem_take_append_length_add, mem_after_append, ← ref_after_emit hstep]
      exact ih hinv (by simp only [emitted]; omega)

end Gabbro.Core.Goal.M1.Inout
