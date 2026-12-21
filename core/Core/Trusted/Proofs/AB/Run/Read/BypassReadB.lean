module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Proofs.AB.Sim.EmitT
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Runtime.Cover
public import Core.Trusted.Proofs.AB.Run.Read.BypassReadA

/-
  B reads the entries of the bypass off the reading of a run of A exactly as A keeps them, in order
  (`bypass_read`): each with its context and word, the index of the update that made it, and whether a fence
  of its context came since; A's entry holds the value the word had at that update. A read of the reading sees
  the newest update that still holds (`rfVisible_readStep`), the canonical read of B's transient runs.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- A keeps the entries of the bypass as B reads them off the reading, in order. -/
theorem bypass_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).bypass =
      ((readX dom dR run).bypassAt n).map (entryOf dom dR run) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hnl : n < run.length := by omega
    have hih := ih (by omega)
    have hev := readX_at (dR := dR) (dom := dom) hnl rfl
    have hf := allSteps_at hR.guar.faithful hnl
    have hms := allSteps_at hR.guar.memorySafe hnl
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) n (by omega)
    have hup : (readX dom dR run).upTo (n + 1) =
        readRun (State.empty dom dR) [] (run.take n) ++
          [readStep ((State.empty dom dR).after (run.take n)) (readRun (State.empty dom dR) [] (run.take n)) run[n]] := by
      rw [upTo_readX dom run hn, take_succ_get hnl, readRun_snoc]
    have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hnl)
    rw [after_succ _ run hnl]
    show _ = ((readX dom dR run).bypassStep n ((readX dom dR run).bypassAt n)).map (entryOf dom dR run)
    unfold Execution.bypassStep
    rw [hev]
    have hc0 := allSteps_at hR.guar.cryptoHygienic.1 hnl
    revert hf hms hup hc0
    generalize run[n] = st
    intro hf hms hup hc0
    cases st with
    | access c via ev a d =>
      have hc : ev.ctx = c := hf.1
      by_cases hw : ev.kind.writes = true
      · show (if ev.kind.writes then _ else _) = List.map _ (if ev.kind.writes then _ else _)
        rw [if_pos hw, if_pos hw, List.map_cons, ← hih, hc]
      · show (if ev.kind.writes then _ else _) = List.map _ (if ev.kind.writes then _ else _)
        rw [if_neg hw, if_neg hw, hih]
    | alloc c base size label kind purpose dur layout exec shp =>
      have hk : keepsIn (readX dom dR run).durRegion ((readX dom dR run).upTo (n + 1)) n =
          ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec := by
        rw [hup]
        have hd : (readX dom dR run).durRegion = ((State.empty dom dR).after (run.take n)).durRegion :=
          (empty_after_durRegion dom dR (run.take n) (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).symm
        rw [hd]
        have := keepsIn_alloc hvis.labels c base size label kind purpose dur layout exec shp
        rw [hlen] at this
        exact this
      show (if ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec then _ else _) =
        List.map _ (if keepsIn (readX dom dR run).durRegion ((readX dom dR run).upTo (n + 1)) n then _ else _)
      rw [hk]
      cases ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec with
      | true => exact hih
      | false =>
        show _ = List.map _ (List.map _ _ ++ _)
        rw [List.map_append, List.map_map, ← hih]
        rfl
    | allocFresh c base size label kind purpose dur layout exec shp content =>
      have hk : keepsIn (readX dom dR run).durRegion ((readX dom dR run).upTo (n + 1)) n =
          ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec := by
        rw [hup]
        have hd : (readX dom dR run).durRegion = ((State.empty dom dR).after (run.take n)).durRegion :=
          (empty_after_durRegion dom dR (run.take n) (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).symm
        rw [hd]
        have := keepsIn_allocFresh hvis.labels c base size label kind purpose dur layout exec shp content
        rw [hlen] at this
        exact this
      show (if ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec then _ else _) =
        List.map _ (if keepsIn (readX dom dR run).durRegion ((readX dom dR run).upTo (n + 1)) n then _ else _)
      rw [hk]
      cases ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec with
      | true => exact hih
      | false =>
        show _ = List.map _ (List.map _ _ ++ _)
        rw [List.map_append, List.map_map, ← hih]
        rfl
    | erase c via =>
      have hsz : (cellSizeIn ((readX dom dR run).upTo n) (toHandle via)).getD 0 =
          capSize ((State.empty dom dR).after (run.take n)) via := by
        rw [upTo_readX dom run (Nat.le_of_lt hnl), cellSize_usable dom run (Nat.le_of_lt hnl) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hms.1]
        rfl
      show (List.map _ (List.range (capSize ((State.empty dom dR).after (run.take n)) via)) ++ _) =
        List.map _ (List.map _ (List.range ((cellSizeIn ((readX dom dR run).upTo n) (toHandle via)).getD 0)) ++ _)
      rw [hsz, List.map_append, List.map_map, ← hih]
      rfl
    | fence c o =>
      show List.map _ _ = List.map _ (List.map _ _)
      rw [hih, List.map_map, List.map_map]
      congr 1
      funext p
      show (if p.1 = c then _ else _) = entryOf dom dR run (if p.1 = c then _ else _)
      split <;> rfl
    | drainDev l =>
      obtain ⟨c0, v0, e0, hmem0, hloc0, _⟩ := hms
      cases hfA : ((State.empty dom dR).after (run.take n)).devPending.find?
          (fun p => p.2.2.loc = l) with
      | none =>
        exfalso
        exact (List.find?_eq_none.mp hfA (c0, v0, e0) (List.mem_of_find?_eq_some hmem0)) (decide_eq_true hloc0)
      | some p0 =>
        have hpred := List.find?_some hfA
        have hp0loc : p0.2.2.loc = l := decide_eq_true_iff.mp hpred
        have hf' : ((State.empty dom dR).after (run.take n)).devPending.find?
            (fun p => p.2.2.loc = l) = some p0 := hfA
        obtain ⟨w, hh, e, hev, hctx, hwr, hloc, hval, hlt, hmax, hnod, hnocr⟩ :=
          pending_find_reading hR n (by omega) l p0.1 p0.2.1 p0.2.2 hf' hp0loc
        have hlw : lastWhere n (fun k => match (readX dom dR run).event k with
            | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
                ((List.range n).all fun j => !(decide (k < j) &&
                  (match (readX dom dR run).event j with
                   | some (.drainDev l') => decide (l' = l)
                   | some .crash => true
                   | _ => false)))
            | _ => false) = some w := by
          apply lastWhere_of hlt
          · rw [hev]
            show (e.kind.writes && decide (e.loc = l) && (List.range n).all _) = true
            rw [hwr, decide_eq_true hloc]
            simp only [Bool.true_and]
            refine List.all_eq_true.mpr ?_
            intro j hj
            have hjn : j < n := List.mem_range.mp hj
            by_cases hjw : w < j
            · cases hevj : (readX dom dR run).event j with
              | none => (dsimp only <;> rw [decide_eq_true hjw] <;> decide)
              | some ej =>
                cases ej with
                | drainDev l' =>
                  by_cases hl' : l' = l
                  · subst hl'
                    exact absurd hevj (hnod j hjw hjn)
                  · (dsimp only <;> rw [decide_eq_true hjw, decide_eq_false hl'] <;> decide)
                | crash => exact absurd hevj (hnocr.1 j hjw hjn)
                | resetDev d' => exact absurd hevj (hnocr.2 j hjw hjn d')
                | _ => (dsimp only <;> rw [decide_eq_true hjw] <;> decide)
            · simp only [decide_eq_false hjw, Bool.false_and, Bool.not_false]
          · intro v hv1 hv2
            cases hv' : (readX dom dR run).event v with
            | none => rfl
            | some e2 =>
              cases e2 with
              | devWrite h2 e' =>
                show (e'.kind.writes && decide (e'.loc = l) && (List.range n).all _) = false
                by_cases hl2 : e'.loc = l
                · by_cases hw2 : e'.kind.writes = true
                  · exact (hmax v h2 e' hv1 hv2 hv' hl2 hw2).elim
                  · simp only [hw2, Bool.false_and]
                · simp only [decide_eq_false hl2, Bool.and_false, Bool.false_and]
              | _ => rfl
        simp only [readStep]
        show (Step.apply ((State.empty dom dR).after (run.take n)) (.drainDev l)).bypass =
          List.map (entryOf dom dR run)
            ((lastWhere n (fun k => match (readX dom dR run).event k with
              | some (.devWrite _ e) => e.kind.writes && decide (e.loc = l) &&
                  ((List.range n).all fun j => !(decide (k < j) &&
                    (match (readX dom dR run).event j with
                     | some (.drainDev l') => decide (l' = l)
                     | some .crash => true
                     | _ => false)))
              | _ => false)).elim
              ((readX dom dR run).bypassAt n) (fun u => match (readX dom dR run).event u with
              | some (.devWrite _ e) => (e.ctx, l, n, false) :: (readX dom dR run).bypassAt n
              | _ => (readX dom dR run).bypassAt n))
        rw [hlw]
        show (Step.apply ((State.empty dom dR).after (run.take n)) (.drainDev l)).bypass =
          List.map (entryOf dom dR run)
            (match (readX dom dR run).event w with
              | some (.devWrite _ e) => (e.ctx, l, n, false) :: (readX dom dR run).bypassAt n
              | _ => (readX dom dR run).bypassAt n)
        simp only [hev, List.map_cons, ← hih, hctx]
        show (((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l)).elim
            (((State.empty dom dR).after (run.take n)).bypass)
            (fun p => (p.1, l, ((State.empty dom dR).after (run.take n)).word l, false) ::
              ((State.empty dom dR).after (run.take n)).bypass) =
          (p0.1, l, ((State.empty dom dR).after (run.take n)).word l, false) ::
            ((State.empty dom dR).after (run.take n)).bypass
        simp only [hfA, Option.elim]
    | restore snap =>
      exact (hc0 : False).elim
    | _ => simp only [readStep]; exact hih

/-- A read of the reading sees the newest update of each word it reads that still holds. -/
theorem rfVisible_readStep (s : State) (pre : List Ev) (r : Step) : (readStep s pre r).RfVisible s.durRegion pre := by
  cases r with
  | access c via ev a d =>
    intro hk
    show (if ev.kind = .write then none else _) = _
    rw [if_neg hk]
  | ctEq c a b d => exact ⟨rfl, rfl⟩
  | crypto c key nonce purpose algo d =>
    show (nonce.bind fun n => visibleUpdate s.durRegion pre n) =
      (nonce.map fun n => (n, s.word n)).bind fun p => visibleUpdate s.durRegion pre p.1
    cases nonce <;> rfl
  | _ => trivial

end Gabbro.Core.AB
