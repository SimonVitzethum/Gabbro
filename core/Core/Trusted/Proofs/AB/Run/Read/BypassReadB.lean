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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- Every queued device write of a faithful run carries its step's context: device writes are
    faithful, so the queued event's context is the entry's. -/
theorem devPending_ctx {dom : Ctx → Domain} {run : Run}
    (hf : Faithful (State.empty dom dR) run) :
    ∀ p ∈ ((State.empty dom dR).after run).devPending, p.2.2.ctx = p.1 := by
  induction run using List.reverseRecOn with
  | nil => intro p hp; cases hp
  | append_singleton run r ih =>
    intro p hp
    have hf1 : Faithful (State.empty dom dR) run := by
      intro k st hk
      have hk' : (run ++ [r])[k]? = some st := by
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
        exact hk
      have h := hf k st hk'
      rwa [List.take_append_of_le_length (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hk).1)] at h
    have hfr : faithfulAt ((State.empty dom dR).after run) r := by
      have h := hf run.length r (by
        rw [List.getElem?_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem?_singleton, if_true])
      rwa [List.take_append_of_le_length (le_refl _), List.take_length] at h
    have hsucc : (State.empty dom dR).after (run ++ [r]) =
        r.apply ((State.empty dom dR).after run) := by
      show List.foldl Step.apply _ (run ++ [r]) = _
      rw [List.foldl_append]
      rfl
    rw [hsucc] at hp
    cases r with
    | devWrite c via ev =>
      simp only [Step.apply, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hfr.1
      · exact ih hf1 p hp
    | _ =>
      simp only [Step.apply, List.mem_filter] at hp
      first
        | exact ih hf1 p hp
        | exact ih hf1 p hp.1
        | exact ih hf1 p (List.mem_reverse.mp (List.mem_of_mem_eraseP (List.mem_reverse.mp hp)))
        | cases hp

/-- A keeps the entries of the bypass as B reads them off the reading, in order. -/
theorem bypass_read {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run} (hR : RunOk decl hw dom dR run) :
    ∀ n, n ≤ run.length → ((State.empty dom dR).after (run.take n)).bypass =
      ((readX dom dR ua run).bypassAt n).map (entryOf dom dR run) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    have hnl : n < run.length := by omega
    have hih := ih (by omega)
    have hev := readX_at (ua := ua) (dR := dR) (dom := dom) hnl rfl
    have hf := allSteps_at (hR.guar.faithful hR.coh) hnl
    have hftake : Faithful (State.empty dom dR) (run.take n) := by
      intro k st hk
      have hkn : k < n := by
        have h1 := (List.getElem?_eq_some_iff.mp hk).1
        rw [List.length_take] at h1
        omega
      rw [List.getElem?_take_of_lt hkn] at hk
      have hk2 : run[k]'(by omega) = st :=
        Option.some.inj ((List.getElem?_eq_getElem (show k < run.length by omega)).symm.trans hk)
      rw [← hk2]
      simpa only [List.take_take, Nat.min_eq_left (Nat.le_of_lt hkn)] using
        allSteps_at (hR.guar.faithful hR.coh) (show k < run.length by omega)
    have hms := allSteps_at hR.guar.memorySafe hnl
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe (hR.guar.faithful hR.coh)
        (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) (not_mem_undWrite_of_memorySafe hR.guar.memorySafe)
        n (by omega)
    have hup : (readX dom dR ua run).upTo (n + 1) =
        readRun (State.empty dom dR) [] (run.take n) ++
          [readStep ((State.empty dom dR).after (run.take n)) (readRun (State.empty dom dR) [] (run.take n)) run[n]] := by
      rw [upTo_readX dom run hn, take_succ_get hnl, readRun_snoc]
    have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hnl)
    rw [after_succ _ run hnl]
    show _ = ((readX dom dR ua run).bypassStep n ((readX dom dR ua run).bypassAt n)).map (entryOf dom dR run)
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
      have hk : keepsIn (readX dom dR ua run).durRegion ((readX dom dR ua run).upTo (n + 1)) n =
          ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec := by
        rw [hup]
        have hd : (readX dom dR ua run).durRegion = ((State.empty dom dR).after (run.take n)).durRegion :=
          (empty_after_durRegion dom dR (run.take n) (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).symm
        rw [hd]
        have := keepsIn_alloc hvis.labels c base size label kind purpose dur layout exec shp
        rw [hlen] at this
        exact this
      show (if ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec then _ else _) =
        List.map _ (if keepsIn (readX dom dR ua run).durRegion ((readX dom dR ua run).upTo (n + 1)) n then _ else _)
      rw [hk]
      cases ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec with
      | true => exact hih
      | false =>
        show _ = List.map _ (List.map _ _ ++ _)
        rw [List.map_append, List.map_map, ← hih]
        rfl
    | allocFresh c base size label kind purpose dur layout exec shp content =>
      have hk : keepsIn (readX dom dR ua run).durRegion ((readX dom dR ua run).upTo (n + 1)) n =
          ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec := by
        rw [hup]
        have hd : (readX dom dR ua run).durRegion = ((State.empty dom dR).after (run.take n)).durRegion :=
          (empty_after_durRegion dom dR (run.take n) (fun snap hmem => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap (List.mem_of_mem_take hmem))).symm
        rw [hd]
        have := keepsIn_allocFresh hvis.labels c base size label kind purpose dur layout exec shp content
        rw [hlen] at this
        exact this
      show (if ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec then _ else _) =
        List.map _ (if keepsIn (readX dom dR ua run).durRegion ((readX dom dR ua run).upTo (n + 1)) n then _ else _)
      rw [hk]
      cases ((State.empty dom dR).after (run.take n)).keeps c base size label kind exec with
      | true => exact hih
      | false =>
        show _ = List.map _ (List.map _ _ ++ _)
        rw [List.map_append, List.map_map, ← hih]
        rfl
    | erase c via =>
      have hsz : (cellSizeIn ((readX dom dR ua run).upTo n) (toHandle via)).getD 0 =
          capSize ((State.empty dom dR).after (run.take n)) via := by
        rw [upTo_readX dom run (Nat.le_of_lt hnl), cellSize_usable dom run (Nat.le_of_lt hnl) (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) hms.1]
        rfl
      show (List.map _ (List.range (capSize ((State.empty dom dR).after (run.take n)) via)) ++ _) =
        List.map _ (List.map _ (List.range ((cellSizeIn ((readX dom dR ua run).upTo n) (toHandle via)).getD 0)) ++ _)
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
        have hlw : lastWhere n (fun k => match (readX dom dR ua run).event k with
            | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
                ((List.range n).all fun j => !(decide (k < j) &&
                  !identAlive (readX dom dR ua run).event l hh e k (j + 1)))
            | _ => false) = some w := by
          apply lastWhere_of hlt
          · rw [hev]
            show (e.kind.writes && decide (e.loc = l) && (List.range n).all _) = true
            rw [hwr, decide_eq_true hloc]
            simp only [Bool.true_and]
            have haliveKey : ∀ u, w < u → u ≤ n →
              identAlive (readX dom dR ua run).event l hh e w u = true := by
              intro u
              induction u with
              | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w)
              | succ u ih =>
                intro hu hu2
                by_cases huw : u = w
                · subst huw
                  exact identAlive_posting hev
                · have hwu : w < u := by omega
                  have ih' := ih hwu (by omega)
                  have hult : u < n := by omega
                  have hc1 := hnod u hwu hult
                  have hc2 := hnocr.1 u hwu hult
                  have hc3 := hnocr.2.1 u hwu hult
                  have hc4 := hnocr.2.2 u hwu hult
                  unfold identAlive at ih' ⊢
                  rw [identState_succ]
                  cases hevK : (readX dom dR ua run).event u with
                  | none =>
                    simp only [identStep, hevK]
                    exact ih'
                  | some x =>
                    cases x with
                    | devWrite h'' e'' =>
                      by_cases hid : (decide (h'' = hh) && e''.same e) = true
                      · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true,
                          decide_eq_false (show ¬u = w by omega), Bool.or_false]
                        exact ih'
                      · have hnf : (decide (h'' = hh) && e''.same e) = false := by
                          rw [← Bool.not_eq_true]; exact hid
                        simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                        exact ih'
                    | drainDevTo h'' e'' v' =>
                      rcases hc4 h'' e'' v' with h1 | h1 | h1
                      · exact absurd hevK h1
                      · have hnf : (decide (h'' = hh) && e''.same e) = false := by
                          rw [← Bool.not_eq_true]
                          intro htrue
                          rw [Bool.and_eq_true] at htrue
                          apply h1
                          refine ⟨?_, Event.same_eq htrue.2⟩
                          by_contra hc
                          rw [decide_eq_false hc] at htrue
                          cases htrue.1
                        simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                        exact ih'
                      · unfold identAlive at h1
                        rw [identState_succ] at h1
                        exact h1
                    | drainDev l'' =>
                      by_cases hl'' : l'' = l
                      · subst hl''
                        exact absurd hevK hc1
                      · simp only [identStep, hevK, hl'', if_false]
                        exact ih'
                    | crash => exact absurd hevK hc2
                    | resetDev d' => exact absurd hevK (hc3 d')
                    | _ =>
                      simp only [identStep, hevK]
                      exact ih'
            refine List.all_eq_true.mpr ?_
            intro j hj
            have hjn : j < n := List.mem_range.mp hj
            by_cases hjw : w < j
            · simp only [decide_eq_true hjw]
              simp only [haliveKey (j + 1) (by omega) (by omega), Bool.not_true, Bool.true_and, Bool.and_false, Bool.not_false]
            · simp only [decide_eq_false hjw, Bool.false_and, Bool.not_false]
          · intro v hv1 hv2
            cases hv' : (readX dom dR ua run).event v with
            | none => rfl
            | some e2 =>
              cases e2 with
              | devWrite h2 e' =>
                show (e'.kind.writes && decide (e'.loc = l) && (List.range n).all _) = false
                by_cases hl2 : e'.loc = l
                · by_cases hw2 : e'.kind.writes = true
                  · rcases hmax v h2 e' hv1 hv2 hv' hw2 with hh | ⟨k, hk1, hk2, hk3⟩
                    · exact (hh hl2).elim
                    · simp only [hw2, decide_eq_true hl2, Bool.and_true]
                      cases hall : ((List.range n).all fun j => !(decide (v < j) &&
                          !identAlive (readX dom dR ua run).event l h2 e' v (j + 1))) with
                      | false => rfl
                      | true =>
                        have hterm := List.all_eq_true.mp hall k (List.mem_range.mpr hk2)
                        rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd, hid⟩
                        · simp only [decide_eq_true hk1, Bool.true_and, Bool.not_not] at hterm
                          unfold identAlive at hterm
                          rw [identState_succ] at hterm
                          simp only [identStep, hd, eq_self_iff_true, if_true, Bool.false_eq_true] at hterm
                        · simp only [decide_eq_true hk1, Bool.true_and, Bool.not_not] at hterm
                          unfold identAlive at hterm
                          rw [identState_succ] at hterm
                          simp only [identStep, hc, Bool.false_eq_true] at hterm
                        · simp only [decide_eq_true hk1, Bool.true_and, Bool.not_not] at hterm
                          unfold identAlive at hterm
                          rw [identState_succ] at hterm
                          simp only [identStep, hd, Bool.false_eq_true] at hterm
                        · simp only [decide_eq_true hk1, Bool.true_and, Bool.not_not] at hterm
                          rw [hid] at hterm
                          cases hterm
                  · simp only [hw2, Bool.false_and]
                · simp only [decide_eq_false hl2, Bool.and_false, Bool.false_and]
              | _ => rfl
        simp only [readStep]
        show (Step.apply ((State.empty dom dR).after (run.take n)) (.drainDev l)).bypass =
          List.map (entryOf dom dR run)
            ((lastWhere n (fun k => match (readX dom dR ua run).event k with
              | some (.devWrite hh e) => e.kind.writes && decide (e.loc = l) &&
                  ((List.range n).all fun j => !(decide (k < j) &&
                    !identAlive (readX dom dR ua run).event l hh e k (j + 1)))
              | _ => false)).elim
              ((readX dom dR ua run).bypassAt n) (fun u => match (readX dom dR ua run).event u with
              | some (.devWrite _ e) => (e.ctx, l, n, false) :: (readX dom dR ua run).bypassAt n
              | _ => (readX dom dR ua run).bypassAt n))
        rw [hlw]
        show (Step.apply ((State.empty dom dR).after (run.take n)) (.drainDev l)).bypass =
          List.map (entryOf dom dR run)
            (match (readX dom dR ua run).event w with
              | some (.devWrite _ e) => (e.ctx, l, n, false) :: (readX dom dR ua run).bypassAt n
              | _ => (readX dom dR ua run).bypassAt n)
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
    | drainDevTo c1 via1 ev1 v1 =>
      have hctx1 : ev1.ctx = c1 :=
        devPending_ctx (dom := dom) (dR := dR) hftake (c1, via1, ev1) hms.1
      simp only [readStep, Execution.bypassStep, Step.apply, List.map_cons, hih, hctx1]
    | _ => simp only [readStep]; exact hih

/-- A read of the reading sees the newest update of each word it reads that still holds. -/
theorem rfVisible_readStep (s : State) (pre : List Ev) (r : Step) : (readStep s pre r).RfVisible s.durRegion pre := by
  cases r with
  | access c via ev a d =>
    refine ⟨fun hk => ?_, fun hk hp => ?_⟩
    · show (if ev.kind = .write then none else _) = _
      rw [if_neg hk]
    · show (if ev.kind = .read ∨ ev.part = {} then none else _) = _
      have hk' : ev.kind ≠ .read := fun h => by rw [show ev.kind.writes = false by rw [h]; rfl] at hk; cases hk
      rw [if_neg fun h => h.elim hk' hp]
  | ctEq c a b d t => exact ⟨rfl, rfl⟩
  | crypto c key nonce purpose algo d =>
    show (nonce.bind fun n => visibleUpdate s.durRegion pre n) =
      (nonce.map fun n => (n, s.word n)).bind fun p => visibleUpdate s.durRegion pre p.1
    cases nonce <;> rfl
  | _ => trivial

end Gabbro.Core.AB
