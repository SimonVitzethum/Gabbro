module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Proofs.AB.Sim.EmitT
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Runtime.Cover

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

theorem filterMap_range_getElem {α : Type} (l : List α) :
    ∀ n, (List.range n).filterMap (fun i => l[i]?) = l.take n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.filterMap_append, ih, List.take_succ]
    cases h : l[n]? with
    | none => simp only [List.filterMap_cons, List.filterMap_nil, h, Option.toList]
    | some a => simp only [List.filterMap_cons, List.filterMap_nil, h, Option.toList]

/-- The first `n` events of the reading are the reading of the first `n` steps. -/
theorem upTo_readX (dom : Ctx → Domain) (run : Run) {n : Nat} (hn : n ≤ run.length) :
    (readX dom dR run).upTo n = readRun (State.empty dom dR) [] (run.take n) := by
  show (List.range n).filterMap (fun i => (readRun (State.empty dom dR) [] run)[i]?) = _
  rw [filterMap_range_getElem]
  obtain ⟨l, hl⟩ := reading_prefix (State.empty dom dR) run n
  rw [hl]
  exact List.take_left' (readRun_take_length _ run hn)

/-- Every entry of the bypass after the first `n` events names an update among them. -/
theorem bypassAt_lt (x : Execution) : ∀ n, ∀ p ∈ x.bypassAt n, p.2.2.1 < n := by
  intro n
  induction n with
  | zero => intro p hp; cases hp
  | succ n ih =>
    intro p hp
    have key : ∀ (o : Option Nat) (f : Nat → List (Ctx × Nat × Nat × Bool)),
        (∀ q ∈ x.bypassAt n, q.2.2.1 < n) →
        (∀ u q, q ∈ f u → q.2.2.1 < n + 1) → ∀ q ∈ o.elim (x.bypassAt n) f, q.2.2.1 < n + 1 := by
      intro o f hL hf q hq
      cases o with
      | none => exact Nat.lt_succ_of_lt (hL q hq)
      | some u => exact hf u q hq
    change p ∈ x.bypassStep n (x.bypassAt n) at hp
    unfold Execution.bypassStep at hp
    split at hp
    · split at hp
      · rcases List.mem_cons.mp hp with rfl | hq
        · exact Nat.lt_succ_self n
        · exact Nat.lt_succ_of_lt (ih p hq)
      · exact Nat.lt_succ_of_lt (ih p hp)
    · split at hp
      · exact Nat.lt_succ_of_lt (ih p hp)
      · rcases List.mem_append.mp hp with hq | hq
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
          exact Nat.lt_succ_self n
        · exact Nat.lt_succ_of_lt (ih p hq)
    · split at hp
      · exact Nat.lt_succ_of_lt (ih p hp)
      · rcases List.mem_append.mp hp with hq | hq
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
          exact Nat.lt_succ_self n
        · exact Nat.lt_succ_of_lt (ih p hq)
    · rcases List.mem_append.mp hp with hq | hq
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
        exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt (ih p hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split
      · exact Nat.lt_succ_of_lt (ih q hq)
      · exact Nat.lt_succ_of_lt (ih q hq)
    · exact key _ _ (fun q hq => ih q hq) (fun u q hq => by
        cases hu : x.event u with
        | none =>
          simp only [hu] at hq
          exact Nat.lt_succ_of_lt (ih q hq)
        | some e2 =>
          cases e2 with
          | devWrite h e =>
            simp only [hu] at hq
            rcases List.mem_cons.mp hq with rfl | hq
            · exact Nat.lt_succ_self n
            · exact Nat.lt_succ_of_lt (ih q hq)
          | _ =>
            simp only [hu] at hq
            exact Nat.lt_succ_of_lt (ih q hq)) p hp
    · exact Nat.lt_succ_of_lt (ih p hp)

 /-- A's entry for an update made at step `j`, as B reads it: the value is the word at `j`. -/
abbrev entryOf (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (p : Ctx × Nat × Nat × Bool) :
    Ctx × Loc × Nat × Bool :=
  (p.1, p.2.1, ((State.empty dom dR).after (run.take p.2.2.1)).word p.2.1, p.2.2.2)

/-- The pending device write a word's newest entry names came from the device write at its index,
with the step's context as the entry's context, and no later device write of the word stands in the
reading: the entry survives to the point in question, so every later write of the word is either
still pending ahead of it (contradicting that it is the find result) or was drained together with it. -/
theorem pending_find_reading {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ n, n ≤ run.length → ∀ (l : Loc) (c : Ctx) (v0 : Cap) (E : Event),
      (((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l)) = some (c, v0, E) →
      E.loc = l →
      ∃ w h e, (readX dom dR run).event w = some (.devWrite h e) ∧ e.ctx = c ∧
        e.kind.writes = true ∧ e.loc = l ∧ e.value = E.value ∧ w < n ∧
        (∀ w' h' e', w < w' → w' < n → (readX dom dR run).event w' = some (.devWrite h' e') →
          e'.loc = l → e'.kind.writes = true → False) ∧
        (∀ k, w < k → k < n → (readX dom dR run).event k ≠ some (.drainDev l)) ∧
        (∀ k, w < k → k < n → (readX dom dR run).event k ≠ some .crash) ∧
        ∀ k, w < k → k < n → ∀ d, (readX dom dR run).event k ≠ some (.resetDev d) := by
  intro n
  induction n with
  | zero => intro _ l c v0 E hf _; cases hf
  | succ n ih =>
    intro hn l c v0 E hf hlE
    have hnl : n < run.length := by omega
    have hf2 := allSteps_at hR.guar.faithful hnl
    have hms2 := allSteps_at hR.guar.memorySafe hnl
    have hev := readX_at (dR := dR) (dom := dom) hnl rfl
    rw [after_succ _ run hnl] at hf
    revert hf hf2 hms2 hev
    generalize run[n] = st
    intro hf hf2 hms2 hev
    cases st with
    | devWrite c0 via ev =>
      by_cases hl : ev.loc = l
      · have hf1 : ((c0, via, ev) ::
            ((State.empty dom dR).after (run.take n)).devPending).find? (fun p => p.2.2.loc = l) =
            some (c0, via, ev) := by
          rw [List.find?_cons, decide_eq_true hl]
        change ((c0, via, ev) ::
          ((State.empty dom dR).after (run.take n)).devPending).find? (fun p => p.2.2.loc = l) =
          some (c, v0, E) at hf
        rw [hf1] at hf
        cases hf
        refine ⟨n, toHandle v0, E, hev, hf2.1, ?_, hl, rfl, Nat.lt_succ_self n, ?_, ?_, ?_, ?_⟩
        · have hk : E.kind = .write := hms2.1
          simp only [hk, AccessKind.writes]
        · intro w' h' e' hw1 hw2 _ _ _
          omega
        · intro k hk1 hk2 _
          omega
        · intro k hk1 hk2 _
          omega
        · intro k hk1 hk2 d _
          omega
      · have hf' : ((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l) =
            some (c, v0, E) := by
          change ((c0, via, ev) ::
            ((State.empty dom dR).after (run.take n)).devPending).find? (fun p => p.2.2.loc = l) =
            some (c, v0, E) at hf
          rw [List.find?_cons, decide_eq_false hl] at hf
          exact hf
        obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset⟩ :=
          ih (by omega) l c v0 E hf' hlE
        refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_⟩
        · intro w' h' e' hw1 hw2 hev' hloc' hwr'
          by_cases hw'n : w' < n
          · exact hmax w' h' e' hw1 hw'n hev' hloc' hwr'
          · have hw'eq : w' = n := by omega
            subst hw'eq
            rw [hev] at hev'
            cases hev'
            exact hl hloc'
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < n
          · exact hdrain k hk1 hkn hkEv
          · have hkeq : k = n := by omega
            subst hkeq
            rw [hev] at hkEv
            cases hkEv
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < n
          · exact hcrash k hk1 hkn hkEv
          · have hkeq : k = n := by omega
            subst hkeq
            rw [hev] at hkEv
            cases hkEv
        · intro k hk1 hk2 d hkEv
          by_cases hkn : k < n
          · exact hreset k hk1 hkn d hkEv
          · have hkeq : k = n := by omega
            subst hkeq
            rw [hev] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
    | drainDev l0 =>
      by_cases hl : l0 = l
      · obtain rfl : l = l0 := hl.symm
        exfalso
        change (((State.empty dom dR).after (run.take n)).devPending.filter
          (fun p => p.2.2.loc ≠ l)).find? (fun p => p.2.2.loc = l) = some (c, v0, E) at hf
        have hmem : (c, v0, E) ∈ (((State.empty dom dR).after (run.take n)).devPending.filter
            (fun p => p.2.2.loc ≠ l)) :=
          List.mem_of_find?_eq_some hf
        rw [List.mem_filter] at hmem
        exact (decide_eq_true_iff.mp hmem.2) (decide_eq_true_iff.mp (List.find?_some (p := fun p : Ctx × Cap × Event => decide (p.2.2.loc = l)) hf))
      · have hfind : ∀ P : List (Ctx × Cap × Event),
            (P.filter (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) =
            P.find? (fun p => p.2.2.loc = l) := by
          intro P
          induction P with
          | nil => rfl
          | cons x xs ihx =>
            by_cases hx : x.2.2.loc = l
            · by_cases hx0 : x.2.2.loc = l0
              · exact (hl (hx0.symm.trans hx)).elim
              · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons,
                  decide_eq_true hx]
            · by_cases hx0 : x.2.2.loc = l0
              · rw [List.filter_cons, decide_eq_false (p := x.2.2.loc ≠ l0) (fun h => h hx0),
                  if_neg Bool.false_ne_true, List.find?_cons, decide_eq_false hx, ihx]
              · rw [List.filter_cons, decide_eq_true hx0, if_pos rfl, List.find?_cons, List.find?_cons,
                  decide_eq_false hx, ihx]
        have hf' : ((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l) =
            some (c, v0, E) := by
          change (((State.empty dom dR).after (run.take n)).devPending.filter
            (fun p => p.2.2.loc ≠ l0)).find? (fun p => p.2.2.loc = l) = some (c, v0, E) at hf
          rw [hfind] at hf
          exact hf
        obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset⟩ :=
          ih (by omega) l c v0 E hf' hlE
        refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_⟩
        · intro w' h' e' hw1 hw2 hev' hloc' hwr'
          by_cases hw'n : w' < n
          · exact hmax w' h' e' hw1 hw'n hev' hloc' hwr'
          · have hw'eq : w' = n := by omega
            subst hw'eq
            rw [hev] at hev'
            simp only [readStep] at hev'
            cases hev'
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < n
          · exact hdrain k hk1 hkn hkEv
          · have hkeq : k = n := by omega
            subst hkeq
            rw [hev] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
            exact hl rfl
        · intro k hk1 hk2 hkEv
          by_cases hkn : k < n
          · exact hcrash k hk1 hkn hkEv
          · have hkeq : k = n := by omega
            subst hkeq
            rw [hev] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
        · intro k hk1 hk2 d hkEv
          by_cases hkn : k < n
          · exact hreset k hk1 hkn d hkEv
          · have hkeq : k = n := by omega
            subst hkeq
            rw [hev] at hkEv
            simp only [readStep] at hkEv
            cases hkEv
    | crash =>
      change (([] : List (Ctx × Cap × Event)).find? (fun p => p.2.2.loc = l)) = some (c, v0, E) at hf
      cases hf
    | resetDev d =>
      change (([] : List (Ctx × Cap × Event)).find? (fun p => p.2.2.loc = l)) = some (c, v0, E) at hf
      cases hf
    | _ =>
      obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset⟩ :=
        ih (by omega) l c v0 E hf hlE
      refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_⟩
      · intro w' h' e' hw1 hw2 hev' hloc' hwr'
        by_cases hw'n : w' < n
        · exact hmax w' h' e' hw1 hw'n hev' hloc' hwr'
        · have hw'eq : w' = n := by omega
          subst hw'eq
          rw [hev] at hev'
          simp only [readStep] at hev'
          cases hev'
      · intro k hk1 hk2 hkEv
        by_cases hkn : k < n
        · exact hdrain k hk1 hkn hkEv
        · have hkeq : k = n := by omega
          subst hkeq
          rw [hev] at hkEv
          simp only [readStep] at hkEv
          cases hkEv
      · intro k hk1 hk2 hkEv
        by_cases hkn : k < n
        · exact hcrash k hk1 hkn hkEv
        · have hkeq : k = n := by omega
          subst hkeq
          rw [hev] at hkEv
          simp only [readStep] at hkEv
          cases hkEv
      · intro k hk1 hk2 d hkEv
        by_cases hkn : k < n
        · exact hreset k hk1 hkn d hkEv
        · have hkeq : k = n := by omega
          subst hkeq
          rw [hev] at hkEv
          simp only [readStep] at hkEv
          cases hkEv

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
                | crashWarm => exact absurd hevj (hnocr.2 j hjw hjn _)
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
