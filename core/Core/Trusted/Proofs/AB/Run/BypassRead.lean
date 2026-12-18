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
    · rcases List.mem_append.mp hp with hq | hq
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hq
        exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt (ih p hq)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      split
      · exact Nat.lt_succ_of_lt (ih q hq)
      · exact Nat.lt_succ_of_lt (ih q hq)
    · split at hp
      · exact Nat.lt_succ_of_lt (ih p hp)
      · split at hp
        · rcases List.mem_cons.mp hp with rfl | hq
          · exact Nat.lt_succ_self n
          · exact Nat.lt_succ_of_lt (ih p hq)
        · exact Nat.lt_succ_of_lt (ih p hp)
    · exact Nat.lt_succ_of_lt (ih p hp)

 /-- A's entry for an update made at step `j`, as B reads it: the value is the word at `j`. -/
abbrev entryOf (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (p : Ctx × Nat × Nat × Bool) :
    Ctx × Loc × Nat × Bool :=
  (p.1, p.2.1, ((State.empty dom dR).after (run.take p.2.2.1)).word p.2.1, p.2.2.2)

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
    obtain ⟨hvis, _⟩ := vis_run (dR := dR) dom run hR.guar.memorySafe n (by omega)
    have hup : (readX dom dR run).upTo (n + 1) =
        readRun (State.empty dom dR) [] (run.take n) ++
          [readStep ((State.empty dom dR).after (run.take n)) (readRun (State.empty dom dR) [] (run.take n)) run[n]] := by
      rw [upTo_readX dom run hn, take_succ_get hnl, readRun_snoc]
    have hlen := readRun_take_length (State.empty dom dR) run (Nat.le_of_lt hnl)
    rw [after_succ _ run hnl]
    show _ = ((readX dom dR run).bypassStep n ((readX dom dR run).bypassAt n)).map (entryOf dom dR run)
    unfold Execution.bypassStep
    rw [hev]
    revert hf hms hup
    generalize run[n] = st
    intro hf hms hup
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
          (empty_after_durRegion dom dR (run.take n)).symm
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
    | erase c via =>
      have hsz : (cellSizeIn ((readX dom dR run).upTo n) (toHandle via)).getD 0 =
          capSize ((State.empty dom dR).after (run.take n)) via := by
        rw [upTo_readX dom run (Nat.le_of_lt hnl), cellSize_usable dom run (Nat.le_of_lt hnl) hms.1]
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
