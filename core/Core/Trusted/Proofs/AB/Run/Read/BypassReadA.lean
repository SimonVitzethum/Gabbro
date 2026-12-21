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
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self n
      · exact Nat.lt_succ_of_lt (ih p hp)
    · exact Nat.lt_succ_of_lt (ih p hp)

 /-- A's entry for an update made at step `j`, as B reads it: the value is the word at `j`. -/
abbrev entryOf (dom : Ctx → Domain) (dR : Option (Nat × Nat)) (run : Run) (p : Ctx × Nat × Nat × Bool) :
    Ctx × Loc × Nat × Bool :=
  (p.1, p.2.1, ((State.empty dom dR).after (run.take p.2.2.1)).word p.2.1, p.2.2.2)

theorem devPending_ctx_take {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) :
    ∀ n, n ≤ run.length → ∀ entry ∈ ((State.empty dom dR).after (run.take n)).devPending,
      entry.2.2.ctx = entry.1 := by
  intro n
  induction n with
  | zero =>
    intro _ entry hmem
    cases hmem
  | succ n ih =>
    intro hn entry hmem
    have hnl : n < run.length := by omega
    have hf2 := allSteps_at (hR.guar.faithful hR.coh) hnl
    rw [after_succ _ run hnl] at hmem
    revert hf2 hmem
    generalize run[n] = st
    intro hmem hf2
    cases st with
    | devWrite c0 via ev =>
      simp only [Step.apply, List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · exact hf2.1
      · exact ih (by omega) entry hmem
    | drainDev l0 =>
      simp only [Step.apply, List.mem_filter] at hmem
      exact ih (by omega) entry hmem.1
    | drainDevTo c0 via ev v =>
      simp only [Step.apply, List.mem_filter] at hmem
      exact ih (by omega) entry hmem.1
    | crash =>
      simp only [Step.apply] at hmem
      cases hmem
    | crashWarm => exact ih (by omega) entry hmem
    | resetDev d =>
      simp only [Step.apply] at hmem
      cases hmem
    | _ => exact ih (by omega) entry hmem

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
          e'.kind.writes = true → e'.loc ≠ l ∨
            ∃ k, w' < k ∧ k < n ∧ ((readX dom dR run).event k = some (.drainDev l) ∨
              (readX dom dR run).event k = some .crash ∨
              (∃ d, (readX dom dR run).event k = some (.resetDev d)) ∨
              ∃ v, (readX dom dR run).event k = some (.drainDevTo h' e' v))) ∧
        (∀ k, w < k → k < n → (readX dom dR run).event k ≠ some (.drainDev l)) ∧
        (∀ k, w < k → k < n → (readX dom dR run).event k ≠ some .crash) ∧
        (∀ k, w < k → k < n → ∀ d, (readX dom dR run).event k ≠ some (.resetDev d)) ∧
        ∀ k, w < k → k < n → ∀ h' e' v, (readX dom dR run).event k ≠ some (.drainDevTo h' e' v) ∨
          ¬(h' = h ∧ e' = e) := by
  intro n
  induction n with
  | zero => intro _ l c v0 E hf _; cases hf
  | succ n ih =>
    intro hn l c v0 E hf hlE
    have hnl : n < run.length := by omega
    have hf2 := allSteps_at (hR.guar.faithful hR.coh) hnl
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
        refine ⟨n, toHandle v0, E, hev, hf2.1, ?_, hl, rfl, Nat.lt_succ_self n, ?_, ?_, ?_, ?_, ?_⟩
        · have hk : E.kind = .write := hms2.1
          simp only [hk, AccessKind.writes]
        · intro w' h' e' hw1 hw2 _ _
          omega
        · intro k hk1 hk2 _
          omega
        · intro k hk1 hk2 _
          omega
        · intro k hk1 hk2 d _
          omega
        · intro k hk1 hk2 _ _ _
          omega
      · have hf' : ((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l) =
            some (c, v0, E) := by
          change ((c0, via, ev) ::
            ((State.empty dom dR).after (run.take n)).devPending).find? (fun p => p.2.2.loc = l) =
            some (c, v0, E) at hf
          rw [List.find?_cons, decide_eq_false hl] at hf
          exact hf
        obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset, hnodTo⟩ :=
          ih (by omega) l c v0 E hf' hlE
        refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_, ?_⟩
        · intro w' h' e' hw1 hw2 hev' hwr'
          by_cases hw'n : w' < n
          · rcases hmax w' h' e' hw1 hw'n hev' hwr' with hh | ⟨k, hk1, hk2, hk3⟩
            · exact Or.inl hh
            · refine Or.inr ⟨k, hk1, by omega, ?_⟩
              rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
              · exact Or.inl hd
              · exact Or.inr (Or.inl hc)
              · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨v', hd⟩))
          · have hw'eq : w' = n := by omega
            subst hw'eq
            rw [hev] at hev'
            cases hev'
            exact Or.inl hl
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
        · intro k hk1 hk2 h' e' v'
          by_cases hkn : k < n
          · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
            · exact Or.inl hh
            · exact Or.inr hh
          · have hkeq : k = n := by omega
            subst hkeq
            refine Or.inl (fun hh => ?_)
            rw [hev] at hh
            simp only [readStep] at hh
            cases hh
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
        obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset, hnodTo⟩ :=
          ih (by omega) l c v0 E hf' hlE
        refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_, ?_⟩
        · intro w' h' e' hw1 hw2 hev' hwr'
          by_cases hw'n : w' < n
          · rcases hmax w' h' e' hw1 hw'n hev' hwr' with hh | ⟨k, hk1, hk2, hk3⟩
            · exact Or.inl hh
            · refine Or.inr ⟨k, hk1, by omega, ?_⟩
              rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
              · exact Or.inl hd
              · exact Or.inr (Or.inl hc)
              · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨v', hd⟩))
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
        · intro k hk1 hk2 h' e' v'
          by_cases hkn : k < n
          · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
            · exact Or.inl hh
            · exact Or.inr hh
          · have hkeq : k = n := by omega
            subst hkeq
            refine Or.inl (fun hh => ?_)
            rw [hev] at hh
            simp only [readStep] at hh
            cases hh
    | drainDevTo c1 via1 ev0 val0 =>
      by_cases hl : l = ev0.loc
      · obtain rfl : l = ev0.loc := hl
        change (((State.empty dom dR).after (run.take n)).devPending.filter
          (fun p => !(decide (p.2.1 = via1) && p.2.2.same ev0))).find?
          (fun p => decide (p.2.2.loc = ev0.loc)) = some (c, v0, E) at hf
        have hmem : (c, v0, E) ∈ ((State.empty dom dR).after (run.take n)).devPending :=
          (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
        have hctx : E.ctx = c := devPending_ctx_take hR n (by omega) (c, v0, E) hmem
        obtain ⟨hvis, -, -⟩ := vis_run dom run hR.guar.memorySafe
          (fun snap => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
          (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) n ((by omega))
        have hfilter : ((State.empty dom dR).after (run.take n)).devPending.filter
              (fun p => !(decide (p.2.1 = via1) && p.2.2.same ev0)) =
            ((State.empty dom dR).after (run.take n)).devPending.filter
              (fun p => !(decide (toHandle via1 = toHandle p.2.1) && ev0.same p.2.2)) := by
          apply List.filter_congr
          intro p _
          by_cases h1 : p.2.1 = via1
          · have h2 : toHandle via1 = toHandle p.2.1 := by rw [h1]
            simp only [decide_eq_true h1, decide_eq_true h2, Event.same_comm]
          · have h2 : toHandle via1 ≠ toHandle p.2.1 := fun hh => h1 (by
              have hcc := congrArg capOfHandle hh
              simpa only [capOfHandle_toHandle] using hcc.symm)
            simp only [decide_eq_false h1, decide_eq_false h2, Bool.false_and, Bool.not_false]
        have hmap : ((Step.apply ((State.empty dom dR).after (run.take n))
            (.drainDevTo c1 via1 ev0 val0)).devPending.map (fun p => (p.2.1, p.2.2))) =
            queueOf ((readRun (State.empty dom dR) [] (run.take n)) ++
              [Ev.drainDevTo (toHandle via1) ev0 val0]) := by
          show ((((State.empty dom dR).after (run.take n)).devPending.filter
              (fun p => !(decide (p.2.1 = via1) && p.2.2.same ev0))).map
              (fun p => (p.2.1, p.2.2))) = _
          rw [hfilter]
          show (((State.empty dom dR).after (run.take n)).devPending.filter
              ((fun q => !(decide (toHandle via1 = toHandle q.1) && ev0.same q.2)) ∘
                (fun p => (p.2.1, p.2.2)))).map (fun p => (p.2.1, p.2.2)) = _
          rw [← List.filter_map, hvis.queue, queueOf_snoc_drainDevTo]
        have hfindQ : (queueOf ((readRun (State.empty dom dR) [] (run.take n)) ++
            [Ev.drainDevTo (toHandle via1) ev0 val0])).find? (fun q : Cap × Event => q.2.loc = ev0.loc) =
            some (v0, E) := by
          rw [← hmap, List.find?_map]
          show ((((State.empty dom dR).after (run.take n)).devPending.filter
              (fun p => !(decide (p.2.1 = via1) && p.2.2.same ev0))).find?
            (fun p => decide (p.2.2.loc = ev0.loc))).map (fun p => (p.2.1, p.2.2)) = some (v0, E)
          rw [hf]
          rfl
        obtain ⟨w, hevS, hw2, hnc, hcl⟩ := segment_find_of_queueOf hfindQ
        have happlen : ((readRun (State.empty dom dR) [] (run.take n)) ++
            [Ev.drainDevTo (toHandle via1) ev0 val0]).length = n + 1 := by
          rw [List.length_append, List.length_singleton, readRun_take_length _ _ (k := n) (by omega)]
        have hwlt' : w < n := by
          by_contra hge
          have hweq : w = n := by
            have h1 := (List.getElem?_eq_some_iff.mp hevS).1
            rw [happlen] at h1
            omega
          rw [hweq] at hevS
          have hlen2 := get_snoc_eq (readRun (State.empty dom dR) [] (run.take n))
            (Ev.drainDevTo (toHandle via1) ev0 val0)
          rw [readRun_take_length _ _ (k := n) (by omega)] at hlen2
          rw [hlen2] at hevS
          cases hevS
        have hevK : ∀ k, k < n + 1 → ((readRun (State.empty dom dR) [] (run.take n)) ++
            [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = (readX dom dR run).event k := by
          intro k hk
          by_cases hkn : k < n
          · rw [get_snoc_lt (by rw [readRun_take_length _ _ (k := n) (by omega)]; exact hkn)]
            exact (prefix_get (j := n) (by omega) k
              (by rw [readRun_take_length _ _ (k := n) (by omega)]; exact hkn)).symm
          · have hkeq : k = n := by omega
            rw [hkeq]
            have hlen2 := get_snoc_eq (readRun (State.empty dom dR) [] (run.take n))
              (Ev.drainDevTo (toHandle via1) ev0 val0)
            rw [readRun_take_length _ _ (k := n) (by omega)] at hlen2
            rw [hlen2, hev]
            simp only [readStep]
        refine ⟨w, toHandle v0, E, ?_, hctx, hw2, hlE, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hevK w (by omega)]
          exact hevS
        · intro w' h' e' hw1 hw2 hev' hwr'
          by_cases hloc' : e'.loc = ev0.loc
          · have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++
                [Ev.drainDevTo (toHandle via1) ev0 val0])[w']? = some (.devWrite h' e') := by
              rw [hevK w' hw2]
              exact hev'
            obtain ⟨k, hk1, hk2, hkc⟩ := hcl w' h' e' hw1 (by rw [happlen]; exact hw2) hevApp hwr' hloc'
            refine Or.inr ⟨k, hk1, by rwa [happlen] at hk2, ?_⟩
            have hevK2 := hevK k (by rwa [happlen] at hk2)
            unfold consumesEntryAt at hkc
            rw [hevK2] at hkc
            cases hevK3 : (readX dom dR run).event k with
            | none => rw [hevK3] at hkc; cases hkc
            | some x =>
              cases x with
              | drainDev l'' =>
                rw [hevK3] at hkc
                exact Or.inl (by congr 1; congr 1; exact (decide_eq_true_iff.mp hkc).trans hloc')
              | crash =>
                rw [hevK3] at hkc
                exact Or.inr (Or.inl rfl)
              | resetDev d =>
                rw [hevK3] at hkc
                exact Or.inr (Or.inr (Or.inl ⟨d, rfl⟩))
              | drainDevTo h'' e'' v =>
                rw [hevK3] at hkc
                rw [Bool.and_eq_true] at hkc
                exact Or.inr (Or.inr (Or.inr ⟨v, by
                  rw [decide_eq_true_iff.mp hkc.1, Event.same_eq hkc.2]⟩))
              | _ => rw [hevK3] at hkc; cases hkc
          · exact Or.inl hloc'
        · intro k hk1 hk2 hkEv
          have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
          have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++
              [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some (.drainDev ev0.loc) := by
            rw [hevK k hk2]
            exact hkEv
          unfold consumesEntryAt at hncK
          simp only [hevApp, hlE, eq_self_iff_true, decide_true, reduceCtorEq] at hncK
        · intro k hk1 hk2 hkEv
          have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
          have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++
              [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some Ev.crash := by
            rw [hevK k hk2]
            exact hkEv
          unfold consumesEntryAt at hncK
          rw [hevApp] at hncK
          cases hncK
        · intro k hk1 hk2 d hkEv
          have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
          have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++
              [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some (.resetDev d) := by
            rw [hevK k hk2]
            exact hkEv
          unfold consumesEntryAt at hncK
          rw [hevApp] at hncK
          cases hncK
        · intro k hk1 hk2 h' e' v'
          by_cases hh : h' = toHandle v0 ∧ e' = E
          · exact Or.inl (fun hkEv => by
              have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
              have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++
                  [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some (.drainDevTo h' e' v') := by
                rw [hevK k hk2]
                exact hkEv
              unfold consumesEntryAt at hncK
              rw [hevApp] at hncK
              simp only [hh.2, decide_eq_true hh.1, Event.same_self, Bool.true_and] at hncK
              cases hncK)
          · exact Or.inr hh
      · have hfind : ∀ P : List (Ctx × Cap × Event),
            (P.filter (fun p => !(decide (p.2.1 = via1) && p.2.2.same ev0))).find? (fun p => p.2.2.loc = l) =
            P.find? (fun p => p.2.2.loc = l) := by
          intro P
          induction P with
          | nil => rfl
          | cons x xs ihx =>
            by_cases hx : x.2.2.loc = l
            · by_cases hx0 : x.2.1 = via1 ∧ x.2.2.same ev0 = true
              · exact (hl (hx.symm.trans (congrArg Event.loc (Event.same_eq hx0.2)))).elim
              · have hpred : (!(decide (x.2.1 = via1) && x.2.2.same ev0)) = true := by
                  by_cases h1 : x.2.1 = via1
                  · cases hsame : x.2.2.same ev0 with
                    | false => simp only [hsame, Bool.and_false, Bool.not_false]
                    | true => exact absurd hsame (fun hh => hx0 ⟨h1, hh⟩)
                  · simp only [decide_eq_false h1, Bool.false_and, Bool.not_false]
                rw [List.filter_cons, hpred, if_pos rfl, List.find?_cons, List.find?_cons,
                  decide_eq_true hx]
            · by_cases hx0 : x.2.1 = via1 ∧ x.2.2.same ev0 = true
              · have hpred : (!(decide (x.2.1 = via1) && x.2.2.same ev0)) = false := by
                  rw [decide_eq_true hx0.1, hx0.2]
                  simp only [Bool.and_true, Bool.not_true]
                rw [List.filter_cons, hpred, if_neg Bool.false_ne_true, List.find?_cons, decide_eq_false hx, ihx]
              · have hpred : (!(decide (x.2.1 = via1) && x.2.2.same ev0)) = true := by
                  by_cases h1 : x.2.1 = via1
                  · cases hsame : x.2.2.same ev0 with
                    | false => simp only [hsame, Bool.and_false, Bool.not_false]
                    | true => exact absurd hsame (fun hh => hx0 ⟨h1, hh⟩)
                  · simp only [decide_eq_false h1, Bool.false_and, Bool.not_false]
                rw [List.filter_cons, hpred, if_pos rfl, List.find?_cons, List.find?_cons,
                  decide_eq_false hx, ihx]
        have hf' : ((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l) =
            some (c, v0, E) := by
          change (((State.empty dom dR).after (run.take n)).devPending.filter
            (fun p => !(decide (p.2.1 = via1) && p.2.2.same ev0))).find? (fun p => p.2.2.loc = l) = some (c, v0, E) at hf
          rw [hfind] at hf
          exact hf
        obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset, hnodTo⟩ :=
          ih (by omega) l c v0 E hf' hlE
        refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_, ?_⟩
        · intro w' h' e' hw1 hw2 hev' hwr'
          by_cases hw'n : w' < n
          · rcases hmax w' h' e' hw1 hw'n hev' hwr' with hh | ⟨k, hk1, hk2, hk3⟩
            · exact Or.inl hh
            · refine Or.inr ⟨k, hk1, by omega, ?_⟩
              rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
              · exact Or.inl hd
              · exact Or.inr (Or.inl hc)
              · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨v', hd⟩))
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
        · intro k hk1 hk2 h' e' v'
          by_cases hkn : k < n
          · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
            · exact Or.inl hh
            · exact Or.inr hh
          · have hkeq : k = n := by omega
            subst hkeq
            by_cases hh2 : h' = hh ∧ e' = e
            · refine Or.inl (fun hEq => ?_)
              rw [hev] at hEq
              simp only [readStep] at hEq
              have hinj := Ev.drainDevTo.inj (Option.some.inj hEq)
              have h2 : ev0 = e' := hinj.2.1
              rw [hh2.2] at h2
              exact hl ((congrArg Event.loc h2).trans hloc).symm
            · exact Or.inr hh2
    | crash =>
      change (([] : List (Ctx × Cap × Event)).find? (fun p => p.2.2.loc = l)) = some (c, v0, E) at hf
      cases hf
    | resetDev d =>
      change (([] : List (Ctx × Cap × Event)).find? (fun p => p.2.2.loc = l)) = some (c, v0, E) at hf
      cases hf
    | _ =>
      obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset, hnodTo⟩ :=
        ih (by omega) l c v0 E hf hlE
      refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_, ?_⟩
      · intro w' h' e' hw1 hw2 hev' hwr'
        by_cases hw'n : w' < n
        · rcases hmax w' h' e' hw1 hw'n hev' hwr' with hh | ⟨k, hk1, hk2, hk3⟩
          · exact Or.inl hh
          · refine Or.inr ⟨k, hk1, by omega, ?_⟩
            rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd⟩
            · exact Or.inl hd
            · exact Or.inr (Or.inl hc)
            · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨v', hd⟩))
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

      · intro k hk1 hk2 h' e' v'
        by_cases hkn : k < n
        · rcases hnodTo k hk1 hkn h' e' v' with hh | hh
          · exact Or.inl hh
          · exact Or.inr hh
        · have hkeq : k = n := by omega
          subst hkeq
          refine Or.inl (fun hh => ?_)
          rw [hev] at hh
          simp only [readStep] at hh
          cases hh
end Gabbro.Core.AB
