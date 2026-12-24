module

public import Core.Trusted.Proofs.AB.Run.Time
public import Core.Trusted.Proofs.AB.Sim.EmitT
public import Core.Trusted.Proofs.AB.Sim.Silent
public import Core.Trusted.Proofs.AB.Read.Held
public import Core.Trusted.Proofs.AB.Runtime.Seen
public import Core.Trusted.Proofs.AB.Inv.VisRun
public import Core.Trusted.Proofs.AB.Runtime.Cover

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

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
      simp only [Step.apply] at hmem
      exact ih (by omega) entry (List.mem_reverse.mp (List.mem_of_mem_eraseP (List.mem_reverse.mp hmem)))
    | crash =>
      simp only [Step.apply] at hmem
      cases hmem
    | crashWarm => exact ih (by omega) entry hmem
    | resetDev d =>
      simp only [Step.apply] at hmem
      cases hmem
    | _ => exact ih (by omega) entry hmem


/-- The landed-drain step case of `pending_find_reading`: the entry the word's find names at
    `n + 1` after a landed drain step came from a pending device write before it, undrained
    between. -/
theorem pending_find_reading_drainDevTo {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {n : Nat} (hn : n + 1 ≤ run.length)
    (ih : n ≤ run.length → ∀ (l : Loc) (c : Ctx) (v0 : Cap) (E : Event),
      (((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l)) = some (c, v0, E) →
      E.loc = l →
      ∃ w h e, (readX dom dR ua run).event w = some (.devWrite h e) ∧ e.ctx = c ∧
        e.kind.writes = true ∧ e.loc = l ∧ e.value = E.value ∧ w < n ∧
        (∀ w' h' e', w < w' → w' < n → (readX dom dR ua run).event w' = some (.devWrite h' e') →
          e'.kind.writes = true → e'.loc ≠ l ∨
            ∃ k, w' < k ∧ k < n ∧ ((readX dom dR ua run).event k = some (.drainDev l) ∨
              (readX dom dR ua run).event k = some .crash ∨
              (∃ d, (readX dom dR ua run).event k = some (.resetDev d)) ∨
              ∃ v, (readX dom dR ua run).event k = some (.drainDevTo h' e' v) ∧
                identAlive (readX dom dR ua run).event l h' e' w' (k + 1) = false)) ∧
        (∀ k, w < k → k < n → (readX dom dR ua run).event k ≠ some (.drainDev l)) ∧
        (∀ k, w < k → k < n → (readX dom dR ua run).event k ≠ some .crash) ∧
        (∀ k, w < k → k < n → ∀ d, (readX dom dR ua run).event k ≠ some (.resetDev d)) ∧
        ∀ k, w < k → k < n → ∀ h' e' v, (readX dom dR ua run).event k ≠ some (.drainDevTo h' e' v) ∨
          ¬(h' = h ∧ e' = e) ∨ identAlive (readX dom dR ua run).event l h e w (k + 1) = true)
    {c1 : Ctx} {via1 : Cap} {ev0 : Event} {val0 : Nat}
    (hev : (readX dom dR ua run).event n = some (readStep ((State.empty dom dR).after (run.take n))
      (readRun (State.empty dom dR) [] (run.take n)) (.drainDevTo c1 via1 ev0 val0)))
    {l : Loc} {c : Ctx} {v0 : Cap} {E : Event}
    (hf : (Step.apply ((State.empty dom dR).after (run.take n))
      (.drainDevTo c1 via1 ev0 val0)).devPending.find? (fun p => p.2.2.loc = l) = some (c, v0, E))
    (hlE : E.loc = l) :
    ∃ w h e, (readX dom dR ua run).event w = some (.devWrite h e) ∧ e.ctx = c ∧
      e.kind.writes = true ∧ e.loc = l ∧ e.value = E.value ∧ w < n + 1 ∧
      (∀ w' h' e', w < w' → w' < n + 1 → (readX dom dR ua run).event w' = some (.devWrite h' e') →
        e'.kind.writes = true → e'.loc ≠ l ∨
          ∃ k, w' < k ∧ k < n + 1 ∧ ((readX dom dR ua run).event k = some (.drainDev l) ∨
            (readX dom dR ua run).event k = some .crash ∨
            (∃ d, (readX dom dR ua run).event k = some (.resetDev d)) ∨
            ∃ v, (readX dom dR ua run).event k = some (.drainDevTo h' e' v) ∧
              identAlive (readX dom dR ua run).event l h' e' w' (k + 1) = false)) ∧
      (∀ k, w < k → k < n + 1 → (readX dom dR ua run).event k ≠ some (.drainDev l)) ∧
      (∀ k, w < k → k < n + 1 → (readX dom dR ua run).event k ≠ some .crash) ∧
      (∀ k, w < k → k < n + 1 → ∀ d, (readX dom dR ua run).event k ≠ some (.resetDev d)) ∧
      ∀ k, w < k → k < n + 1 → ∀ h' e' v, (readX dom dR ua run).event k ≠ some (.drainDevTo h' e' v) ∨
        ¬(h' = h ∧ e' = e) ∨ identAlive (readX dom dR ua run).event l h e w (k + 1) = true := by
  by_cases hl : l = ev0.loc
  · obtain rfl : l = ev0.loc := hl
    change ((((State.empty dom dR).after (run.take n)).devPending.reverse.eraseP
      (fun p => decide (p.2.1 = via1) && p.2.2.same ev0)).reverse).find?
      (fun p => decide (p.2.2.loc = ev0.loc)) = some (c, v0, E) at hf
    have hmem : (c, v0, E) ∈ ((State.empty dom dR).after (run.take n)).devPending :=
      List.mem_reverse.mp (List.mem_of_mem_eraseP (List.mem_reverse.mp (List.mem_of_find?_eq_some hf)))
    have hctx : E.ctx = c := devPending_ctx_take hR n (by omega) (c, v0, E) hmem
    obtain ⟨hvis, -, -⟩ := vis_run dom run hR.guar.memorySafe (hR.guar.faithful hR.coh)
      (fun snap => not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic snap)
      (not_mem_undWrite_of_memorySafe hR.guar.memorySafe) n ((by omega))
    have hmap : (((State.empty dom dR).after (run.take n)).devPending.reverse.eraseP
      (fun p => decide (p.2.1 = via1) && p.2.2.same ev0)).reverse.map (fun p => (p.2.1, p.2.2)) =
      queueOf ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0]) := by
      have hrw : ∀ p : Nat × Cap × Event, (decide (p.2.1 = via1) && p.2.2.same ev0) =
        (fun q : Cap × Event => decide (toHandle via1 = toHandle q.1) && ev0.same q.2) (p.2.1, p.2.2) := by
        intro p
        by_cases h1 : p.2.1 = via1
        · by_cases h2 : ev0 = p.2.2
          · subst h2
            simp only [h1, Event.same_self, show decide (via1 = via1) = true from decide_eq_true rfl,
              show decide (toHandle via1 = toHandle via1) = true from decide_eq_true rfl, Bool.and_true]
          · have hs : p.2.2.same ev0 = false := by
              cases hs : p.2.2.same ev0 with
              | false => rfl
              | true => exact absurd (Event.same_eq hs).symm h2
            have hs2 : ev0.same p.2.2 = false := by
                rw [Event.same_comm]
                exact hs
            simp only [decide_eq_true h1, decide_eq_true (show toHandle via1 = toHandle p.2.1 by rw [h1]), hs, hs2, Bool.true_and, Bool.and_false]
        · have h1' : decide (toHandle via1 = toHandle p.2.1) = false :=
          decide_eq_false (show ¬(toHandle via1 = toHandle p.2.1) from fun hh => h1 (by
            have hcc := congrArg capOfHandle hh
            simp only [capOfHandle_toHandle] at hcc
            exact hcc.symm))
          simp only [decide_eq_false h1, h1', Bool.false_and]
      have hfunext : (fun p : Nat × Cap × Event => decide (p.2.1 = via1) && p.2.2.same ev0) =
        (fun q : Cap × Event => decide (toHandle via1 = toHandle q.1) && ev0.same q.2) ∘ (fun p => (p.2.1, p.2.2)) := funext hrw
      rw [List.map_reverse, hfunext, ← List.eraseP_map, List.map_reverse, hvis.queue]
      exact (queueOf_snoc_drainDevTo).symm
    have hfindQ : (queueOf ((readRun (State.empty dom dR) [] (run.take n)) ++
        [Ev.drainDevTo (toHandle via1) ev0 val0])).find? (fun q : Cap × Event => q.2.loc = ev0.loc) =
        some (v0, E) := by
      rw [← hmap, List.find?_map]
      show ((((State.empty dom dR).after (run.take n)).devPending.reverse.eraseP (fun p => decide (p.2.1 = via1) && p.2.2.same ev0)).reverse.find? (fun p => decide (p.2.2.loc = ev0.loc))).map (fun p => (p.2.1, p.2.2)) = some (v0, E)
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
        [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = (readX dom dR ua run).event k := by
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
      · have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[w']? = some (.devWrite h' e') := by
          rw [hevK w' hw2]
          exact hev'
        obtain ⟨k, hk1, hk2, hkc⟩ := hcl w' h' e' hw1 (by rw [happlen]; exact hw2) hevApp hwr' hloc'
        have haliveF : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) e'.loc h' e' w' (k + 1) = false := by
          cases hb : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) e'.loc h' e' w' (k + 1) with
          | false => rfl
          | true =>
            exfalso
            unfold consumesEntryAt at hkc
            rw [hb] at hkc
            cases hkc
        obtain ⟨j, hj1, hj2, hjc⟩ := exists_killing_event hevApp (by omega) haliveF
        refine Or.inr ⟨j, hj1, by omega, ?_⟩
        have hevKj := hevK j (by omega)
        rcases hjc with hjc | hjc | ⟨d, hjc⟩ | ⟨v, hjc, hjid⟩
        · exact Or.inl (by rw [← hevKj]; rw [hloc'] at hjc; exact hjc)
        · exact Or.inr (Or.inl (by rw [← hevKj]; exact hjc))
        · exact Or.inr (Or.inr (Or.inl ⟨d, by rw [← hevKj]; exact hjc⟩))
        · refine Or.inr (Or.inr (Or.inr ⟨v, by rw [← hevKj]; exact hjc, ?_⟩))
          rw [← hloc']
          unfold identAlive at hjid ⊢
          rw [identState_congr (f := (readX dom dR ua run).event)
            (g := (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?)) (fun j hj => (hevK j (by omega)).symm)]
          exact hjid
      · exact Or.inl hloc'
    · intro k hk1 hk2 hkEv
      have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
      have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some (.drainDev ev0.loc) := by
        rw [hevK k hk2]
        exact hkEv
      have halive : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) = true := by
        cases hb : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) with
        | true => rfl
        | false =>
          exfalso
          unfold consumesEntryAt at hncK
          rw [hb] at hncK
          cases hncK
      unfold identAlive at halive
      rw [identState_succ] at halive
      simp only [identStep, hevApp, hlE, eq_self_iff_true, if_true, Bool.false_eq_true] at halive
    · intro k hk1 hk2 hkEv
      have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
      have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some Ev.crash := by
        rw [hevK k hk2]
        exact hkEv
      have halive : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) = true := by
        cases hb : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) with
        | true => rfl
        | false =>
          exfalso
          unfold consumesEntryAt at hncK
          rw [hb] at hncK
          cases hncK
      unfold identAlive at halive
      rw [identState_succ] at halive
      simp only [identStep, hevApp, Bool.false_eq_true] at halive
    · intro k hk1 hk2 d hkEv
      have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
      have hevApp : ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[k]? = some (.resetDev d) := by
        rw [hevK k hk2]
        exact hkEv
      have halive : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) = true := by
        cases hb : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) with
        | true => rfl
        | false =>
          exfalso
          unfold consumesEntryAt at hncK
          rw [hb] at hncK
          cases hncK
      unfold identAlive at halive
      rw [identState_succ] at halive
      simp only [identStep, hevApp, Bool.false_eq_true] at halive
    · intro k hk1 hk2 h' e' v'
      by_cases hh : h' = toHandle v0 ∧ e' = E
      · refine Or.inr (Or.inr ?_)
        have hncK := hnc k hk1 (by rw [happlen]; exact hk2)
        have halive : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) = true := by
          cases hb : identAlive (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?) E.loc (toHandle v0) E w (k + 1) with
          | true => rfl
          | false =>
            exfalso
            unfold consumesEntryAt at hncK
            rw [hb] at hncK
            cases hncK
        rw [← hlE]
        unfold identAlive at halive ⊢
        rw [identState_congr (f := (readX dom dR ua run).event)
          (g := (fun j_1 => ((readRun (State.empty dom dR) [] (run.take n)) ++ [Ev.drainDevTo (toHandle via1) ev0 val0])[j_1]?)) (fun j hj => (hevK j (by omega)).symm)]
        exact halive
      · exact Or.inr (Or.inl hh)
  · have hfind : ∀ ys : List (Nat × Cap × Event),
      (∀ x ∈ ys, x.2.2.loc = l → (decide (x.2.1 = via1) && x.2.2.same ev0) = false) →
      ((ys.eraseP (fun p => decide (p.2.1 = via1) && p.2.2.same ev0)).reverse).find? (fun p => p.2.2.loc = l) =
      (ys.reverse).find? (fun p => p.2.2.loc = l) := by
      intro ys
      induction ys with
      | nil => intro _; rfl
      | cons a ys ih =>
        intro hall
        have hall' : ∀ x ∈ ys, x.2.2.loc = l → (decide (x.2.1 = via1) && x.2.2.same ev0) = false :=
          fun x hx hloc => hall x (List.mem_cons_of_mem a hx) hloc
        by_cases hNa : (decide (a.2.1 = via1) && a.2.2.same ev0) = true
        · have hPa : decide (a.2.2.loc = l) = false := by
            by_cases hloc : a.2.2.loc = l
            · have hcontra := hall a List.mem_cons_self hloc
              rw [hNa] at hcontra
              cases hcontra
            · exact decide_eq_false hloc
          rw [List.eraseP_cons_of_pos (p := fun p : Nat × Cap × Event => decide (p.2.1 = via1) && p.2.2.same ev0) hNa]
          simp only [List.reverse_cons, List.find?_append, ih hall',
            List.find?_cons, hPa, Bool.false_eq_true, ite_false, List.find?_nil, Option.or_none]
        · have hNneg : ¬(decide (a.2.1 = via1) && a.2.2.same ev0) = true := fun hh => hNa hh
          simp only [List.eraseP_cons_of_neg (p := fun p : Nat × Cap × Event => decide (p.2.1 = via1) && p.2.2.same ev0) hNneg, List.reverse_cons, List.find?_append, ih hall']
    have hf' : ((State.empty dom dR).after (run.take n)).devPending.find? (fun p => p.2.2.loc = l) =
      some (c, v0, E) := by
      change ((((State.empty dom dR).after (run.take n)).devPending.reverse.eraseP (fun p => decide (p.2.1 = via1) && p.2.2.same ev0)).reverse).find?
        (fun p => p.2.2.loc = l) = some (c, v0, E) at hf
      have hcond : ∀ x ∈ ((State.empty dom dR).after (run.take n)).devPending.reverse,
        x.2.2.loc = l → (decide (x.2.1 = via1) && x.2.2.same ev0) = false := by
        intro x hx hloc
        by_cases h1 : x.2.1 = via1
        · by_cases h2 : x.2.2.same ev0 = true
          · exfalso
            have hevloc : x.2.2.loc = ev0.loc := by rw [Event.same_eq h2]
            exact hl (hloc.symm.trans hevloc)
          · simp only [h2, Bool.and_false]
        · simp only [decide_eq_false h1, Bool.false_and]
      have h := hfind _ hcond
      rw [List.reverse_reverse] at h
      rw [h] at hf
      exact hf
    obtain ⟨w, hh, e, he1, hctx, hwr, hloc, hval, hlt, hmax, hdrain, hcrash, hreset, hnodTo⟩ :=
      ih (by omega) l c v0 E hf' hlE
    refine ⟨w, hh, e, he1, hctx, hwr, hloc, hval, Nat.lt_succ_of_lt hlt, ?_, ?_, ?_, ?_, ?_⟩
    · intro w' h' e' hw1 hw2 hev' hwr'
      by_cases hw'n : w' < n
      · rcases hmax w' h' e' hw1 hw'n hev' hwr' with hh | ⟨k, hk1, hk2, hk3⟩
        · exact Or.inl hh
        · refine Or.inr ⟨k, hk1, by omega, ?_⟩
          rcases hk3 with hd | hc | ⟨d, hd⟩ | ⟨v', hd, hid⟩
          · exact Or.inl hd
          · exact Or.inr (Or.inl hc)
          · exact Or.inr (Or.inr (Or.inl ⟨d, hd⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨v', hd, hid⟩))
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
      · rcases hnodTo k hk1 hkn h' e' v' with hh | hh | hh
        · exact Or.inl hh
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr hh)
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
        · exact Or.inr (Or.inl hh2)

end Gabbro.Core.AB
