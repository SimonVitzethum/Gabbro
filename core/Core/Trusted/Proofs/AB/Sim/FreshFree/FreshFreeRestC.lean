module
public import Core.Trusted.Proofs.AB.Sim.FreshFree
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAlloc
public import Core.Trusted.Proofs.AB.Sim.FreshFreeAccess
public import Core.Trusted.Proofs.AB.Sim.FreshFreeRestB
public import Core.Trusted.Proofs.AB.Inv.FreshFreeRestCBase
public import Core.Trusted.Proofs.AB.Sim.FreshFree.FreshFreeRestC0
/-!
  Appended-step cases of the fresh-content/pending agreement (`freshFree_iff`), split
  one step constructor per lemma so each proof stays within its heartbeat budget.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
variable {ua : Nat → Nat}

/-- Appended-step case of `freshFree_iff`: drainDevTo. The landed drain empties the queue at
    `ev.loc` and removes that word from `freshFree`; the named entry is queued (memory safety of
    the step), so the reading's `Updates` at the appended index holds exactly there. -/
theorem freshFree_append_drainDevTo {dom : Ctx → Domain} {dur : Option (Nat × Nat)}
    {domB : Ctx → Nat} {run : List Step} {l : Loc} {c : Ctx} {via : Cap} {ev : Event} {v : Nat}
    (ih1 : l ∈ ((State.empty dom dur).after run).freshFree ↔
      (Execution.ofList (readRun (State.empty dom dur) [] run) domB dur (ua0 := ua)).FreshIn
        (readRun (State.empty dom dur) [] run).length l)
    (ih2 : List.find? (fun p => decide (p.2.2.loc = l))
        ((State.empty dom dur).after run).devPending ≠ none ↔
      PendingAt (readRun (State.empty dom dur) [] run) (readRun (State.empty dom dur) [] run).length l)
    (hvis : VisInv ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run))
    (herase : EraseCreatedBound dur ua ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
        (.drainDevTo c via ev v)]) domB (readRun (State.empty dom dur) [] run).length)
    (hseg : ∀ entry, entry ∈ ((State.empty dom dur).after run).devPending → ∃ w, (readRun (State.empty dom dur) [] run)[w]? = some (.devWrite (toHandle entry.2.1) entry.2.2) ∧
        entry.2.2.kind.writes = true ∧
        ∀ k, w < k → k < (readRun (State.empty dom dur) [] run).length → (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDev entry.2.2.loc) ∧ (readRun (State.empty dom dur) [] run)[k]? ≠ some .crash ∧
          (∀ d, (readRun (State.empty dom dur) [] run)[k]? ≠ some (.resetDev d)) ∧
          ∀ h' e' v, (readRun (State.empty dom dur) [] run)[k]? ≠
            some (.drainDevTo h' e' v) ∨ ¬(h' = toHandle entry.2.1 ∧ e' = entry.2.2) ∨
            identAlive (fun j => (readRun (State.empty dom dur) [] run)[j]?)
              entry.2.2.loc (toHandle entry.2.1) entry.2.2 w (k + 1) = true)
    (hmem : (c, via, ev) ∈ ((State.empty dom dur).after run).devPending) :
    (l ∈ (Step.apply ((State.empty dom dur).after run) (.drainDevTo c via ev v)).freshFree ↔
      (Execution.ofList ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).FreshIn
        ((readRun (State.empty dom dur) [] run).length + 1) l) ∧
    ((Step.apply ((State.empty dom dur).after run) (.drainDevTo c via ev v)).devPending.find?
        (fun p => p.2.2.loc = l) ≠ none ↔
      PendingAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])
        ((readRun (State.empty dom dur) [] run).length + 1) l) := by
  have hpt : ∀ a, a < (readRun (State.empty dom dur) [] run).length → ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[a]? = (readRun (State.empty dom dur) [] run)[a]? :=
    fun a ha => by rw [List.getElem?_append_left ha]
  have hevlen := append_event_length (ua := ua) (dom := dom) (dur := dur) (domB := domB) (run := run) (c := c) (via := via) (ev := ev) (v := v)
  have hevlen' : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)])[(readRun (State.empty dom dur) [] run).length]? =
      some (Ev.drainDevTo (toHandle via) ev v) := hevlen
  obtain ⟨w0, hw0, hw0w, hseg0⟩ := hseg (c, via, ev) hmem
  have hw0lt : w0 < (readRun (State.empty dom dur) [] run).length := (List.getElem?_eq_some_iff.mp hw0).1
  have hpendNamed := pendingDevWriteAt_append_drainDevTo (ua := ua) (domB := domB) hpt hw0 hw0w hw0lt hseg0
  have hupd : (Execution.ofList ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v)]) domB dur (ua0 := ua)).Updates
      (readRun (State.empty dom dur) [] run).length ev.loc :=
    Or.inl (Or.inr (Or.inr (Or.inl ⟨toHandle via, ev, v, w0, hevlen, rfl, hpendNamed⟩)))
  rw [pending_append]
  constructor
  · exact freshIn_append_drainDevTo ih1 herase hevlen hupd
  · by_cases hl : ev.loc = l
    · simp only [Step.apply, List.find?_eq_none, List.mem_filter, PendingAt, readStep, hevlen, ih2, reduceCtorEq, hl]
      have hmapEq : ((Step.apply ((State.empty dom dur).after run) (.drainDevTo c via ev v)).devPending).map
          (fun p => (p.2.1, p.2.2)) = queueOf ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) := by
        have hrw : ∀ p : Nat × Cap × Event, (decide (p.2.1 = via) && p.2.2.same ev) = (fun q : Cap × Event => decide (toHandle via = toHandle q.1) && ev.same q.2) (p.2.1, p.2.2) := by
          intro p
          by_cases h1 : p.2.1 = via
          · by_cases h2 : ev = p.2.2
            · subst h2
              simp only [h1, Event.same_self, show decide (via = via) = true from decide_eq_true rfl, show decide (toHandle via = toHandle via) = true from decide_eq_true rfl, Bool.and_true]
            · have hs : p.2.2.same ev = false := by
                cases hs : p.2.2.same ev with
                | false => rfl
                | true => exact absurd (Event.same_eq hs).symm h2
              have hs2 : ev.same p.2.2 = false := by
                rw [Event.same_comm]
                exact hs
              simp only [decide_eq_true h1, decide_eq_true (show toHandle via = toHandle p.2.1 by rw [h1]), hs, hs2, Bool.true_and, Bool.and_false]
          · have h1' : decide (toHandle via = toHandle p.2.1) = false := decide_eq_false (show ¬(toHandle via = toHandle p.2.1) from fun hh => h1 (by
              have hcc := congrArg capOfHandle hh
              simp only [capOfHandle_toHandle] at hcc
              exact hcc.symm))
            simp only [decide_eq_false h1, h1', Bool.false_and]
        have hfunext : (fun p : Nat × Cap × Event => decide (p.2.1 = via) && p.2.2.same ev) = (fun q : Cap × Event => decide (toHandle via = toHandle q.1) && ev.same q.2) ∘ (fun p => (p.2.1, p.2.2)) := funext hrw
        show (((((State.empty dom dur).after run).devPending.reverse.eraseP (fun p => decide (p.2.1 = via) && p.2.2.same ev)).reverse).map (fun p => (p.2.1, p.2.2))) = queueOf ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])
        rw [List.map_reverse, hfunext, ← List.eraseP_map, List.map_reverse, hvis.queue]
        have hstep : readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
          (.drainDevTo c via ev v) = Ev.drainDevTo (toHandle via) ev v := rfl
        rw [hstep]
        exact (queueOf_snoc_drainDevTo).symm
      constructor
      · intro h
        obtain ⟨p, hp, hplocb⟩ := List.find?_isSome.mp (Option.isSome_iff_ne_none.mpr h)
        have hploc : p.2.2.loc = l := decide_eq_true_iff.mp hplocb
        have hqQ : (p.2.1, p.2.2) ∈ queueOf ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) := by
          rw [← hmapEq]
          exact List.mem_map.mpr ⟨p, hp, rfl⟩
        obtain ⟨w', hw'mem, hmatch⟩ := List.mem_filterMap.mp hqQ
        have hw'len1 : w' < ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length := by
          have hmem := List.mem_range.mp (List.mem_reverse.mp hw'mem)
          simpa only [List.length_append, List.length_singleton] using hmem
        cases hev'eq : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[w']? with
        | none => simp only [hev'eq] at hmatch; cases hmatch
        | some x =>
          cases x with
          | devWrite hh' ee' =>
            by_cases hcond : (ee'.kind.writes &&
              ((List.range ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length).all
                fun k => !(decide (w' < k) && consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k))) = true
            · obtain ⟨hw3, hall⟩ := Eq.mp (Bool.and_eq_true _ _) hcond
              simp only [hev'eq, hcond, if_true] at hmatch
              have hpEq1 : capOfHandle hh' = p.2.1 := congrArg Prod.fst (Option.some.inj hmatch)
              have hpEq2 : ee' = p.2.2 := congrArg Prod.snd (Option.some.inj hmatch)
              have hl3 : ee'.loc = l := by rw [hpEq2]; exact hploc
              have hw'len : w' < (readRun (State.empty dom dur) [] run).length := by
                have hne : w' ≠ (readRun (State.empty dom dur) [] run).length := by
                  intro hhEq
                  rw [hhEq] at hev'eq
                  rw [hevlen'] at hev'eq
                  cases hev'eq
                have h2 : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length = (readRun (State.empty dom dur) [] run).length + 1 := by
                  simp only [List.length_append, List.length_singleton]
                omega
              have hpost : (readRun (State.empty dom dur) [] run)[w']? = some (.devWrite hh' ee') := by
                rw [← hpt w' hw'len]
                exact hev'eq
              have hclearw : ∀ k, w' < k → k < (readRun (State.empty dom dur) [] run).length → (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDev l) ∧ (readRun (State.empty dom dur) [] run)[k]? ≠ some .crash ∧ (∀ d, (readRun (State.empty dom dur) [] run)[k]? ≠ some (.resetDev d)) ∧
                ∀ h' e' v', (readRun (State.empty dom dur) [] run)[k]? ≠ some (.drainDevTo h' e' v') ∨ ¬(h' = hh' ∧ e' = ee') ∨
                identAlive (fun j => (readRun (State.empty dom dur) [] run)[j]?) l hh' ee' w' (k + 1) = true := by
                intro k hk1 hk2
                have hallk := List.all_eq_true.mp hall k (List.mem_range.mpr (by
                  simp only [List.length_append, List.length_singleton]; omega))
                refine ⟨?_, ?_, ?_, ?_⟩
                · intro heq
                  have hevK : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[k]? = some (.drainDev l) := by
                    rw [hpt k hk2]
                    exact heq
                  have hkill : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w' (k + 1) = false := by
                    unfold identAlive
                    rw [identState_succ]
                    simp only [identStep, hevK, show l = ee'.loc from hl3.symm, eq_self_iff_true, if_true]
                  have hcons : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k = true := by
                    unfold consumesEntryAt
                    simp only [hkill, Bool.not_false]
                  rw [hcons] at hallk
                  simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true] at hallk
                  cases hallk
                · intro heq
                  have hevK : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[k]? = some .crash := by
                    rw [hpt k hk2]
                    exact heq
                  have hkill : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w' (k + 1) = false := by
                    unfold identAlive
                    rw [identState_succ]
                    simp only [identStep, hevK]
                  have hcons : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k = true := by
                    unfold consumesEntryAt
                    simp only [hkill, Bool.not_false]
                  rw [hcons] at hallk
                  simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true] at hallk
                  cases hallk
                · intro d heq
                  have hevK : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[k]? = some (.resetDev d) := by
                    rw [hpt k hk2]
                    exact heq
                  have hkill : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w' (k + 1) = false := by
                    unfold identAlive
                    rw [identState_succ]
                    simp only [identStep, hevK]
                  have hcons : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k = true := by
                    unfold consumesEntryAt
                    simp only [hkill, Bool.not_false]
                  rw [hcons] at hallk
                  simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true] at hallk
                  cases hallk
                · intro h' e' v'
                  by_cases heqK : (readRun (State.empty dom dur) [] run)[k]? = some (.drainDevTo h' e' v')
                  · by_cases hnm : h' = hh' ∧ e' = ee'
                    · refine Or.inr (Or.inr ?_)
                      have hconsf : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k = false := by
                        cases hc : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k with
                        | false => rfl
                        | true =>
                          rw [hc] at hallk
                          simp only [decide_eq_true hk1, Bool.and_true, Bool.not_true] at hallk
                          cases hallk
                      have halive1 : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w' (k + 1) = true := by
                        cases hb : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w' (k + 1) with
                        | true => rfl
                        | false =>
                          exfalso
                          unfold consumesEntryAt at hconsf
                          rw [hb] at hconsf
                          cases hconsf
                      rw [← hl3]
                      unfold identAlive at halive1 ⊢
                      rw [identState_congr (f := fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?)
                        (g := (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?)) (fun j hj => (hpt j (by omega)).symm)]
                      exact halive1
                    · exact Or.inr (Or.inl hnm)
                  · exact Or.inl heqK
              refine Or.inl ⟨w', hh', ee', hw'len, hpost, hw3, hl3, hclearw, ?_, ?_, ?_, ?_⟩
              · intro hcon; cases hcon
              · intro hcon; cases hcon
              · intro d hcon; cases hcon
              · intro h' e' v'
                by_cases hstep : h' = toHandle via ∧ e' = ev ∧ v' = v
                · by_cases hnm : h' = hh' ∧ e' = ee'
                  · refine Or.inr (Or.inr ?_)
                    have h1 : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w' ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length = true := (identAlive_iff_all hw'len1 hev'eq).mpr hall
                    simp only [List.length_append, List.length_singleton] at h1
                    rw [← hl3]
                    exact h1
                  · exact Or.inr (Or.inl hnm)
                · refine Or.inl ?_
                  intro heq
                  apply hstep
                  simp only [readStep, Ev.drainDevTo.injEq] at heq
                  exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
            · have hcondf : (ee'.kind.writes &&
              ((List.range ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length).all
                fun k => !(decide (w' < k) && consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k))) = false := by
                cases hc : (ee'.kind.writes &&
                  ((List.range ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length).all
                    fun k => !(decide (w' < k) && consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k))) with
                    | false => rfl
                    | true => exact absurd hc hcond
              simp only [hev'eq, hcondf, Bool.false_eq_true, ite_false] at hmatch
              cases hmatch
          | _ => simp only [hev'eq] at hmatch; cases hmatch
      · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, h5⟩ | ⟨hh, ee, heq, -, -⟩)
        · have haliveRun : ∀ u, w' < u → u ≤ (readRun (State.empty dom dur) [] run).length → identAlive (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?) ee'.loc hh' ee' w' u = true := by
            intro u
            induction u with
            | zero => intro hu _; exact absurd hu (Nat.not_lt_zero w')
            | succ u ih =>
              intro hu hu2
              by_cases huw : u = w'
              · subst huw
                exact identAlive_posting hev'
              · have hwu : w' < u := by omega
                have ih' := ih hwu (by omega)
                have hult : u < (readRun (State.empty dom dur) [] run).length := by omega
                obtain ⟨hc1, hc2, hc3, hc4⟩ := hclearx u hwu hult
                have hc4' : ∀ h' e' v', (readRun (State.empty dom dur) [] run)[u]? ≠ some (.drainDevTo h' e' v') ∨ ¬(h' = hh' ∧ e' = ee') ∨ identAlive (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?)
                  ee'.loc hh' ee' w' (u + 1) = true := by
                  intro h' e' v'
                  rcases hc4 h' e' v' with hh1 | hh1 | hh1
                  · exact Or.inl hh1
                  · exact Or.inr (Or.inl hh1)
                  · refine Or.inr (Or.inr ?_)
                    rw [hl3]
                    exact hh1
                unfold identAlive at ih' ⊢
                rw [identState_succ]
                cases hevK : (readRun (State.empty dom dur) [] run)[u]? with
                | none =>
                  simp only [identStep, hevK]
                  exact ih'
                | some x =>
                  cases x with
                  | devWrite h'' e'' =>
                    by_cases hid : (decide (h'' = hh') && e''.same ee') = true
                    · simp only [identStep, hevK, hid, eq_self_iff_true, ite_true, decide_eq_false (show ¬u = w' by omega), Bool.or_false]
                      exact ih'
                    · have hnf : (decide (h'' = hh') && e''.same ee') = false := by
                        rw [← Bool.not_eq_true]; exact hid
                      simp only [identStep, hevK, hnf, Bool.false_eq_true, ite_false]
                      exact ih'
                  | drainDevTo h'' e'' v' =>
                    rcases hc4' h'' e'' v' with h1 | h1 | h1
                    · exact absurd hevK h1
                    · have hnf : (decide (h'' = hh') && e''.same ee') = false := by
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
                    by_cases hl'' : l'' = ee'.loc
                    · subst hl''
                      rw [hl3] at hevK
                      exact absurd hevK hc1
                    · simp only [identStep, hevK, hl'', if_false]
                      exact ih'
                  | crash => exact absurd hevK hc2
                  | resetDev d' => exact absurd hevK (hc3 d')
                  | _ =>
                    simp only [identStep, hevK]
                    exact ih'
          have hall2 : ((List.range (readRun (State.empty dom dur) [] run).length).all
            fun k => !(decide (w' < k) &&
              consumesEntryAt (readRun (State.empty dom dur) [] run) hh' ee' w' k)) = true := by
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            by_cases hwk : w' < k
            · have hconsf : consumesEntryAt (readRun (State.empty dom dur) [] run) hh' ee' w' k = false := by
                unfold consumesEntryAt
                simp only [haliveRun (k + 1) (by omega) (by omega), Bool.not_true]
              rw [hconsf]
              simp only [Bool.and_false, Bool.not_false]
            · simp only [decide_eq_false hwk, Bool.false_and, Bool.not_false]
          have haliveLen : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w'
            (readRun (State.empty dom dur) [] run).length = true := by
            have h1 := haliveRun (readRun (State.empty dom dur) [] run).length hw' (Nat.le_refl _)
            unfold identAlive at h1 ⊢
            rw [identState_congr (f := (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?))
              (g := (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?)) (fun j hj => hpt j hj)]
            exact h1
          have hallA : ((List.range ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length).all
            fun k => !(decide (w' < k) && consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k)) = true := by
            apply List.all_eq_true.mpr
            intro k hk
            rw [List.mem_range] at hk
            by_cases hwk : w' < k
            · by_cases hklen : k < (readRun (State.empty dom dur) [] run).length
              · have hc2 := List.all_eq_true.mp hall2 k (List.mem_range.mpr hklen)
                have hconsEq : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' k = consumesEntryAt (readRun (State.empty dom dur) [] run) hh' ee' w' k := by
                  unfold consumesEntryAt identAlive
                  rw [identState_congr (f := (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?))
                    (g := (fun j_1 => (readRun (State.empty dom dur) [] run)[j_1]?)) (fun j hj => hpt j (by omega))]
                rw [hconsEq]
                exact hc2
              · have hkEq : k = (readRun (State.empty dom dur) [] run).length := by
                  have hlen : ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length = (readRun (State.empty dom dur) [] run).length + 1 := by
                      simp only [List.length_append, List.length_singleton]
                  exact le_antisymm (by omega) (le_of_not_gt hklen)
                subst hkEq
                have hconsf : consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) hh' ee' w' (readRun (State.empty dom dur) [] run).length = false := by
                  rcases h5 (toHandle via) ev v with hne | hnm | halive5
                  · exact absurd rfl hne
                  · have hnf : (decide (toHandle via = hh') && ev.same ee') = false := by
                      rw [← Bool.not_eq_true]
                      intro htrue
                      rw [Bool.and_eq_true] at htrue
                      apply hnm
                      refine ⟨?_, Event.same_eq htrue.2⟩
                      by_contra hc
                      rw [decide_eq_false hc] at htrue
                      cases htrue.1
                    have haliveLenU : (identState (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w'
                      (readRun (State.empty dom dur) [] run).length).2 = true := haliveLen
                    unfold consumesEntryAt identAlive
                    rw [identState_succ]
                    simp only [identStep, hevlen', hnf, Bool.false_eq_true, ite_false, haliveLenU, Bool.not_true]
                  · have halive5' : identAlive (fun j_1 => ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[j_1]?) ee'.loc hh' ee' w'
                      ((readRun (State.empty dom dur) [] run).length + 1) = true := by
                      rw [hl3]
                      exact halive5
                    unfold consumesEntryAt
                    simp only [halive5', Bool.not_true]
                rw [hconsf]
                simp only [Bool.and_false, Bool.not_false]
            · simp only [decide_eq_false hwk, Bool.false_and, Bool.not_false]
          have hmemQ2 : (capOfHandle hh', ee') ∈ queueOf ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) := by
            unfold queueOf
            apply List.mem_filterMap.mpr
            refine ⟨w', List.mem_reverse.mpr (List.mem_range.mpr (by
              simp only [List.length_append, List.length_singleton]; omega)), ?_⟩
            show (match ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)])[w']? with
              | some (Ev.devWrite h e) => if e.kind.writes &&
                ((List.range ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]).length).all
                  fun k => !(decide (w' < k) && consumesEntryAt ((readRun (State.empty dom dur) [] run) ++ [readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run) (.drainDevTo c via ev v)]) h e w' k)) then
                some (capOfHandle h, e) else none
              | _ => none) = some (capOfHandle hh', ee')
            rw [hpt w' hw']
            rw [hev']
            simp only [hw3, hallA, Bool.and_true, if_true]
          have hstepEq : readStep ((State.empty dom dur).after run) (readRun (State.empty dom dur) [] run)
            (.drainDevTo c via ev v) = Ev.drainDevTo (toHandle via) ev v := rfl
          rw [hstepEq] at hmemQ2
          rw [queueOf_snoc_drainDevTo] at hmemQ2
          have hmem2 : (capOfHandle hh', ee') ∈ (queueOf (readRun (State.empty dom dur) [] run)).reverse.eraseP (fun q : Cap × Event => decide (toHandle via = toHandle q.1) && ev.same q.2) := List.mem_reverse.mp hmemQ2
          rw [← hvis.queue, ← List.map_reverse, List.eraseP_map] at hmem2
          have hrwR : ∀ p : Nat × Cap × Event, (decide (p.2.1 = via) && p.2.2.same ev) = (fun q : Cap × Event => decide (toHandle via = toHandle q.1) && ev.same q.2) (p.2.1, p.2.2) := by
            intro p
            by_cases h1 : p.2.1 = via
            · by_cases h2 : ev = p.2.2
              · subst h2
                simp only [h1, Event.same_self, show decide (via = via) = true from decide_eq_true rfl, show decide (toHandle via = toHandle via) = true from decide_eq_true rfl, Bool.and_true]
              · have hs : p.2.2.same ev = false := by
                  cases hs : p.2.2.same ev with
                  | false => rfl
                  | true => exact absurd (Event.same_eq hs).symm h2
                have hs2 : ev.same p.2.2 = false := by
                  rw [Event.same_comm]
                  exact hs
                simp only [decide_eq_true h1, decide_eq_true (show toHandle via = toHandle p.2.1 by rw [h1]), hs, hs2, Bool.true_and, Bool.and_false]
            · have h1' : decide (toHandle via = toHandle p.2.1) = false := decide_eq_false (show ¬(toHandle via = toHandle p.2.1) from fun hh => h1 (by
                have hcc := congrArg capOfHandle hh
                simp only [capOfHandle_toHandle] at hcc
                exact hcc.symm))
              simp only [decide_eq_false h1, h1', Bool.false_and]
          have hfunextR : (fun p : Nat × Cap × Event => decide (p.2.1 = via) && p.2.2.same ev) = (fun q : Cap × Event => decide (toHandle via = toHandle q.1) && ev.same q.2) ∘ (fun p => (p.2.1, p.2.2)) := funext hrwR
          rw [← hfunextR] at hmem2
          obtain ⟨p', hp', hp'eq⟩ := List.mem_map.mp hmem2
          rw [← Option.isSome_iff_ne_none]
          refine List.find?_isSome.mpr ⟨p', List.mem_reverse.mpr hp', ?_⟩
          have hp2' : p'.2.2 = ee' := congrArg Prod.snd hp'eq
          rw [hp2']
          exact decide_eq_true hl3
        · simp only [readStep, Option.some.injEq, reduceCtorEq] at heq
    · have hfind_eq : ∀ xs : List (Nat × Cap × Event), ((xs.reverse.eraseP (fun p => decide (p.2.1 = via) && p.2.2.same ev)).reverse).find?
            (fun p => p.2.2.loc = l) ≠ none ↔ xs.find? (fun p => p.2.2.loc = l) ≠ none := by
        intro xs
        simp only [ne_eq, List.find?_eq_none]
        constructor
        · intro h hxs
          apply h
          intro x hx hxloc
          exact hxs x (List.mem_reverse.mp (List.mem_of_mem_eraseP (List.mem_reverse.mp hx))) hxloc
        · intro h hxs
          apply h
          intro x hx hxloc
          have hlocx : x.2.2.loc = l := decide_eq_true_iff.mp hxloc
          have hN : (decide (x.2.1 = via) && x.2.2.same ev) = false := by
            by_cases h1 : x.2.1 = via
            · by_cases h2 : x.2.2.same ev = true
              · exfalso
                have hevloc : x.2.2.loc = ev.loc := by rw [Event.same_eq h2]
                exact hl (hevloc.symm.trans hlocx)
              · simp only [h2, Bool.and_false]
            · simp only [decide_eq_false h1, Bool.false_and]
          have hNneg : ¬(decide (x.2.1 = via) && x.2.2.same ev) = true := by
            simp only [hN, Bool.false_eq_true, not_false_eq_true]
          have hxerase : x ∈ xs.reverse.eraseP (fun p : Nat × Cap × Event => decide (p.2.1 = via) && p.2.2.same ev) := (List.mem_eraseP_of_neg (p := fun p : Nat × Cap × Event => decide (p.2.1 = via) && p.2.2.same ev) hNneg).mpr (List.mem_reverse.mpr hx)
          exact hxs x (List.mem_reverse.mpr hxerase) hxloc
      simp only [Step.apply, List.mem_filter, PendingAt, readStep, hevlen, reduceCtorEq, hl]
      constructor
      · intro h
        obtain ⟨w', hw', hh', ee', hev', hw3, hl3, hclearx⟩ := ih2.mp ((hfind_eq _).mp h)
        refine Or.inl ⟨w', hh', ee', by omega, hev', hw3, hl3, fun k hk1 hk2 => by
          obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
          exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro h; cases h
        · intro d h; cases h
        · intro h' e' v'
          by_cases hh : h' = hh' ∧ e' = ee'
          · exact Or.inl (fun hEq => hl (by
              have h2 : ev = e' := (Ev.drainDevTo.inj hEq).2.1
              rw [hh.2] at h2
              exact (congrArg Event.loc h2).trans hl3))
          · exact Or.inr (Or.inl hh)
      · rintro (⟨w', hh', ee', hw', hev', hw3, hl3, hclearx, -, -, -, -⟩ | ⟨hh', ee', heq, -, -⟩)
        · exact (hfind_eq _).mpr (ih2.mpr ⟨w', by omega, ⟨hh', ee', hev', hw3, hl3, fun k hk1 hk2 => by
            obtain ⟨h1, h2, h3, h4⟩ := hclearx k hk1 (by omega)
            exact ⟨fun h => h1 h, fun h => h2 h, fun d h => h3 d h, h4⟩⟩⟩)
        · cases heq
end Gabbro.Core.AB
