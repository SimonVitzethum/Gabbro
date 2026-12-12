module

public import Core.Trusted.Proofs.AB.Read.Facts

/-
  The handles a context holds in the reading of a run of A, in B's order (`Execution.heldList`), are the
  handles it holds in A at the same point, in A's order: B folds the same changes over the events that A
  makes over its steps.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

theorem toHandle_inj {a b : Cap} (h : toHandle a = toHandle b) : a = b := by
  cases a
  cases b
  simp only [toHandle, Handle.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1 h2 h3
  rfl

theorem map_filter_ne (l : List Cap) (via : Cap) :
    (l.filter fun x => x ≠ via).map toHandle = (l.map toHandle).filter fun h => h ≠ toHandle via := by
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply, ne_eq, decide_not]
  congr 1
  exact decide_eq_decide.mpr ⟨fun h => h ▸ rfl, toHandle_inj⟩

theorem map_protect (l : List Cap) (via : Cap) :
    (l.map fun cap => if cap = via then { cap with write := false } else cap).map toHandle =
      (l.map toHandle).map fun h => if h = toHandle via then { h with write := false } else h := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  by_cases hx : x = via
  · subst hx
    rw [if_pos rfl, if_pos rfl]
    rfl
  · rw [if_neg hx, if_neg (fun h => hx (toHandle_inj h))]

/-- One step of A changes the handles of `c` as its reading changes B's list. -/
theorem heldStep_read (c : Ctx) (s : State) (evs : List Ev) (r : Step) :
    heldStep c ((s.held c).map toHandle) (readStep s evs r) = ((Step.apply s r).held c).map toHandle := by
  cases r with
  | alloc c' base size label kind purpose dur layout exec =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_cons]
      rfl
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | free c' via dur =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, map_filter_ne]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | grant c' d cap a =>
    by_cases hd : d = c
    · subst hd
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_cons]
    · by_cases h : c' = c
      · subst h
        simp only [readStep, heldStep, Step.apply, upd, hd, Ne.symm hd, eq_self_iff_true, ↓reduceIte,
          map_filter_ne]
      · simp only [readStep, heldStep, Step.apply, upd, hd, h, Ne.symm hd, Ne.symm h, ↓reduceIte]
  | quarantine c' via =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, map_filter_ne]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | revoke c' via =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, map_filter_ne]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | protect c' via =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, map_protect]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | share c' d cap =>
    by_cases hd : d = c
    · subst hd
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_cons]
    · simp only [readStep, heldStep, Step.apply, upd, hd, Ne.symm hd, ↓reduceIte]
  | endCtx c' =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_nil]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | preempt c₀ c' =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_nil]
    · by_cases h0 : c₀ = c
      · subst h0
        simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, eq_self_iff_true, ↓reduceIte, List.map_append]
      · simp only [readStep, heldStep, Step.apply, upd, h, h0, Ne.symm h, Ne.symm h0, ↓reduceIte]
  | switchDomain c' d =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_nil]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | _ => rfl

theorem foldl_readRun (c : Ctx) (rs : Run) :
    ∀ (s : State) (acc : List Ev), acc.foldl (heldStep c) [] = (s.held c).map toHandle →
      (readRun s acc rs).foldl (heldStep c) [] = ((s.after rs).held c).map toHandle := by
  induction rs with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    intro s acc h
    apply ih (Step.apply s r) (acc ++ [readStep s acc r])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h, heldStep_read]

theorem filterMap_range_get (evs : List Ev) : ∀ n, n ≤ evs.length →
    (List.range n).filterMap (fun i => evs[i]?) = evs.take n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [List.range_succ, List.filterMap_append, ih (by omega), List.take_add_one]
    simp only [List.filterMap_cons, List.filterMap_nil, List.getElem?_eq_getElem (by omega : n < evs.length),
      Option.toList_some]

/-- The handles `c` holds before event `τ` of the reading of a run, in B's order, are those it holds in A
    after the first `τ` steps, in A's order. -/
theorem heldList_read (dom : Ctx → Domain) (domB : Ctx → Nat) (run : Run) (c : Ctx) {τ : Nat}
    (hτ : τ ≤ run.length) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR).heldList c τ =
      (((State.empty dom dR).after (run.take τ)).held c).map toHandle := by
  have hlen : τ ≤ (readRun (State.empty dom dR) [] run).length := by
    rw [readRun_length]
    simp only [List.length_nil]
    omega
  show ((List.range τ).filterMap fun i => (readRun (State.empty dom dR) [] run)[i]?).foldl (heldStep c) [] = _
  rw [filterMap_range_get _ τ hlen]
  obtain ⟨l, hl⟩ := readRun_prefix ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ))
    (run.drop τ)
  have h1 : readRun (State.empty dom dR) [] run = readRun (State.empty dom dR) [] (run.take τ) ++ l := by
    rw [← hl, ← readRun_append, List.take_append_drop]
  have h2 : (readRun (State.empty dom dR) [] (run.take τ)).length = τ := by
    rw [readRun_length, List.length_take]
    simp only [List.length_nil]
    omega
  rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact foldl_readRun c _ _ [] rfl

/-- One step of A changes the locks, tickets and next tickets as its reading changes the folded state. -/
theorem lockTicketStep_read {s : State} {evs : List Ev}
    {st : (Lock → Option (Ctx × Nat)) × (Ctx → Lock → Option Nat) × (Lock → Nat)} {r : Step}
    (h1 : st.1 = s.locks) (h2 : st.2.1 = s.ticket) (h3 : st.2.2 = s.nextTicket) :
    lockTicketStep st (readStep s evs r) =
      ((Step.apply s r).locks, (Step.apply s r).ticket, (Step.apply s r).nextTicket) := by
  cases r with
  | lockAcquire c l rank =>
    simp only [readStep, lockTicketStep, Step.apply, Gabbro.Core.Ref.upd, h1, h2, h3]
  | lockRelease c l =>
    simp only [readStep, lockTicketStep, Step.apply, Gabbro.Core.Ref.upd, h1, h2, h3]
  | lockWait c l =>
    simp only [readStep, lockTicketStep, Step.apply, Gabbro.Core.Ref.upd, h1, h2, h3]
  | crash =>
    simp only [readStep, lockTicketStep, Step.apply]
    exact Prod.ext rfl (Prod.ext rfl h3)
  | _ =>
    simp only [readStep, Step.apply]
    exact Prod.ext h1 (Prod.ext h2 h3)

theorem foldl_readRun_locksTickets (rs : Run) :
    ∀ (s : State) (acc : List Ev)
      (st : (Lock → Option (Ctx × Nat)) × (Ctx → Lock → Option Nat) × (Lock → Nat)),
      st.1 = s.locks → st.2.1 = s.ticket → st.2.2 = s.nextTicket →
      (readRun s acc rs).foldl lockTicketStep st =
        ((s.after rs).locks, (s.after rs).ticket, (s.after rs).nextTicket) := by
  induction rs with
  | nil =>
    intro s acc st h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  | cons r rs ih =>
    intro s acc st h1 h2 h3
    show (readRun (Step.apply s r) (acc ++ [readStep s acc r]) rs).foldl lockTicketStep
      (lockTicketStep st (readStep s acc r)) = _
    rw [lockTicketStep_read h1 h2 h3]
    exact ih _ _ _ rfl rfl rfl

/-- The locks, tickets and next tickets folded over the reading before event `τ` are those A holds after
    the first `τ` steps. -/
theorem locksTicketsAt_read (dom : Ctx → Domain) (domB : Ctx → Nat) (run : Run) {τ : Nat}
    (hτ : τ ≤ run.length) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR).locksTicketsAt τ =
      (((State.empty dom dR).after (run.take τ)).locks,
        ((State.empty dom dR).after (run.take τ)).ticket, ((State.empty dom dR).after (run.take τ)).nextTicket) := by
  have hlen : τ ≤ (readRun (State.empty dom dR) [] run).length := by
    rw [readRun_length]
    simp only [List.length_nil]
    omega
  show ((List.range τ).filterMap fun i => (readRun (State.empty dom dR) [] run)[i]?).foldl lockTicketStep
    (fun _ => none, fun _ _ => none, fun _ => 0) = _
  rw [filterMap_range_get _ τ hlen]
  obtain ⟨l, hl⟩ := readRun_prefix ((State.empty dom dR).after (run.take τ)) (readRun (State.empty dom dR) [] (run.take τ))
    (run.drop τ)
  have h1 : readRun (State.empty dom dR) [] run = readRun (State.empty dom dR) [] (run.take τ) ++ l := by
    rw [← hl, ← readRun_append, List.take_append_drop]
  have h2 : (readRun (State.empty dom dR) [] (run.take τ)).length = τ := by
    rw [readRun_length, List.length_take]
    simp only [List.length_nil]
    omega
  rw [h1, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  exact foldl_readRun_locksTickets _ _ [] _ rfl rfl rfl

end Gabbro.Core.AB
