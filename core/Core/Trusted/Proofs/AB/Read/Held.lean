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

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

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
    (l.map fun cap => if cap.loc = via.loc ∧ cap.gen = via.gen then { cap with write := false }
      else cap).map toHandle =
      (l.map toHandle).map fun h => if h.base = via.loc ∧ h.gen = via.gen then
        { h with write := false } else h := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  by_cases hx : x.loc = via.loc ∧ x.gen = via.gen
  · have hx2 : (toHandle x).base = via.loc ∧ (toHandle x).gen = via.gen := hx
    rw [if_pos hx, if_pos hx2]
    rfl
  · have hx2 : ¬ ((toHandle x).base = via.loc ∧ (toHandle x).gen = via.gen) := hx
    rw [if_neg hx, if_neg hx2]

/-- One step of A starts and restarts the contexts B counts as the program's. -/
theorem ownStep_read (s : State) (evs : List Ev) (r : Step) {own : List Ctx}
    (hr : ∀ snap : Snap, r ≠ .restore snap) (ho : ∀ c, c ∈ own ↔ s.started c = true) (c : Ctx) :
    c ∈ ownStep own (readStep s evs r) ↔ (Step.apply s r).started c = true := by
  cases r with
  | spawn c₀ c' d =>
    change c ∈ c' :: own ↔ (if c = c' then true else s.started c) = true
    rw [List.mem_cons, ho c]
    split
    · next h => exact ⟨fun _ => rfl, fun _ => Or.inl h⟩
    · next h => exact ⟨fun hc => hc.resolve_left h, Or.inr⟩
  | crash =>
    change c ∈ [0] ↔ decide (c = 0) = true
    rw [List.mem_singleton, decide_eq_true_iff]
  | crashWarm =>
    change c ∈ [0] ↔ decide (c = 0) = true
    rw [List.mem_singleton, decide_eq_true_iff]
  | restore snap => exact absurd rfl (hr snap)
  | _ => exact ho c

/-- B's place for a passed handle is A's. -/
theorem given_read {s : State} {own : List Ctx} (ho : ∀ c, c ∈ own ↔ s.started c = true) (c' d : Ctx) (cap : Cap) :
    (if c' ∈ own then toHandle cap :: (s.held d).map toHandle else (s.held d).map toHandle ++ [toHandle cap]) =
      (s.given c' d cap).map toHandle := by
  unfold State.given
  by_cases h : s.started c' = true
  · rw [if_pos ((ho c').mpr h), if_pos h, List.map_cons]
  · rw [if_neg (fun h' => h ((ho c').mp h')), if_neg h, List.map_append, List.map_cons, List.map_nil]

/-- One step of A changes the handles of `c` as its reading changes B's list. -/
theorem heldStep_read (c : Ctx) (s : State) (evs : List Ev) (r : Step) {own : List Ctx}
    (hr : ∀ snap : Snap, r ≠ .restore snap) (ho : ∀ c, c ∈ own ↔ s.started c = true) :
    heldStep c own ((s.held c).map toHandle) (readStep s evs r) = ((Step.apply s r).held c).map toHandle := by
  cases r with
  | alloc c' base size label kind purpose dur layout exec shp =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_cons]
      rfl
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | free c' via dur shp =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, map_filter_ne]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | grant c' d cap a =>
    by_cases hd : d = c
    · subst hd
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte]
      exact given_read ho c' d cap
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
      rfl
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | share c' d cap =>
    by_cases hd : d = c
    · subst hd
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte]
      exact given_read ho c' d cap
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
  | allocFresh c' base size label kind purpose dur layout exec shp content =>
    by_cases h : c' = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_cons]
      rfl
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | resetDev d =>
    by_cases h : d = c
    · subst h
      simp only [readStep, heldStep, Step.apply, upd, eq_self_iff_true, ↓reduceIte, List.map_nil]
    · simp only [readStep, heldStep, Step.apply, upd, h, Ne.symm h, ↓reduceIte]
  | restore snap => exact absurd rfl (hr snap)
  | _ => rfl

theorem foldl_readRun (c : Ctx) (rs : Run) (hr : ∀ snap : Snap, .restore snap ∉ rs) :
    ∀ (s : State) (acc : List Ev),
      (∀ c', c' ∈ (acc.foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], [])).1 ↔ s.started c' = true) →
      (acc.foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], [])).2 = (s.held c).map toHandle →
      ((readRun s acc rs).foldl (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], [])).2 =
        ((s.after rs).held c).map toHandle := by
  induction rs with
  | nil => exact fun _ _ _ h => h
  | cons r rs ih =>
    intro s acc ho h
    have hr' : ∀ snap : Snap, r ≠ .restore snap := fun snap heq => hr snap (heq ▸ List.mem_cons_self)
    apply ih (fun snap hmem => hr snap (List.mem_cons_of_mem r hmem)) (Step.apply s r)
      (acc ++ [readStep s acc r])
    · intro c'
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ownStep_read s acc r hr' ho c'
    · rw [List.foldl_append, List.foldl_cons, List.foldl_nil, h]
      exact heldStep_read c s acc r hr' ho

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
    (hres : ∀ snap : Snap, .restore snap ∉ run) (hτ : τ ≤ run.length) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).heldList c τ =
      (((State.empty dom dR).after (run.take τ)).held c).map toHandle := by
  have hlen : τ ≤ (readRun (State.empty dom dR) [] run).length := by
    rw [readRun_length]
    simp only [List.length_nil]
    omega
  show (((List.range τ).filterMap fun i => (readRun (State.empty dom dR) [] run)[i]?).foldl
    (fun p e => (ownStep p.1 e, heldStep c p.1 p.2 e)) ([0], [])).2 = _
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
  exact foldl_readRun c _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem)) _ []
    (fun c' => by
      change c' ∈ [0] ↔ decide (c' = 0) = true
      rw [List.mem_singleton, decide_eq_true_iff]) rfl

/-- One step of A changes the locks held as its reading changes the folded lock state. -/
theorem lockStep_read {s : State} {evs : List Ev} {lk : Nat → Option (Ctx × Nat)} {r : Step}
    (h : lk = s.locks) (hr : ∀ snap : Snap, r ≠ .restore snap) :
    lockStep lk (readStep s evs r) = (Step.apply s r).locks := by
  cases r with
  | lockAcquire c l rank =>
    simp only [readStep, lockStep, Step.apply, h]
    rfl
  | lockRelease c l =>
    simp only [readStep, lockStep, Step.apply, h]
  | crash =>
    simp only [readStep, lockStep, Step.apply]
  | crashWarm =>
    simp only [readStep, lockStep, Step.apply]
  | restore snap => exact absurd rfl (hr snap)
  | _ =>
    simp only [readStep, Step.apply]
    exact h

theorem foldl_readRun_lockStep (rs : Run) (hr : ∀ snap : Snap, .restore snap ∉ rs) :
    ∀ (s : State) (acc : List Ev) (lk : Nat → Option (Ctx × Nat)),
      acc.foldl lockStep lk = s.locks →
      (readRun s acc rs).foldl lockStep lk = (s.after rs).locks := by
  induction rs with
  | nil =>
    intro s acc lk hacc
    exact hacc
  | cons r rs ih =>
    intro s acc lk hacc
    apply ih (fun snap hmem => hr snap (List.mem_cons_of_mem r hmem)) (Step.apply s r)
      (acc ++ [readStep s acc r])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hacc]
    exact lockStep_read rfl (fun snap heq => hr snap (heq ▸ List.mem_cons_self))

/-- One step of A changes the tickets and next tickets as its reading changes the folded ticket state. -/
theorem ticketStep_read {s : State} {evs : List Ev}
    {tk : (Ctx → Nat → Option Nat) × (Nat → Nat)} {r : Step}
    (h1 : tk.1 = s.ticket) (h2 : tk.2 = s.nextTicket)
    (hr : ∀ snap : Snap, r ≠ .restore snap) :
    ticketStep tk (readStep s evs r) = ((Step.apply s r).ticket, (Step.apply s r).nextTicket) := by
  cases r with
  | lockAcquire c l _ =>
    simp only [readStep, ticketStep, Step.apply, h1, h2]
    rfl
  | lockWait c l =>
    simp only [readStep, ticketStep, Step.apply, h1, h2]
    apply Prod.ext
    · funext c'
      by_cases hc : c' = c
      · subst hc
        funext l'
        by_cases hl : l' = l
        · subst hl
          unfold Gabbro.Core.Ref.upd
          simp only [eq_self_iff_true, ↓reduceIte]
        · unfold Gabbro.Core.Ref.upd
          simp only [hl, eq_self_iff_true, ↓reduceIte]
      · unfold Gabbro.Core.Ref.upd
        simp only [hc, ↓reduceIte]
    · funext l'
      by_cases hl : l' = l
      · subst hl
        unfold Gabbro.Core.Ref.upd
        simp only [eq_self_iff_true, ↓reduceIte]
      · unfold Gabbro.Core.Ref.upd
        simp only [hl, ↓reduceIte]
  | crash =>
    simp only [readStep, ticketStep, Step.apply]
    exact Prod.ext rfl h2
  | crashWarm =>
    simp only [readStep, ticketStep, Step.apply]
    exact Prod.ext rfl h2
  | restore snap => exact absurd rfl (hr snap)
  | _ =>
    simp only [readStep, Step.apply]
    exact Prod.ext h1 h2

theorem foldl_readRun_ticketStep (rs : Run) (hr : ∀ snap : Snap, .restore snap ∉ rs) :
    ∀ (s : State) (acc : List Ev) (tk : (Ctx → Nat → Option Nat) × (Nat → Nat)),
      acc.foldl ticketStep tk = (s.ticket, s.nextTicket) →
      (readRun s acc rs).foldl ticketStep tk = ((s.after rs).ticket, (s.after rs).nextTicket) := by
  induction rs with
  | nil =>
    intro s acc tk hacc
    exact hacc
  | cons r rs ih =>
    intro s acc tk hacc
    apply ih (fun snap hmem => hr snap (List.mem_cons_of_mem r hmem)) (Step.apply s r)
      (acc ++ [readStep s acc r])
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hacc]
    exact ticketStep_read rfl rfl (fun snap heq => hr snap (heq ▸ List.mem_cons_self))

/-- The locks folded over the reading before event `τ` are those A holds after the first `τ` steps. -/
theorem locksAt_read (dom : Ctx → Domain) (domB : Ctx → Nat) (run : Run) {τ : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run) (hτ : τ ≤ run.length) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).locksAt τ =
      ((State.empty dom dR).after (run.take τ)).locks := by
  have hlen : τ ≤ (readRun (State.empty dom dR) [] run).length := by
    rw [readRun_length]
    simp only [List.length_nil]
    omega
  show ((List.range τ).filterMap fun i => (readRun (State.empty dom dR) [] run)[i]?).foldl lockStep
    (fun _ => none) = _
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
  exact foldl_readRun_lockStep _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem)) _ [] _ rfl

/-- The tickets and next tickets folded over the reading before event `τ` are those A holds after the
    first `τ` steps. -/
theorem ticketsAt_read (dom : Ctx → Domain) (domB : Ctx → Nat) (run : Run) {τ : Nat}
    (hres : ∀ snap : Snap, .restore snap ∉ run) (hτ : τ ≤ run.length) :
    (Execution.ofList (readRun (State.empty dom dR) [] run) domB dR (ua0 := ua)).ticketsAt τ =
      (((State.empty dom dR).after (run.take τ)).ticket, ((State.empty dom dR).after (run.take τ)).nextTicket) := by
  have hlen : τ ≤ (readRun (State.empty dom dR) [] run).length := by
    rw [readRun_length]
    simp only [List.length_nil]
    omega
  show ((List.range τ).filterMap fun i => (readRun (State.empty dom dR) [] run)[i]?).foldl ticketStep
    (fun _ _ => none, fun _ => 0) = _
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
  exact foldl_readRun_ticketStep _ (fun snap hmem => hres snap (List.mem_of_mem_take hmem)) _ [] _ rfl

end Gabbro.Core.AB
