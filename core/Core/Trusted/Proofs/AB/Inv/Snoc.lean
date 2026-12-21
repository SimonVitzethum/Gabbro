module
public import Core.Trusted.Proofs.AB.Inv.Last
/-
  Appending an event to the events read so far keeps what the earlier events say about the words they update
  or make durable, provided every erasure and persist among them names a cell whose allocation is among them
  (`CovInv`): the extent of that cell is then fixed. Whether an earlier update survives changes only by a new
  crash, and whether it is made durable only by a new persist of its word.
-/
@[expose] public section
namespace Gabbro.Core.AB
open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- Every erasure and persist among the events names a cell whose allocation is among them. -/
def CovInv (evs : List Ev) : Prop :=
  ∀ (u : Nat) (c : Ctx) (h : Handle), (evs[u]? = some (Ev.erase c h) ∨ evs[u]? = some (Ev.persist c h)) →
    (cellSizeIn evs h).isSome = true
theorem get_snoc_lt {evs : List Ev} {e : Ev} {u : Nat} (h : u < evs.length) : (evs ++ [e])[u]? = evs[u]? :=
  List.getElem?_append_left h
theorem get_snoc_eq (evs : List Ev) (e : Ev) : (evs ++ [e])[evs.length]? = some e := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl
theorem length_snoc (evs : List Ev) (e : Ev) : (evs ++ [e]).length = evs.length + 1 := by
  rw [List.length_append, List.length_singleton]
theorem cellSizeIn_snoc {evs : List Ev} {e : Ev} {h : Handle} {n : Nat} (hs : cellSizeIn evs h = some n) :
    cellSizeIn (evs ++ [e]) h = some n := by
  unfold cellSizeIn at hs ⊢
  rw [List.findSome?_append, hs]
  rfl
theorem coversIn_snoc {evs : List Ev} {e : Ev} {h : Handle} (hs : (cellSizeIn evs h).isSome = true) (l : Loc) :
    coversIn (evs ++ [e]) h l = coversIn evs h l := by
  cases hc : cellSizeIn evs h with
  | none => rw [hc] at hs; cases hs
  | some n =>
    unfold coversIn
    rw [cellSizeIn_snoc hc, hc]
theorem lastCreationAt_snoc {evs : List Ev} {e : Ev} {b : Nat} : ∀ {u : Nat}, u ≤ evs.length →
    lastCreationAt (evs ++ [e]) b u = lastCreationAt evs b u := by
  intro u
  induction u with
  | zero => intro _; rfl
  | succ u ih =>
    intro hu
    have hlt : u < evs.length := Nat.lt_of_succ_le hu
    simp only [lastCreationAt, get_snoc_lt hlt]
    rw [ih (Nat.le_of_lt hlt)]
theorem zeroesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    zeroesIn (evs ++ [e]) l u = zeroesIn evs l u := by
  unfold zeroesIn resetZeroes
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | erase c h => exact coversIn_snoc (hcov u c h (Or.inl he)) l
    | resetDev d =>
      simp only [lastCreationAt_snoc (Nat.le_of_lt hu)]
    | _ => rfl
theorem setsIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    setsIn (evs ++ [e]) l u = setsIn evs l u := by
  unfold setsIn faultsIn undWritesIn
  rw [zeroesIn_snoc hcov hu, get_snoc_lt hu]
theorem updatesIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    updatesIn (evs ++ [e]) l u = updatesIn evs l u := by
  unfold updatesIn
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => exact setsIn_snoc hcov hu l
  | some x =>
    cases x with
    | access => rfl
    | devWrite => rfl
    | undWrite l' v => rfl
    | _ => exact setsIn_snoc hcov hu l
theorem persistsIn_snoc {evs : List Ev} {e : Ev} (hcov : CovInv evs) {u : Nat} (hu : u < evs.length) (l : Loc) :
    persistsIn (evs ++ [e]) l (evs ++ [e])[u]? = persistsIn evs l evs[u]? := by
  rw [get_snoc_lt hu]
  cases he : evs[u]? with
  | none => rfl
  | some x =>
    cases x with
    | persist c h => exact coversIn_snoc (hcov u c h (Or.inr he)) l
    | _ => rfl
theorem isCrash_snoc {evs : List Ev} {e : Ev} {u : Nat} (hu : u < evs.length) :
    isCrash (evs ++ [e])[u]? = isCrash evs[u]? := by
  rw [get_snoc_lt hu]
theorem lastKeyAt_snoc {evs : List Ev} {e : Ev} {b u : Nat} (hu : u ≤ evs.length) :
    lastKeyAt (evs ++ [e]) b u = lastKeyAt evs b u := by
  have hf : lastWhere u (fun a => allocAt b (evs ++ [e])[a]?) = lastWhere u (fun a => allocAt b evs[a]?) :=
    lastWhere_congr fun v hv => by rw [get_snoc_lt (by omega)]
  show (lastWhere u (fun a => allocAt b (evs ++ [e])[a]?)).bind (fun a => allocKey (evs ++ [e])[a]?) =
    (lastWhere u (fun a => allocAt b evs[a]?)).bind (fun a => allocKey evs[a]?)
  rw [hf]
  cases h : lastWhere u (fun a => allocAt b evs[a]?) with
  | none => rfl
  | some a =>
    show allocKey (evs ++ [e])[a]? = allocKey evs[a]?
    rw [get_snoc_lt (by have := (lastWhere_some h).1; omega)]
theorem keepsIn_snoc {dur : Option (Nat × Nat)} {evs : List Ev} {e : Ev} {u : Nat} (hu : u < evs.length) :
    keepsIn dur (evs ++ [e]) u = keepsIn dur evs u := by
  rcases dur with _ | ⟨b, n⟩
  · rfl
  · show (allocAt b (evs ++ [e])[u]? && decide (allocExtent (evs ++ [e])[u]? = some n) &&
        keyFlowsInto (lastKeyAt (evs ++ [e]) b u) (allocKey (evs ++ [e])[u]?)) =
      (allocAt b evs[u]? && decide (allocExtent evs[u]? = some n) &&
        keyFlowsInto (lastKeyAt evs b u) (allocKey evs[u]?))
    rw [get_snoc_lt hu, lastKeyAt_snoc (Nat.le_of_lt hu)]
theorem foldl_range_congr {α : Type} {f g : α → Nat → α} :
    ∀ {xs : List Nat}, (∀ k ∈ xs, ∀ a, f a k = g a k) → ∀ (a : α), xs.foldl f a = xs.foldl g a := by
  intro xs
  induction xs with
  | nil => intro _ a; rfl
  | cons k ks ih =>
    intro h a
    simp only [List.foldl_cons]
    rw [h k List.mem_cons_self a, ih (fun j hj a => h j (List.mem_cons_of_mem k hj) a)]
theorem identState_congr {f g : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w u : Nat}
    (hag : ∀ k, k < u → f k = g k) : identState f l h e w u = identState g l h e w u := by
  unfold identState
  exact foldl_range_congr (fun k hk a => by rw [List.mem_range] at hk; unfold identStep; rw [hag k hk]) (0, false)
theorem identAlive_posting {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w : Nat}
    (hev : event w = some (.devWrite h e)) : identAlive event l h e w (w + 1) = true := by
  unfold identAlive identState
  rw [List.range_succ, List.foldl_append]
  have hss : e.same e = true := by cases e <;> simp only [Event.same, Bool.and_eq_true, decide_eq_true_eq, and_self]
  simp only [List.foldl_cons, List.foldl_nil, identStep, hev, hss, eq_self_iff_true,
    show decide True = true from rfl, Bool.and_true, Bool.true_and, Bool.or_true, if_true]
theorem identState_succ {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w u : Nat} :
    identState event l h e w (u + 1) = identStep event l h e w (identState event l h e w u) u := by
  unfold identState
  rw [List.range_succ, List.foldl_append]
  rfl
theorem foldl_identStep_alive {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w : Nat} :
    ∀ (l0 : List Nat) (st : Nat × Bool), (∀ k ∈ l0, w < k) →
      (l0.foldl (identStep event l h e w) st).2 = true → st.2 = true := by
  intro l0
  induction l0 with
  | nil => intro st _ hres; exact hres
  | cons k ks ih =>
    intro st hk hres
    simp only [List.foldl_cons] at hres
    have hk' : w < k := hk k List.mem_cons_self
    have hstep : (identStep event l h e w st k).2 = true :=
      ih _ (fun j hj => hk j (List.mem_cons_of_mem k hj)) hres
    unfold identStep at hstep
    cases hev : event k with
    | none =>
      simp only [hev] at hstep
      exact hstep
    | some x =>
      cases x with
      | devWrite h' e' =>
        by_cases hnm : (decide (h' = h) && e'.same e) = true
        · simp only [hev, hnm, eq_self_iff_true, ite_true] at hstep
          have hstep2 : (st.2 || decide (k = w)) = true := hstep
          exact (Bool.or_eq_true_iff.mp hstep2).resolve_right (by intro hh; rw [decide_eq_false hk'.ne.symm] at hh; cases hh)
        · have hnf : (decide (h' = h) && e'.same e) = false := by
            rw [← Bool.not_eq_true]; exact hnm
          simp only [hev, hnf, ite_false] at hstep
          exact hstep
      | drainDevTo h' e' v =>
        by_cases hnm : (decide (h' = h) && e'.same e) = true
        · by_cases hc : 0 < st.1
          · simp only [hev, hnm, eq_self_iff_true, ite_true, if_pos hc] at hstep
            exact hstep
          · simp only [hev, hnm, eq_self_iff_true, ite_true, if_neg hc, reduceCtorEq] at hstep
        · have hnf : (decide (h' = h) && e'.same e) = false := by
            rw [← Bool.not_eq_true]; exact hnm
          simp only [hev, hnf, ite_false] at hstep
          exact hstep
      | drainDev l' =>
        by_cases hl' : l' = l
        · simp only [hev, hl', if_true] at hstep
          cases hstep
        · simp only [hev, hl', if_false] at hstep
          exact hstep
      | crash => rw [hev] at hstep; cases hstep
      | resetDev d => rw [hev] at hstep; cases hstep
      | _ => simp only [hev] at hstep; exact hstep
theorem identAlive_antitone {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w u1 u2 : Nat}
    (h1 : w < u1) (h2 : u1 ≤ u2) :
    identAlive event l h e w u2 = true → identAlive event l h e w u1 = true := by
  intro htrue
  unfold identAlive identState at htrue ⊢
  rw [show u2 = u1 + (u2 - u1) by omega, List.range_add, List.foldl_append] at htrue
  exact foldl_identStep_alive _ _ (fun k hk => by
    rw [List.mem_map] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    rw [List.mem_range] at hj
    omega) htrue
theorem identAlive_false_exists {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w : Nat}
    (hev : event w = some (.devWrite h e)) :
    ∀ {u : Nat}, w < u → identAlive event l h e w u = false →
      ∃ k, w < k ∧ k < u ∧ !identAlive event l h e w (k + 1) = true := by
  intro u
  induction u with
  | zero => intro hw; omega
  | succ u ih =>
    intro hw hfalse
    by_cases hprev : identAlive event l h e w u = false
    · by_cases huw : u = w
      · subst huw
        have hp := identAlive_posting (l := l) hev
        rw [hfalse] at hp
        cases hp
      · obtain ⟨k, hk1, hk2, hk3⟩ := ih (by omega) hprev
        exact ⟨k, hk1, by omega, hk3⟩
    · by_cases huw : u = w
      · subst huw
        have hp := identAlive_posting (l := l) hev
        rw [hfalse] at hp
        cases hp
      · exact ⟨u, by omega, by omega, by rw [hfalse]; rfl⟩
theorem identAlive_snoc_devWrite {evs : List Ev} {h : Handle} {ee : Event} {l : Loc} {h' : Handle}
    {e' : Event} {w : Nat} (hw : w < evs.length) :
    identAlive (fun j => (evs ++ [.devWrite h ee])[j]?) l h' e' w (evs.length + 1) =
      identAlive (fun j => evs[j]?) l h' e' w evs.length := by
  unfold identAlive
  rw [identState_succ]
  have hst : identState (fun j => (evs ++ [.devWrite h ee])[j]?) l h' e' w evs.length =
      identState (fun j => evs[j]?) l h' e' w evs.length :=
    identState_congr (fun j hj => get_snoc_lt hj)
  rw [hst]
  unfold identStep
  dsimp only []
  rw [get_snoc_eq]
  by_cases hnm : (decide (h = h') && ee.same e') = true
  · simp only [hnm, ite_true, decide_eq_false (show ¬evs.length = w by omega), Bool.or_false,
      if_neg (show ¬evs.length < w by omega)]
  · have hnf : (decide (h = h') && ee.same e') = false := by
      rw [← Bool.not_eq_true]; exact hnm
    simp only [hnf, Bool.false_eq_true, ite_false]
theorem identAlive_snoc_drainDev {evs : List Ev} {l' l : Loc} {h' : Handle} {e' : Event} {w : Nat}
    (hw : w < evs.length) :
    identAlive (fun j => (evs ++ [.drainDev l'])[j]?) l h' e' w (evs.length + 1) =
      if l' = l then false else identAlive (fun j => evs[j]?) l h' e' w evs.length := by
  unfold identAlive
  rw [identState_succ]
  have hst : identState (fun j => (evs ++ [.drainDev l'])[j]?) l h' e' w evs.length =
      identState (fun j => evs[j]?) l h' e' w evs.length :=
    identState_congr (fun j hj => get_snoc_lt hj)
  rw [hst]
  unfold identStep
  dsimp only []
  rw [get_snoc_eq]
  by_cases hl' : l' = l
  · simp only [hl', if_true]
  · simp only [hl', if_false]
theorem identAlive_snoc_drainDevTo {evs : List Ev} {hh : Handle} {ee : Event} {v : Nat} {l : Loc}
    {h' : Handle} {e' : Event} {w : Nat} (hw : w < evs.length) :
    identAlive (fun j => (evs ++ [.drainDevTo hh ee v])[j]?) l h' e' w (evs.length + 1) =
      if (decide (hh = h') && ee.same e') = true then
        (if 0 < (identState (fun j => evs[j]?) l h' e' w evs.length).1 then
          identAlive (fun j => evs[j]?) l h' e' w evs.length else false)
      else identAlive (fun j => evs[j]?) l h' e' w evs.length := by
  unfold identAlive
  rw [identState_succ]
  have hst : identState (fun j => (evs ++ [.drainDevTo hh ee v])[j]?) l h' e' w evs.length =
      identState (fun j => evs[j]?) l h' e' w evs.length :=
    identState_congr (fun j hj => get_snoc_lt hj)
  rw [hst]
  unfold identStep
  dsimp only []
  rw [get_snoc_eq]
  by_cases hnm : (decide (hh = h') && ee.same e') = true
  · by_cases hc : 0 < (identState (fun j => evs[j]?) l h' e' w evs.length).1
    · simp only [hnm, eq_self_iff_true, ite_true, if_pos hc]
    · simp only [hnm, eq_self_iff_true, ite_true, if_neg hc]
  · have hnf : (decide (hh = h') && ee.same e') = false := by
      rw [← Bool.not_eq_true]; exact hnm
    simp only [hnf, Bool.false_eq_true, ite_false]
theorem identAlive_snoc_crashlike {evs : List Ev} {e : Ev} {l : Loc} {h' : Handle} {e' : Event} {w : Nat}
    (hc : e = .crash ∨ ∃ d, e = .resetDev d) :
    identAlive (fun j => (evs ++ [e])[j]?) l h' e' w (evs.length + 1) = false := by
  unfold identAlive
  rw [identState_succ]
  unfold identStep
  dsimp only []
  rw [get_snoc_eq]
  rcases hc with rfl | ⟨d, rfl⟩ <;> rfl
theorem identAlive_of_all {event : Nat → Option Ev} {l : Nat} {h : Handle} {e : Event} {w u : Nat}
    (hev : event w = some (.devWrite h e)) (hw : w < u)
    (hall : ∀ k, w < k → k < u → identAlive event l h e w (k + 1) = true) :
    identAlive event l h e w u = true := by
  cases hb : identAlive event l h e w u with
  | true => rfl
  | false =>
    obtain ⟨k, hk1, hk2, hk3⟩ := identAlive_false_exists hev hw hb
    rw [hall k hk1 hk2] at hk3
    cases hk3

end Gabbro.Core.AB
