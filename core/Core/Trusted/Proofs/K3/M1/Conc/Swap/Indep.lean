module

public import Core.Trusted.Axiomatic.IdealB
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Untimed
public import Core.Trusted.Proofs.Ideal.LawfulB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The independence relation for swapping a tick leftwards over a foreign event
  (assignment K3-W6b r4): the tick `t` of context `c` may cross the preceding
  event `f` exactly when `f` is not a crash, is not of context `c` (in
  particular not the tick's own effect), does not spawn `c` (which would
  happen-before the tick by `Sw`), and does not preempt `c` (after which the
  victim produces no tick before a crash). The reverse happens-before is
  impossible in any case, since happens-before follows the indices
  (`WellFormed.hbForward`). A tick sets no timing cell and is read by no index
  fold the programs use (`cellsAt`, `heldList`, `AuthIdx`, `ReadValue`,
  `timelineBefore` in a clock read): in the executions of `p_spawnjoin` and
  `p_preempt` there is no access, allocation, lock, clock or take, and the
  sends carry no authority, so the only fold a tick move changes is the timing
  state at the tick itself, whose value the moved tick's new duration reads.
  Two touches at one timing cell are the obstruction (see `CexBadSwap`): they
  keep their order here, since only ticks move.
-/

/-- A foreign event `f` immediately before a tick `t` is independent of the
    tick: different contexts, no crash, no spawn of the tick's context, and no
    preemption of the tick's context by `f`. -/
def TickSwapIndep (f t : Ev) : Prop :=
  f.ctx ≠ t.ctx ∧ f ≠ .crash ∧
  (∀ c₀ c' d, f = .spawn c₀ c' d → c' ≠ t.ctx) ∧
  (∀ c₀ c' hs shp, f = .preempt c₀ c' hs shp → c' ≠ t.ctx)

/-- The tick's context at a tick-shaped event is its acting context, and the
    independence conditions hold of a foreign event against it. -/
theorem tickSwapIndep_ctx {f : Ev} {c d : Nat} {rd : Bool} (h : TickSwapIndep f (.tick c d rd)) :
    f.ctx ≠ c ∧ f ≠ .crash ∧ (∀ c₀ c' dd, f = .spawn c₀ c' dd → c' ≠ c) ∧
      (∀ c₀ c' hs shp, f = .preempt c₀ c' hs shp → c' ≠ c) := h

/-- Swapping a tick with the foreign event before it permutes the untimed
    lists. -/
theorem tickSwap_perm_map_untimed {pre : List Ev} {f t t' : Ev}
    (ht : t'.untimed = t.untimed) :
    ((pre ++ [f, t]).map Ev.untimed).Perm ((pre ++ [t', f]).map Ev.untimed) := by
  simp only [List.map_append, List.map_cons, List.map_nil, ht]
  exact List.Perm.append_left _ (List.Perm.swap t.untimed f.untimed [])

/-- The per-context untimed filters of a tick swap agree, when the two events
    act in different contexts. -/
theorem tickSwap_filter_map_untimed {pre : List Ev} {f t t' : Ev} {c : Ctx}
    (hctx : f.ctx ≠ t.ctx) (ht : t'.untimed = t.untimed) :
    ((pre ++ [f, t]).filter (fun e => e.ctx == c)).map Ev.untimed =
      ((pre ++ [t', f]).filter (fun e => e.ctx == c)).map Ev.untimed := by
  have htctx : t'.ctx = t.ctx := by
    rw [← ctx_untimed t', ← ctx_untimed t, ht]
  have ht2' : (t'.ctx == c) = (t.ctx == c) := by rw [htctx]
  cases hf : f.ctx == c <;> cases ht2 : t.ctx == c
  · simp only [List.filter_append, List.filter_cons, List.filter_nil, hf, ht2, ht2',
      Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, ht,
      List.append_nil, List.nil_append]
  · simp only [List.filter_append, List.filter_cons, List.filter_nil, hf, ht2, ht2',
      Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, ht,
      List.append_nil, List.nil_append]
  · simp only [List.filter_append, List.filter_cons, List.filter_nil, hf, ht2, ht2',
      Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, ht,
      List.append_nil, List.nil_append]
  · exfalso
    have h1 : f.ctx = c := by
      rw [← beq_iff_eq]
      exact hf
    have h2 : t.ctx = c := by
      rw [← beq_iff_eq]
      exact ht2
    exact hctx (h1.trans h2.symm)

/-- The share predicate of a tick is false, so a tick swap does not change
    `sharedIn` of the prefix. -/
theorem sharedIn_tickSwap {pre : List Ev} {f t t' : Ev} {b : Nat}
    (ht : ∀ b, sharedPred b t' = sharedPred b t) :
    sharedIn (pre ++ [f, t]) b = sharedIn (pre ++ [t', f]) b := by
  have e1 : ∀ l : List Ev, sharedIn l b = l.any (sharedPred b) := fun _ => rfl
  rw [e1, e1]
  simp only [List.any_append, List.any_cons, List.any_nil, ht b, Bool.or_false]
  cases h1 : sharedPred b f <;> cases h2 : sharedPred b t <;>
    cases h3 : pre.any (sharedPred b) <;> rfl

/-- `sharedIn` is unchanged by permuting the list. -/
theorem sharedIn_perm {l₁ l₂ : List Ev} (h : l₁.Perm l₂) (b : Nat) :
    sharedIn l₁ b = sharedIn l₂ b := by
  have e1 : ∀ l : List Ev, sharedIn l b = l.any (sharedPred b) := fun _ => rfl
  rw [e1, e1]
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg _ ih
  | swap x y l =>
      simp only [List.any_cons]
      cases h1 : sharedPred b x <;> cases h2 : sharedPred b y <;>
        cases h3 : l.any (sharedPred b) <;> rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Visibility after a list depends on the list only through `sharedIn`, and
    on the event only through its untimed image. -/
theorem visibleAfter_eq_of_sharedIn {l l' : List Ev} {e e' : Ev}
    (h : ∀ b, sharedIn l b = sharedIn l' b) (he : e.untimed = e'.untimed)
    (dur : Option (Nat × Nat)) :
    visibleAfter dur l e = visibleAfter dur l' e' := by
  cases e <;> cases e' <;> simp only [Ev.untimed, visibleAfter, ↓reduceCtorEq] at he ⊢ <;>
    first
      | rfl
      | (have ho := congrArg (fun s : Ev => match s with
            | .access _ ev _ _ => ev.order | _ => Order.na) he;
          have hl := congrArg (fun s : Ev => match s with
            | .access _ ev _ _ => ev.loc | _ => 0) he;
          have hk := congrArg (fun s : Ev => match s with
            | .access _ ev _ _ => ev.kind | _ => AccessKind.read) he;
          have hb := congrArg (fun s : Ev => match s with
            | .access h _ _ _ => h.base | .alloc _ b _ _ _ _ _ _ _ _ _ => b
            | .free _ h _ _ => h.base | .erase _ h => h.base | .quarantine _ h shp => h.base
            | .revoke _ h shp => h.base | .protect _ h => h.base | .wrap _ _ d => d | _ => 0) he;
          have hb1 := congrArg (fun s : Ev => match s with
            | .ctEq _ a _ _ _ _ => a.base | _ => 0) he;
          have hb2 := congrArg (fun s : Ev => match s with
            | .ctEq _ _ b _ _ _ => b.base | _ => 0) he;
          have hk1 := congrArg (fun s : Ev => match s with
            | .crypto _ k _ _ _ _ _ => k.base | _ => 0) he;
          have hn := congrArg (fun s : Ev => match s with
            | .crypto _ _ n _ _ _ _ => n | _ => none) he;
          dsimp only [] at ho hl hk hb hb1 hb2 hk1 hn;
          simp only [ho, hl, hk, hb, hb1, hb2, hk1, hn, h])
      | (have hc := congrArg (fun s : Ev => match s with
            | .tick _ _ rd => rd | _ => false) he;
          dsimp only [] at hc;
          simp only [hc])

/-- Shownness depends on the prefix list only through `sharedIn`, and on the
    event only through its untimed image. -/
theorem shown_eq_of_sharedIn {l l' : List Ev} {e e' : Ev}
    (h : ∀ b, sharedIn l b = sharedIn l' b) (he : e.untimed = e'.untimed)
    (outside : Ctx → Bool) (dur : Option (Nat × Nat)) :
    e.shown outside dur l = e'.shown outside dur l' := by
  have hof : e.ofEnv outside = e'.ofEnv outside := by
    rw [← ofEnv_untimed e, ← ofEnv_untimed e', he]
  have hvis : visibleAfter dur l e = visibleAfter dur l' e' :=
    visibleAfter_eq_of_sharedIn h he dur
  cases e <;> cases e' <;> simp only [Ev.untimed, Ev.shown, ↓reduceCtorEq] at he ⊢ <;>
    simp only [hof, hvis]

/-- Appending a tick swap inside a prefix does not change the shown flag of a
    later event whose untimed image is fixed. -/
theorem shown_tickSwap {pre suf : List Ev} {f t t' e e' : Ev}
    (ht : ∀ b, sharedPred b t' = sharedPred b t) (he : e.untimed = e'.untimed)
    (outside : Ctx → Bool) (dur : Option (Nat × Nat)) :
    e.shown outside dur (pre ++ [f, t] ++ suf) =
      e'.shown outside dur (pre ++ [t', f] ++ suf) := by
  apply shown_eq_of_sharedIn _ he outside dur
  intro b
  have e1 : ∀ l : List Ev, sharedIn l b = l.any (sharedPred b) := fun _ => rfl
  rw [e1, e1]
  simp only [List.append_assoc, List.any_append, List.any_cons, List.any_nil, ht b]
  cases h1 : sharedPred b f <;> cases h2 : sharedPred b t <;>
    cases h3 : pre.any (sharedPred b) <;> cases h4 : suf.any (sharedPred b) <;> rfl

end Gabbro.Core.Goal.M1
