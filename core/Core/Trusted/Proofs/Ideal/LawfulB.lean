module

public import Core.Trusted.Axiomatic.IdealB
import Mathlib.Tactic.IntervalCases

/- The laws of machine B under its untimed end-state equivalence: permutation and per-context
   equality of untimed events, with continuations transported event for event. -/

@[expose] public section

namespace Gabbro.Core.IdealRun

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Untiming an event does not change its context. -/
theorem ctx_untimed (e : Ev) : e.untimed.ctx = e.ctx := by
  cases e <;> rfl

/-- Untiming an event does not change whether it is the environment's. -/
theorem ofEnv_untimed {outside : Ctx → Bool} (e : Ev) :
    e.untimed.ofEnv outside = e.ofEnv outside := by
  cases e <;> rfl

/-- The share predicate of `sharedIn`, named once so that rewriting at its applications matches
    syntactically (matches inlined from other definitions compile to different auxiliaries). -/
def sharedPred (b : Nat) (e : Ev) : Bool :=
  match e with
  | .share _ _ hh => hh.base == b
  | .grant _ _ hh _ => hh.base == b
  | .preempt _ _ hs => hs.any (fun hh => hh.base == b)
  | _ => false

/-- The share predicate of `sharedIn` reads only the untimed event. -/
theorem sharedPred_untimed (b : Nat) (e : Ev) : sharedPred b e.untimed = sharedPred b e := by
  cases e <;> rfl

/-- `sharedIn` depends only on the untimed lists. -/
theorem sharedIn_eq_of_map_untimed {l l' : List Ev} (h : l.map Ev.untimed = l'.map Ev.untimed)
    (b : Nat) : sharedIn l b = sharedIn l' b := by
  have e1 : sharedIn l b = l.any (sharedPred b) := rfl
  have e2 : sharedIn l' b = l'.any (sharedPred b) := rfl
  rw [e1, e2]
  induction l generalizing l' with
  | nil =>
      cases l' with
      | nil => rfl
      | cons e' l' => simp only [List.map_cons, List.map_nil] at h; cases h
  | cons e l ih =>
      cases l' with
      | nil => simp only [List.map_cons, List.map_nil] at h; cases h
      | cons e' l' =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨he, ht⟩ := h
          have hhead : sharedPred b e = sharedPred b e' := by
            rw [← sharedPred_untimed b e, ← sharedPred_untimed b e', he]
          have et1 : sharedIn l b = l.any (sharedPred b) := rfl
          have et2 : sharedIn l' b = l'.any (sharedPred b) := rfl
          simp only [List.any_cons, hhead, ih ht et1 et2]

/-- A take-while scan followed by `any` depends only on the untimed lists, for predicates that
    read only the untimed event. -/
theorem takeWhile_any_eq_of_map_untimed {p q : Ev → Bool}
    (hp : ∀ e, p e.untimed = p e) (hq : ∀ e, q e.untimed = q e) :
    ∀ {r r' : List Ev}, r.map Ev.untimed = r'.map Ev.untimed →
      (r.takeWhile p).any q = (r'.takeWhile p).any q := by
  intro r r' h
  induction r generalizing r' with
  | nil =>
      cases r' with
      | nil => rfl
      | cons e' r' => simp only [List.map_cons, List.map_nil] at h; cases h
  | cons e r ih =>
      cases r' with
      | nil => simp only [List.map_cons, List.map_nil] at h; cases h
      | cons e' r' =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨he, ht⟩ := h
          have hpe : p e' = p e := by rw [← hp e', ← he, hp e]
          have hqe : q e = q e' := by rw [← hq e, he, hq e']
          by_cases hpt : p e = true
          · have hpt' : p e' = true := by rw [hpe]; exact hpt
            simp only [List.takeWhile_cons, hpt, hpt', ↓reduceIte,
              List.any_cons, hqe, ih ht]
          · have hpe2 : p e = false := by
              cases h2 : p e with
              | false => rfl
              | true => exact absurd h2 hpt
            have hpt' : p e' = false := by rw [hpe]; exact hpe2
            simp only [List.takeWhile_cons, hpe2, hpt', Bool.false_eq_true, ↓reduceIte, List.any_nil]

/-- One step of the backward scan reads only the untimed event. -/
theorem arrivedStep_untimed (c : Ctx) (st : Nat × Bool × Bool) (e : Ev) :
    arrivedStep c st e = arrivedStep c st e.untimed := by
  obtain ⟨m, a, b⟩ := st
  cases e <;> rcases m with _ | _ | _ | m <;> rfl

/-- A fold of `arrivedStep` agrees on lists with equal untimed readings. -/
theorem foldl_arrivedStep_eq (c : Ctx) : ∀ {l l' : List Ev},
    l.map Ev.untimed = l'.map Ev.untimed → ∀ st,
      l.foldl (arrivedStep c) st = l'.foldl (arrivedStep c) st := by
  intro l
  induction l with
  | nil =>
      intro l' h st
      cases l' with
      | nil => rfl
      | cons e' l' => simp only [List.map_cons, List.map_nil] at h; cases h
  | cons e l ih =>
      intro l' h st
      cases l' with
      | nil => simp only [List.map_cons, List.map_nil] at h; cases h
      | cons e' l' =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨he, ht⟩ := h
          have hstep : arrivedStep c st e = arrivedStep c st e' := by
            rw [arrivedStep_untimed c st e, arrivedStep_untimed c st e', he]
          simp only [List.foldl_cons, hstep, ih ht]

/-- `arrivedSince` depends only on the untimed lists. -/
theorem arrivedSince_eq_of_map_untimed {l l' : List Ev}
    (h : l.map Ev.untimed = l'.map Ev.untimed) (c : Ctx) :
    arrivedSince l c = arrivedSince l' c := by
  have hrev : l.reverse.map Ev.untimed = l'.reverse.map Ev.untimed := by
    rw [List.map_reverse, List.map_reverse, h]
  exact congrArg Prod.fst (congrArg Prod.snd (foldl_arrivedStep_eq c hrev (0, false, false)))

/-- Visibility after a list depends only on the untimed lists and the untimed event. -/
theorem visibleAfter_eq_of_map_untimed {l l' : List Ev} {e e' : Ev}
    (h : l.map Ev.untimed = l'.map Ev.untimed) (he : e.untimed = e'.untimed)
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
            | .access h _ _ _ => h.base | _ => 0) he;
          dsimp only [] at ho hl hk hb;
          simp only [ho, hl, hk, hb, sharedIn_eq_of_map_untimed h])
      | (have hc := congrArg (fun s : Ev => match s with
            | .tick c _ => c | _ => 0) he;
          dsimp only [] at hc;
          simp only [hc, arrivedSince_eq_of_map_untimed h])

/-- Shownness depends only on the untimed lists and the untimed event. -/
theorem shown_eq_of_map_untimed {l l' : List Ev} {e e' : Ev}
    (h : l.map Ev.untimed = l'.map Ev.untimed) (he : e.untimed = e'.untimed)
    (outside : Ctx → Bool) (dur : Option (Nat × Nat)) :
    e.shown outside dur l = e'.shown outside dur l' := by
  have hof : e.ofEnv outside = e'.ofEnv outside := by
    rw [← ofEnv_untimed e, ← ofEnv_untimed e', he]
  have hvis : visibleAfter dur l e = visibleAfter dur l' e' :=
    visibleAfter_eq_of_map_untimed h he dur
  cases e <;> cases e' <;> simp only [Ev.untimed, Ev.shown, ↓reduceCtorEq] at he ⊢ <;>
    simp only [hof, hvis]

/-- The untimed suffix taken from two continuations of one another agrees. -/
theorem taken_map_untimed_eq {x y : Execution} {a b : List Ev}
    (h : ∀ k, (y.event (b.length + k)).map Ev.untimed = (x.event (a.length + k)).map Ev.untimed) :
    ∀ k, ((List.range k).filterMap (fun j => y.event (b.length + j))).map Ev.untimed =
      ((List.range k).filterMap (fun j => x.event (a.length + j))).map Ev.untimed := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk := h k
      cases hyv : y.event (b.length + k) <;> cases hxv : x.event (a.length + k) <;>
        simp only [hyv, hxv, Option.map_some, Option.map_none, Option.some.injEq,
          ↓reduceCtorEq] at hk <;>
        simp only [List.range_succ, List.filterMap_append, List.map_append, ih,
          List.filterMap_cons, List.filterMap_nil, List.nil_append, hyv, hxv,
          Option.map_some, Option.map_none, Option.toList_some, List.map_cons,
          List.map_nil] <;>
        first | rfl | rw [hk]

/-- Appending one event and then taking a suffix is, untimed, taking the suffix after the
    appended event. -/
theorem prefix_map_untimed_succ {a : List Ev} {f : Nat → Option Ev} {e : Ev}
    (hf0 : (f 0).map Ev.untimed = some e.untimed) :
    ∀ k, ((a ++ [e]) ++ (List.range k).filterMap (fun j => f (1 + j))).map Ev.untimed =
      (a ++ (List.range (k + 1)).filterMap f).map Ev.untimed := by
  intro k
  induction k with
  | zero =>
      cases hf0' : f 0 with
      | none => simp only [hf0', Option.map_none, ↓reduceCtorEq] at hf0
      | some b =>
          simp only [hf0', Option.map_some, Option.some.injEq] at hf0
          simp only [List.range_zero, List.range_succ, List.filterMap_append, List.filterMap_cons,
            List.filterMap_nil, List.map_append, List.map_cons, List.map_nil, List.append_nil,
            List.nil_append, hf0', hf0]
  | succ k ih =>
      have h1 : ((a ++ [e]) ++ (List.range (k + 1)).filterMap (fun j => f (1 + j))).map Ev.untimed =
          ((a ++ [e]) ++ (List.range k).filterMap (fun j => f (1 + j))).map Ev.untimed ++
            ((f (1 + k)).map Ev.untimed).toList := by
        cases hf1 : f (1 + k) <;>
          simp only [hf1, List.range_succ, List.filterMap_append, List.map_append, ← Option.toList_map,
          List.filterMap_cons, List.filterMap_nil, List.nil_append, List.append_assoc, Option.map_none, Option.map_some, Option.toList_some, List.map_cons, List.map_nil, Option.toList]
      have h2 : (a ++ (List.range (k + 2)).filterMap f).map Ev.untimed =
          (a ++ (List.range (k + 1)).filterMap f).map Ev.untimed ++
            ((f (k + 1)).map Ev.untimed).toList := by
        cases hf1 : f (k + 1) <;>
          simp only [hf1, List.range_succ, List.filterMap_append, List.map_append, ← Option.toList_map,
          List.filterMap_cons, List.filterMap_nil, List.nil_append, List.append_assoc, Option.map_none, Option.map_some, Option.toList_some, List.map_cons, List.map_nil, Option.toList]
      rw [h1, h2, ih, Nat.add_comm 1 k]

/-- Continuation transport composes. -/
theorem continuesUntimed_trans {E : Execution → Prop} {outside : Ctx → Bool}
    {dur : Option (Nat × Nat)} {a b c : List Ev}
    (hab : ContinuesUntimed E outside dur a b) (hbc : ContinuesUntimed E outside dur b c) :
    ContinuesUntimed E outside dur a c := by
  intro x hx hxstart
  obtain ⟨y, hyE, hystart, hsuf1, hshown1⟩ := hab x hx hxstart
  obtain ⟨z, hzE, hzstart, hsuf2, hshown2⟩ := hbc y hyE hystart
  refine ⟨z, hzE, hzstart, fun k => (hsuf2 k).trans (hsuf1 k), ?_⟩
  intro k e e' hxe hze
  have hsuf1k := hsuf1 k
  cases hyv : y.event (b.length + k) with
  | none =>
      simp only [hyv, Option.map_none] at hsuf1k
      rw [hxe] at hsuf1k
      simp only [Option.map_some] at hsuf1k
      cases hsuf1k
  | some yv =>
      exact (hshown2 k yv e' hyv hze).trans (hshown1 k e yv hxe hyv)

/-- Machine B is lawful: its equivalence (permutation and per-context equality of untimed events,
    with untimed continuations and shown flags transported) is reflexive, symmetric and transitive,
    it preserves being at the end of a unit and continues to an equivalent successor, and forced
    exits and crashes are visible. -/
theorem implB_lawful {E : Execution → Prop} {outside : Ctx → Bool} {dur : Option (Nat × Nat)} :
    (implB E outside dur).Lawful := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ⟨List.Perm.refl _, fun c => rfl,
      fun x hx h => ⟨x, hx, h, fun k => rfl, fun k e e' h1 h2 => by
        rw [h1] at h2; cases h2; rfl⟩,
      fun x hx h => ⟨x, hx, h, fun k => rfl, fun k e e' h1 h2 => by
        rw [h1] at h2; cases h2; rfl⟩⟩
  · intro a b h
    exact ⟨h.1.symm, fun c => (h.2.1 c).symm, h.2.2.2, h.2.2.1⟩
  · intro a b c h₁ h₂
    exact ⟨h₁.1.trans h₂.1, fun d => (h₁.2.1 d).trans (h₂.2.1 d),
      continuesUntimed_trans h₁.2.2.1 h₂.2.2.1, continuesUntimed_trans h₂.2.2.2 h₁.2.2.2⟩
  · intro a b c h hd l u hs ha
    change List Ev at a b
    obtain ⟨e2, x2, hx2, hst2, rfl, rfl⟩ := hs
    have hstartb : x2.StartsWithUntimed b := by
      intro i hi
      have h2 := hst2 i (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [List.getElem?_append_left hi] at h2
    obtain ⟨y, hyE, hystart, hsuf, hshown⟩ := h.2.2.2 x2 hx2 hstartb
    have hsuf0 := hsuf 0
    simp only [Nat.add_zero] at hsuf0
    have hx2map : (x2.event (b.length)).map Ev.untimed = some e2.untimed := by
      have h2 := hst2 b.length (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [List.getElem?_append_right (l₁ := b) (i := b.length) (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.map_some] at h2
    have hyev : (y.event (a.length)).map Ev.untimed = some e2.untimed := hsuf0.trans hx2map
    cases hev : y.event (a.length) with
    | none => simp only [hev, Option.map_none, hx2map, ↓reduceCtorEq] at hyev
    | some e1 =>
        have huntimed : e1.untimed = e2.untimed := by
          rw [hev] at hyev
          exact Option.some.inj hyev
        cases hev2 : x2.event (b.length) with
        | none => simp only [hev2, Option.map_none, ↓reduceCtorEq] at hx2map
        | some e2' =>
            have h2u : e2'.untimed = e2.untimed := by
              rw [hev2] at hx2map
              exact Option.some.inj hx2map
            have hshown' : e2'.shown outside dur b = e2.shown outside dur b :=
              shown_eq_of_map_untimed (l := b) (l' := b) rfl h2u outside dur
            have hshown2 := hshown 0 e2' e1 (by simpa only [Nat.add_zero] using hev2) (by simpa only [Nat.add_zero] using hev)
            simp only [List.range_zero, List.filterMap_nil, List.append_nil] at hshown2
            have hshown_eq : e1.shown outside dur a = e2.shown outside dur b :=
              hshown2.trans hshown'
            have hstart2 : y.StartsWithUntimed (a ++ [e1]) := by
              intro i hi
              by_cases hi2 : i < a.length
              · have h3 := hystart i hi2
                rw [List.getElem?_append_left hi2]; exact h3
              · have hi3 : i = a.length := by
                  simp only [List.length_append, List.length_singleton] at hi; omega
                subst hi3
                rw [hev]
                simp only [List.getElem?_append_right (l₁ := a) (i := a.length) (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.map_some]
            exact hd _ _ ⟨e1, y, hyE, hstart2, rfl, by rw [← huntimed, ← hshown_eq]⟩ ha
  · intro a b l h u hs
    change List Ev at a b u
    obtain ⟨e, x, hx, hst, rfl, rfl⟩ := hs
    have hstarta : x.StartsWithUntimed a := by
      intro i hi
      have h2 := hst i (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [List.getElem?_append_left hi] at h2
    obtain ⟨y, hyE, hystart, hsuf, hshown⟩ := h.2.2.1 x hx hstarta
    have hsuf0 := hsuf 0
    simp only [Nat.add_zero] at hsuf0
    have hxmap : (x.event (a.length)).map Ev.untimed = some e.untimed := by
      have h2 := hst a.length (by simp only [List.length_append, List.length_singleton]; omega)
      rwa [List.getElem?_append_right (l₁ := a) (i := a.length) (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.map_some] at h2
    have hyev : (y.event (b.length)).map Ev.untimed = some e.untimed := hsuf0.trans hxmap
    cases hev : y.event (b.length) with
    | none => simp only [hev, Option.map_none, ↓reduceCtorEq] at hyev
    | some e2 =>
        have huntimed : e2.untimed = e.untimed := by
          rw [hev] at hyev
          exact Option.some.inj hyev
        cases hevx : x.event (a.length) with
        | none => simp only [hevx, Option.map_none, ↓reduceCtorEq] at hxmap
        | some e' =>
            have h2 : e'.untimed = e.untimed := by
              rw [hevx] at hxmap
              exact Option.some.inj hxmap
            have hshown' : e'.shown outside dur a = e.shown outside dur a :=
              shown_eq_of_map_untimed (l := a) (l' := a) rfl h2 outside dur
            have hshown2 := hshown 0 e' e2 (by simpa only [Nat.add_zero] using hevx) (by simpa only [Nat.add_zero] using hev)
            simp only [List.range_zero, List.filterMap_nil, List.append_nil] at hshown2
            have hshown_eq : e2.shown outside dur b = e.shown outside dur a :=
              hshown2.trans hshown'
            have hstart2 : y.StartsWithUntimed (b ++ [e2]) := by
              intro i hi
              by_cases hi2 : i < b.length
              · have h3 := hystart i hi2
                rw [List.getElem?_append_left hi2]; exact h3
              · have hi3 : i = b.length := by
                  simp only [List.length_append, List.length_singleton] at hi; omega
                subst hi3
                rw [hev]
                simp only [List.getElem?_append_right (l₁ := b) (i := b.length) (le_refl _), Nat.sub_self,
                  List.getElem?_cons_zero, Option.map_some]
            refine ⟨_, b ++ [e2], rfl, ⟨e2, y, hyE, hstart2, rfl, ?_⟩, ?_, rfl⟩
            · simp only [← huntimed, ← hshown_eq]
            · refine ⟨?_, ?_, ?_, ?_⟩
              · simp only [List.map_append, List.map_cons, List.map_nil, huntimed]
                exact List.Perm.append h.1.symm (List.Perm.refl _)
              · intro d
                have hctx : e2.ctx = e.ctx := by
                  rw [← ctx_untimed e2, ← ctx_untimed e, huntimed]
                by_cases hc2 : e2.ctx == d
                · have hc : e.ctx == d := by rw [← hctx]; exact hc2
                  simp only [List.filter_append, List.map_append, List.filter_cons,
                    List.filter_nil, hc2, hc, ↓reduceIte, List.map_cons, List.map_nil, huntimed]
                  exact congrArg (· ++ [e.untimed]) (h.2.1 d).symm
                · have hc : ¬(e.ctx == d) := by
                    intro hcc; apply hc2; rw [hctx]; exact hcc
                  simp only [List.filter_append, List.map_append, List.filter_cons,
                    List.filter_nil, hc2, hc, Bool.false_eq_true, ↓reduceIte, List.map_cons,
                    List.map_nil, List.append_nil]
                  (try exact (h.2.1 d).symm)
              · intro x' hx' hxstart'
                obtain ⟨y', hyE', hystart', hsuf', hshown'⟩ := h.2.2.2 x' hx' (by
                  intro i hi
                  have h3 := hxstart' i (by
                    simp only [List.length_append, List.length_singleton]; omega)
                  rwa [List.getElem?_append_left hi] at h3)
                refine ⟨y', hyE', ?_, ?_, ?_⟩
                · intro i hi
                  by_cases hi2 : i < a.length
                  · have h3 := hystart' i hi2
                    rw [List.getElem?_append_left hi2]; exact h3
                  · have hi3 : i = a.length := by
                      simp only [List.length_append, List.length_singleton] at hi; omega
                    subst hi3
                    have hsuf0' := hsuf' 0
                    simp only [Nat.add_zero] at hsuf0'
                    have hx'map : (x'.event (b.length)).map Ev.untimed = some e2.untimed := by
                      have h2 := hxstart' b.length (by
                        simp only [List.length_append, List.length_singleton]; omega)
                      rwa [List.getElem?_append_right (l₁ := b) (i := b.length) (le_refl _), Nat.sub_self,
                        List.getElem?_cons_zero, Option.map_some] at h2
                    have hyev' : (y'.event (a.length)).map Ev.untimed = some e.untimed :=
                      (hsuf0'.trans hx'map).trans (congrArg some huntimed)
                    cases hev' : y'.event (a.length) with
                    | none => simp only [hev', Option.map_none, ↓reduceCtorEq] at hyev'
                    | some e3 =>
                        have h3 : e3.untimed = e.untimed := by
                          rw [hev'] at hyev'; exact Option.some.inj hyev'
                        simp only [List.getElem?_append_right (l₁ := a) (i := a.length) (le_refl _), Nat.sub_self,
                          List.getElem?_cons_zero, Option.map_some, h3]
                · intro k
                  have hk := hsuf' (k + 1)
                  simp only [List.length_append, List.length_singleton, Nat.add_assoc] at hk ⊢
                  rw [Nat.add_comm 1 k]
                  exact hk
                · intro k e3 e3' hx3 hy3
                  simp only [List.length_append, List.length_singleton] at hx3 hy3
                  rw [show b.length + 1 + k = b.length + (k + 1) from by omega] at hx3
                  rw [show a.length + 1 + k = a.length + (k + 1) from by omega] at hy3
                  have hshown'' := hshown' (k + 1) e3 e3' hx3 hy3
                  have hf0y : ((fun j => y'.event (a.length + j)) 0).map Ev.untimed =
                      some e.untimed := by
                    simp only [Nat.add_zero]
                    have hsuf0' := hsuf' 0
                    simp only [Nat.add_zero] at hsuf0'
                    have hx'map : (x'.event (b.length)).map Ev.untimed = some e2.untimed := by
                      have h2 := hxstart' b.length (by
                        simp only [List.length_append, List.length_singleton]; omega)
                      rwa [List.getElem?_append_right (l₁ := b) (i := b.length) (le_refl _), Nat.sub_self,
                        List.getElem?_cons_zero, Option.map_some] at h2
                    rw [hsuf0', hx'map]
                    simp only [huntimed]
                  have hf0x : ((fun j => x'.event (b.length + j)) 0).map Ev.untimed =
                      some e2.untimed := by
                    simp only [Nat.add_zero]
                    have h2 := hxstart' b.length (by
                      simp only [List.length_append, List.length_singleton]; omega)
                    rwa [List.getElem?_append_right (l₁ := b) (i := b.length) (le_refl _), Nat.sub_self,
                      List.getElem?_cons_zero, Option.map_some] at h2
                  have hprefy := prefix_map_untimed_succ (a := a)
                    (f := fun j => y'.event (a.length + j)) (e := e) hf0y k
                  have hprefx := prefix_map_untimed_succ (a := b)
                    (f := fun j => x'.event (b.length + j)) (e := e2) hf0x k
                  simp only [List.length_append, List.length_singleton, Nat.add_assoc] at hprefy hprefx ⊢
                  exact (shown_eq_of_map_untimed hprefy rfl outside dur).trans
                    (hshown''.trans (shown_eq_of_map_untimed hprefx.symm rfl outside dur))
              · intro x' hx' hxstart'
                obtain ⟨y', hyE', hystart', hsuf', hshown'⟩ := h.2.2.1 x' hx' (by
                  intro i hi
                  have h3 := hxstart' i (by
                    simp only [List.length_append, List.length_singleton]; omega)
                  rwa [List.getElem?_append_left hi] at h3)
                refine ⟨y', hyE', ?_, ?_, ?_⟩
                · intro i hi
                  by_cases hi2 : i < b.length
                  · have h3 := hystart' i hi2
                    rw [List.getElem?_append_left hi2]; exact h3
                  · have hi3 : i = b.length := by
                      simp only [List.length_append, List.length_singleton] at hi; omega
                    subst hi3
                    have hsuf0' := hsuf' 0
                    simp only [Nat.add_zero] at hsuf0'
                    have hx'map : (x'.event (a.length)).map Ev.untimed = some e.untimed := by
                      have h2 := hxstart' a.length (by
                        simp only [List.length_append, List.length_singleton]; omega)
                      rwa [List.getElem?_append_right (l₁ := a) (i := a.length) (le_refl _), Nat.sub_self,
                        List.getElem?_cons_zero, Option.map_some] at h2
                    have hyev' : (y'.event (b.length)).map Ev.untimed = some e2.untimed :=
                      (hsuf0'.trans hx'map).trans (congrArg some huntimed.symm)
                    cases hev' : y'.event (b.length) with
                    | none => simp only [hev', Option.map_none, ↓reduceCtorEq] at hyev'
                    | some e3 =>
                        have h3 : e3.untimed = e2.untimed := by
                          rw [hev'] at hyev'; exact Option.some.inj hyev'
                        simp only [List.getElem?_append_right (l₁ := b) (i := b.length) (le_refl _), Nat.sub_self,
                          List.getElem?_cons_zero, Option.map_some, h3]
                · intro k
                  have hk := hsuf' (k + 1)
                  simp only [List.length_append, List.length_singleton, Nat.add_assoc] at hk ⊢
                  rw [Nat.add_comm 1 k]
                  exact hk
                · intro k e3 e3' hx3 hy3
                  simp only [List.length_append, List.length_singleton] at hx3 hy3
                  rw [show a.length + 1 + k = a.length + (k + 1) from by omega] at hx3
                  rw [show b.length + 1 + k = b.length + (k + 1) from by omega] at hy3
                  have hshown'' := hshown' (k + 1) e3 e3' hx3 hy3
                  have hf0y : ((fun j => y'.event (b.length + j)) 0).map Ev.untimed =
                      some e2.untimed := by
                    simp only [Nat.add_zero]
                    have hsuf0' := hsuf' 0
                    simp only [Nat.add_zero] at hsuf0'
                    have hx'map : (x'.event (a.length)).map Ev.untimed = some e.untimed := by
                      have h2 := hxstart' a.length (by
                        simp only [List.length_append, List.length_singleton]; omega)
                      rwa [List.getElem?_append_right (l₁ := a) (i := a.length) (le_refl _), Nat.sub_self,
                        List.getElem?_cons_zero, Option.map_some] at h2
                    rw [hsuf0', hx'map]
                    simp only [huntimed]
                  have hf0x : ((fun j => x'.event (a.length + j)) 0).map Ev.untimed =
                      some e.untimed := by
                    simp only [Nat.add_zero]
                    have h2 := hxstart' a.length (by
                      simp only [List.length_append, List.length_singleton]; omega)
                    rwa [List.getElem?_append_right (l₁ := a) (i := a.length) (le_refl _), Nat.sub_self,
                      List.getElem?_cons_zero, Option.map_some] at h2
                  have hprefy := prefix_map_untimed_succ (a := b)
                    (f := fun j => y'.event (b.length + j)) (e := e2) hf0y k
                  have hprefx := prefix_map_untimed_succ (a := a)
                    (f := fun j => x'.event (a.length + j)) (e := e) hf0x k
                  simp only [List.length_append, List.length_singleton, Nat.add_assoc] at hprefy hprefx ⊢
                  exact (shown_eq_of_map_untimed hprefy rfl outside dur).trans
                    (hshown''.trans (shown_eq_of_map_untimed hprefx.symm rfl outside dur))
  · intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h
  · intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h

/-- Satisfiable: an answer arriving while an instruction is open stands in its unit — the send, the
answer after its effect, its tick and its touch group as one unit with the send as its visible step. -/
theorem implB_mid_grouping_erfuellbar :
    ∃ (x : Execution) (ls : List (Option (Ev × Bool))),
      IsUnit (implB (fun y => y = x) (fun _ => false) none) 0 [] ls
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
          Ev.touch 0 0 0] := by
  refine ⟨Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
      Ev.touch 0 0 0] (fun _ => 0) none,
    [some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed,
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []),
     some ((Ev.tick 0 1).untimed, (Ev.tick 0 1).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]),
     some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1]),
     some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩])], ?_⟩
  have h1 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step []
      (some ((Ev.send 0 ⟨0, 0, 0⟩ 0 false none).untimed,
        (Ev.send 0 ⟨0, 0, 0⟩ 0 false none).shown (fun _ => false) none []))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none] :=
    ⟨Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        simp only [List.length_append, List.length_singleton, List.length_nil] at hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h2 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]
      (some ((Ev.tick 0 1).untimed, (Ev.tick 0 1).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1] :=
    ⟨Ev.tick 0 1, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        simp only [List.length_append, List.length_singleton] at hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h3 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1]
      (some ((Ev.recv 0 ⟨0, 0, 0⟩).untimed, (Ev.recv 0 ⟨0, 0, 0⟩).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩] :=
    ⟨Ev.recv 0 ⟨0, 0, 0⟩, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        simp only [List.length_append, List.length_singleton] at hi
        interval_cases i <;> rfl, rfl, rfl⟩
  have h4 : (implB (fun y => y = Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
        Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none)
      (fun _ => false) none).step [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1,
        Ev.recv 0 ⟨0, 0, 0⟩]
      (some ((Ev.touch 0 0 0).untimed, (Ev.touch 0 0 0).shown (fun _ => false) none
        [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩]))
      [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
        Ev.touch 0 0 0] :=
    ⟨Ev.touch 0 0 0, Execution.ofList [Ev.send 0 ⟨0, 0, 0⟩ 0 false none,
      Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0] (fun _ => 0) none, rfl,
      fun i hi => by
        simp only [List.length_append, List.length_singleton] at hi
        interval_cases i <;> rfl, rfl, rfl⟩
  refine ⟨.cons h1 (Or.inl ⟨rfl, rfl⟩) (.cons h2 (Or.inl ⟨rfl, rfl⟩)
    (.cons h3 (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr rfl))⟩)
    (.cons h4 (Or.inl ⟨rfl, rfl⟩) (.nil _)))), List.cons_ne_nil _ _,
    ⟨1, VisCount.cons h1 (VisCount.cons h2 (VisCount.cons h3
      (VisCount.cons h4 (VisCount.nil _)))), Nat.le_refl _⟩, ?_⟩
  intro l u hs _
  obtain ⟨e, y, hy, hst, rfl, rfl⟩ := hs
  subst hy
  have h4i := hst 4 (by
    simp only [List.length_append, List.length_singleton]
    omega)
  have hget : ([Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1, Ev.recv 0 ⟨0, 0, 0⟩,
        Ev.touch 0 0 0] ++ [e])[4]? = some e := by
    rw [List.getElem?_append_right (l₁ := [Ev.send 0 ⟨0, 0, 0⟩ 0 false none, Ev.tick 0 1,
      Ev.recv 0 ⟨0, 0, 0⟩, Ev.touch 0 0 0]) (i := 4) (by decide)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  rw [hget] at h4i
  dsimp only [Execution.ofList] at h4i
  simp only [Option.map_none, Option.map_some] at h4i
  cases h4i

end Gabbro.Core.IdealRun
