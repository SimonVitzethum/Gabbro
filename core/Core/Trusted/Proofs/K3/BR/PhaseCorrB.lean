module

public import Core.Trusted.Proofs.K3.BR.ThreadTrimB

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.IdealRun

/-!
  The phase reached at a machine-B prefix is the phase the trimmed thread derivation of context
  `0` reaches (assignment K3-PB): the untimed prefix of an execution and its context-`0` events
  below the cut fold through the same phase steps, since the events in between (noise, write-backs)
  do not move the phase. Sorting lemmas for index lists support the identification of the two
  filtered lists.
-/

/-- The phase step does not see timing: untiming an event leaves its step unchanged. -/
theorem phaseStep_untimed (φ : BPhaseL) (e : Ev) : phaseStep φ e.untimed = phaseStep φ e := by
  cases e <;> cases φ <;> first
    | rfl
    | (rename_i c d rd; cases rd <;> rfl)

/-- The hardware flag does not see timing. -/
theorem ofHw_untimed (e : Ev) : e.untimed.ofHw = e.ofHw := by
  cases e <;> rfl

/-- The crash test on events, by constructor. -/
def crashB : Ev → Bool
  | .crash => true
  | .alloc .. => false | .free .. => false | .access .. => false | .send .. => false
  | .recv .. => false | .grant .. => false | .quarantine .. => false | .endCtx .. => false
  | .spawn .. => false | .join .. => false | .switchDomain .. => false | .clockRead .. => false
  | .crypto .. => false | .wrap .. => false | .lockAcquire .. => false | .lockRelease .. => false
  | .ask .. => false | .ctEq .. => false | .protect .. => false | .fence .. => false
  | .revoke .. => false | .erase .. => false | .mark .. => false | .require .. => false
  | .persist .. => false | .clause .. => false | .share .. => false | .fault .. => false
  | .lockWait .. => false | .tick .. => false | .touch .. => false | .spec .. => false
  | .noise .. => false | .writeBack .. => false | .glitch .. => false | .preempt .. => false
  | .allocFail .. => false | .devWrite .. => false | .drainDev .. => false | .flushDev .. => false

/-- The crash test does not see timing. -/
theorem crashB_untimed (e : Ev) : crashB e.untimed = crashB e := by
  cases e <;> rfl

/-- The context-`0` test of `EventsOf`: an event of context `0` that is no hardware event, or a
    crash. -/
def ctxCondB (e : Ev) : Bool := decide (e.ctx = 0 ∧ e.ofHw = false) || crashB e

/-- The context-`0` test reads exactly the `EventsOf` condition. -/
theorem ctxCondB_eq_true_iff (e : Ev) :
    ctxCondB e = true ↔ (e.ctx = 0 ∧ e.ofHw = false) ∨ e = .crash := by
  cases e <;> simp only [ctxCondB, crashB, Ev.ctx, Ev.ofHw, Bool.or_eq_true,
    decide_eq_true_eq, reduceCtorEq, or_false, false_or, true_or, or_true, and_true, true_and]

/-- The context-`0` test does not see timing. -/
theorem ctxCondB_untimed (e : Ev) : ctxCondB e.untimed = ctxCondB e := by
  show (decide (e.untimed.ctx = 0 ∧ e.untimed.ofHw = false) || crashB e.untimed) =
    (decide (e.ctx = 0 ∧ e.ofHw = false) || crashB e)
  rw [ctx_untimed, ofHw_untimed, crashB_untimed]

/-- Folding the phase step is unchanged by untiming every event. -/
theorem foldl_phaseStep_map_untimed (l : List Ev) (φ : BPhaseL) :
    (l.map Ev.untimed).foldl phaseStep φ = l.foldl phaseStep φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldl_cons, phaseStep_untimed, ih]

/-- Dropping events that never move the phase does not change the folded phase. -/
theorem foldl_phaseStep_filter_stay {P : Ev → Bool} :
    ∀ (l : List Ev), (∀ e ∈ l, P e = false → ∀ φ, phaseStep φ e = φ) → ∀ φ,
      l.foldl phaseStep φ = (l.filter P).foldl phaseStep φ := by
  intro l
  induction l with
  | nil => intro _ φ; rfl
  | cons a l ih =>
    intro hstay φ
    cases hPa : P a with
    | true =>
      rw [List.foldl_cons, List.filter_cons_of_pos (p := P) (a := a) hPa, List.foldl_cons]
      exact ih (fun e he => hstay e (List.mem_cons_of_mem a he)) _
    | false =>
      rw [List.foldl_cons, hstay a List.mem_cons_self hPa φ,
        List.filter_cons_of_neg (p := P) (a := a) (by rw [hPa]; exact Bool.false_ne_true)]
      exact ih (fun e he => hstay e (List.mem_cons_of_mem a he)) _

/-- Filtering after a filter-map is a filter-map with the test inside. -/
theorem filter_filterMap_bind {α β : Type} (f : α → Option β) (P : β → Bool) :
    ∀ (l : List α),
      (l.filterMap f).filter P =
        l.filterMap (fun a => (f a).bind (fun e => if P e then some e else none)) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa, Option.bind_none]
      exact ih
    | some e =>
      cases hPe : P e with
      | true =>
        simp only [List.filterMap_cons, hfa, Option.bind_some, hPe, ↓reduceIte]
        rw [List.filter_cons_of_pos (p := P) (a := e) hPe]
        exact congrArg (e :: ·) ih
      | false =>
        simp only [List.filterMap_cons, hfa, Option.bind_some, hPe, ↓reduceIte]
        rw [List.filter_cons_of_neg (p := P) (a := e) (by rw [hPe]; exact Bool.false_ne_true)]
        exact ih

/-- Mapping after a filter-map is a filter-map of the mapped values. -/
theorem map_filterMap {α β γ : Type} (g : β → γ) (f : α → Option β) :
    ∀ (l : List α), (l.filterMap f).map g = l.filterMap (fun a => (f a).map g) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hfa : f a with
    | none => simp only [List.filterMap_cons, hfa, List.map_nil]; exact ih
    | some e =>
      simp only [List.filterMap_cons, hfa, List.map_cons]
      exact congrArg (g e :: ·) ih

/-- Pointwise equal filter-map functions give equal lists. -/
theorem filterMap_ext {α β : Type} {f g : α → Option β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- A filter-map whose values are all present is a map. -/
theorem filterMap_eq_map_of_all_some {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ (l : List α), (∀ a ∈ l, f a = some (g a)) → l.filterMap f = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro h
    simp only [List.filterMap_cons, h a List.mem_cons_self, List.map_cons,
      ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

/-- The reached phase over pairs is the fold over their second components. -/
theorem phaseAfter_map_snd (l : List (Nat × Ev)) (φ : BPhaseL) :
    phaseAfter φ l = (l.map Prod.snd).foldl phaseStep φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons a l ih =>
    rw [phaseAfter_cons, List.map_cons, List.foldl_cons, ih]

/-- Two index-sorted lists of pairs with the same elements and unique indices are equal. -/
theorem eq_of_pairwise_index :
    ∀ {l₁ l₂ : List (Nat × Ev)}, l₁.Pairwise (fun a b => a.1 < b.1) →
      l₂.Pairwise (fun a b => a.1 < b.1) → (∀ p, p ∈ l₁ ↔ p ∈ l₂) →
      (∀ p ∈ l₁, ∀ q ∈ l₁, p.1 = q.1 → p = q) →
      (∀ p ∈ l₂, ∀ q ∈ l₂, p.1 = q.1 → p = q) → l₁ = l₂ := by
  intro l₁ l₂
  induction l₁ generalizing l₂ with
  | nil =>
    intro _ hp2 hmem _ _
    cases l₂ with
    | nil => rfl
    | cons b l₂ =>
      exact absurd (hmem b |>.mpr (List.mem_cons_self)) List.not_mem_nil
  | cons a l₁ ih =>
    intro hp1 hp2 hmem hn1 hn2
    cases l₂ with
    | nil =>
      exact absurd (hmem a |>.mp (List.mem_cons_self)) List.not_mem_nil
    | cons b l₂ =>
      obtain ⟨ha1, htail1⟩ := List.pairwise_cons.mp hp1
      obtain ⟨hb2, htail2⟩ := List.pairwise_cons.mp hp2
      have hab : a = b := by
        by_contra hne
        have ha2 : a ∈ b :: l₂ := (hmem a).mp List.mem_cons_self
        have hb1 : b ∈ a :: l₁ := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha2 with h1 | h2
        · exact hne h1
        · rcases List.mem_cons.mp hb1 with h1' | h2'
          · exact hne h1'.symm
          · have hlt1 : a.1 < b.1 := ha1 b h2'
            have hlt2 : b.1 < a.1 := hb2 a h2
            omega
      subst hab
      have htailmem : ∀ p, p ∈ l₁ ↔ p ∈ l₂ := by
        intro p
        constructor
        · intro hp
          have hp' : p ∈ a :: l₂ := (hmem p).mp (List.mem_cons_of_mem a hp)
          rcases List.mem_cons.mp hp' with rfl | hp2'
          · have hlt : p.1 < p.1 := ha1 p hp
            omega
          · exact hp2'
        · intro hp
          have hp' : p ∈ a :: l₁ := (hmem p).mpr (List.mem_cons_of_mem a hp)
          rcases List.mem_cons.mp hp' with rfl | hp1'
          · have hlt : p.1 < p.1 := hb2 p hp
            omega
          · exact hp1'
      have heq : l₁ = l₂ := ih htail1 htail2 htailmem
        (fun p hp q hq => hn1 p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq))
        (fun p hp q hq => hn2 p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq))
      rw [heq]

/-- Appending pairwise lists stays pairwise under the cross condition. -/
theorem pairwise_append_of_cross {α : Type} {R : α → α → Prop} :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise R → l₂.Pairwise R →
      (∀ a ∈ l₁, ∀ b ∈ l₂, R a b) → (l₁ ++ l₂).Pairwise R := by
  intro l₁ l₂
  induction l₁ with
  | nil => intro _ h2 _; exact h2
  | cons a l₁ ih =>
    intro h1 h2 hc
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h1
    rw [List.cons_append]
    refine List.Pairwise.cons ?_ (ih htail h2
      (fun x hx b hb => hc x (List.mem_cons_of_mem a hx) b hb))
    intro p hp
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hhead p hp1
    · exact hc a List.mem_cons_self p hp2

/-- The ranges are pairwise increasing. -/
theorem pairwise_range_lt (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ]
    refine pairwise_append_of_cross ih (List.Pairwise.cons
      (fun b hb => absurd hb List.not_mem_nil) List.Pairwise.nil) ?_
    intro a ha b hb
    have hak : a < k := List.mem_range.mp ha
    have hbk : b = k := List.mem_singleton.mp hb
    omega

/-- A filter-map keeping the index stays pairwise in the index. -/
theorem pairwise_filterMap_index {f : Nat → Option (Nat × Ev)}
    (hf : ∀ i p, f i = some p → p.1 = i) :
    ∀ {l : List Nat}, l.Pairwise (· < ·) →
      (l.filterMap f).Pairwise (fun a b => a.1 < b.1) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a l ih =>
    intro hl
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hl
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa]
      exact ih htail
    | some e =>
      simp only [List.filterMap_cons, hfa]
      refine List.Pairwise.cons ?_ (ih htail)
      intro p hp
      obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp hp
      have hai : a < i := hhead i hi
      have hpi : p.1 = i := hf i p hfi
      have hea : e.1 = a := hf a e hfa
      omega

/-- The phase the trimmed derivation reaches at the cut `s.length` is the phase of the list `s`
    itself, for every execution starting with `s`: both fold the same context-`0` events below the
    cut, and the events in between do not move the phase. -/
theorem phaseAfter_eq_phaseOf {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {x : Execution} (hxB : ∃ w, M0.execsB p0 {h with isolated := fun _ => false, wall := w} x)
    {s : List Ev} {evs : List (Nat × Ev)}
    (hstart : x.StartsWithUntimed s) (hEv : x.EventsOf 0 evs)
    (hsorted : evs.Pairwise (fun a b => a.1 < b.1)) :
    phaseAfter .p0 (evs.filter (fun p => decide (p.1 < s.length))) = phaseOf s := by
  obtain ⟨w, hx⟩ := hxB
  have hclass : ∀ i e, x.event i = some e → BEventForm e :=
    b_class0 (hw := {h with isolated := fun _ => false, wall := w}) hf hc hx
  -- The untimed prefix list of `x` below the cut.
  set U : List Ev := (List.range s.length).filterMap
    (fun i => (x.event i).map Ev.untimed) with hUdef
  have hall : ∀ i ∈ List.range s.length,
      (x.event i).map Ev.untimed =
        some (((x.event i).map Ev.untimed).getD .crash) := by
    intro i hi
    have hi' : i < s.length := List.mem_range.mp hi
    rw [hstart i hi', List.getElem?_eq_getElem hi']
    rfl
  have hUmap : U = (List.range s.length).map
      (fun i => ((x.event i).map Ev.untimed).getD .crash) :=
    filterMap_eq_map_of_all_some (List.range s.length) hall
  have hsU : s.map Ev.untimed = U := by
    rw [hUmap]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro i hi1 _
      rw [List.length_map] at hi1
      have hi' : i < s.length := hi1
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      show (s[i]'hi1).untimed = ((x.event i).map Ev.untimed).getD .crash
      rw [hstart i hi', List.getElem?_eq_getElem hi']
      rfl
  have hphaseU : phaseOf s = U.foldl phaseStep .p0 := by
    show s.foldl phaseStep .p0 = U.foldl phaseStep .p0
    rw [← hsU, foldl_phaseStep_map_untimed]
  -- The stay property on the untimed prefix: dropped events are noise or write-backs.
  have hstayU : ∀ e ∈ U, ctxCondB e = false → ∀ φ, phaseStep φ e = φ := by
    intro e he hcond φ
    obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp he
    obtain ⟨ev, hev⟩ : ∃ ev, x.event i = some ev := by
      cases hxi : x.event i with
      | none =>
        rw [hxi] at hfi
        cases hfi
      | some ev => exact ⟨ev, rfl⟩
    have hee : e = ev.untimed := by
      rw [hev] at hfi
      exact (Option.some.inj hfi).symm
    have hcondEv : ctxCondB ev = false := by
      rw [← ctxCondB_untimed ev, ← hee]
      exact hcond
    have hform := hclass i ev hev
    rcases hform with rfl | ⟨d, rd, rfl⟩ | ⟨cell, wv, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl |
      ⟨pc, nw, cell, wv, sc, ds, rfl, -⟩ | ⟨cell, wv, rfl⟩ | ⟨lv, rfl⟩ | ⟨lv, rfl⟩
    · have htrue : ctxCondB (.send 0 ⟨0, 0, 0⟩ 0 false none) = true :=
        rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.tick 0 d rd) = true :=
        rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.touch 0 cell wv) = true :=
        rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.recv 0 m) = true :=
        rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (Ev.crash) = true := rfl
      rw [hcondEv] at htrue
      cases htrue
    · have htrue : ctxCondB (.spec 0 pc nw cell wv sc ds) = true :=
        rfl
      rw [hcondEv] at htrue
      cases htrue
    · rw [hee]
      cases φ <;> rfl
    · rw [hee]
      cases φ <;> rfl
    · rw [hee]
      cases φ <;> rfl
  -- The context-`0` pair list below the cut, by index.
  set P : List (Nat × Ev) := (List.range s.length).filterMap
    (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some (i, ev) else none)) with hPdef
  have hmemP : ∀ p, p ∈ P ↔ p.1 < s.length ∧ x.event p.1 = some p.2 ∧ ctxCondB p.2 = true := by
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi, hfi⟩ := List.mem_filterMap.mp hp
      have hi' : i < s.length := List.mem_range.mp hi
      cases hevi : x.event i with
      | none =>
        rw [hevi] at hfi
        cases hfi
      | some ev =>
        cases hcond : ctxCondB ev with
        | false =>
          simp only [hevi, Option.bind_some, hcond, ↓reduceIte] at hfi
          cases hfi
        | true =>
          have hpe : p = (i, ev) := by
            have h : (some ev).bind (fun ev => if ctxCondB ev then some (i, ev) else none) =
                some p := by
              rwa [hevi] at hfi
            simp only [Option.bind_some, hcond, ↓reduceIte] at h
            exact (Option.some.inj h).symm
          subst hpe
          exact ⟨hi', hevi, hcond⟩
    · intro hpp
      obtain ⟨hlt, hev, hcond⟩ := hpp
      refine List.mem_filterMap.mpr ⟨p.1, List.mem_range.mpr hlt, ?_⟩
      rw [hev]
      simp only [Option.bind_some, hcond, ↓reduceIte]
  have hpair_eq : evs.filter (fun p => decide (p.1 < s.length)) = P := by
    refine eq_of_pairwise_index (l₁ := evs.filter (fun p => decide (p.1 < s.length)))
      (l₂ := P) ?_ ?_ ?_ ?_ ?_
    · exact hsorted.filter _
    · refine pairwise_filterMap_index (l := List.range s.length) ?_ (pairwise_range_lt _)
      intro i p hp
      cases hevi : x.event i with
      | none =>
        rw [hevi] at hp
        cases hp
      | some ev =>
        cases hcond : ctxCondB ev with
        | false =>
          simp only [hevi, Option.bind_some, hcond, ↓reduceIte] at hp
          cases hp
        | true =>
          have h : (some ev).bind (fun ev => if ctxCondB ev then some (i, ev) else none) =
              some p := by
            rwa [hevi] at hp
          simp only [Option.bind_some, hcond, ↓reduceIte] at h
          have hpe : p = (i, ev) := (Option.some.inj h).symm
          rw [hpe]
    · intro p
      constructor
      · intro hp
        obtain ⟨hpmem, hpdec⟩ := List.mem_filter.mp hp
        have hplt : p.1 < s.length := by
          have hd := hpdec
          simp only [decide_eq_true_eq] at hd
          exact hd
        obtain ⟨hev, hcond'⟩ := hEv.2.1 p hpmem
        refine (hmemP p).mpr ⟨hplt, hev, ?_⟩
        exact (ctxCondB_eq_true_iff p.2).mpr hcond'
      · intro hp
        obtain ⟨hplt, hev, hcond⟩ := (hmemP p).mp hp
        have hpmem : p ∈ evs := by
          have hcond' : (p.2.ctx = 0 ∧ p.2.ofHw = false) ∨ p.2 = .crash :=
            (ctxCondB_eq_true_iff p.2).mp hcond
          exact hEv.1 p.1 p.2 hev hcond'
        exact List.mem_filter.mpr ⟨hpmem, decide_eq_true hplt⟩
    · intro p hp q hq hpq
      obtain ⟨hpmem, -⟩ := List.mem_filter.mp hp
      obtain ⟨hqmem, -⟩ := List.mem_filter.mp hq
      have hp2 := (hEv.2.1 p hpmem).1
      have hq2 := (hEv.2.1 q hqmem).1
      rw [hpq] at hp2
      have h22 : p.2 = q.2 := Option.some.inj (hp2.symm.trans hq2)
      exact Prod.ext hpq h22
    · intro p hp q hq hpq
      obtain ⟨-, hp2, -⟩ := (hmemP p).mp hp
      obtain ⟨-, hq2, -⟩ := (hmemP q).mp hq
      rw [hpq] at hp2
      have h22 : p.2 = q.2 := Option.some.inj (hp2.symm.trans hq2)
      exact Prod.ext hpq h22
  -- The timed context-`0` event list below the cut.
  set T : List Ev := (List.range s.length).filterMap
    (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some ev else none)) with hTdef
  have hTmap : (evs.filter (fun p => decide (p.1 < s.length))).map Prod.snd = T := by
    rw [hpair_eq, map_filterMap]
    refine filterMap_ext _ (fun i _ => ?_)
    cases hevi : x.event i with
    | none => rfl
    | some ev =>
      cases hcond : ctxCondB ev with
      | false => simp only [hevi, hcond, Option.bind_some, Option.map_none, Bool.false_eq_true,
          if_false, ↓reduceIte]
      | true => simp only [hevi, hcond, Option.bind_some, Option.map_some, ↓reduceIte]
  have hTuntimed : T.map Ev.untimed =
      (List.range s.length).filterMap
        (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some ev.untimed else none)) := by
    rw [map_filterMap]
    refine filterMap_ext _ (fun i _ => ?_)
    cases hevi : x.event i with
    | none => rfl
    | some ev =>
      cases hcond : ctxCondB ev with
      | false => simp only [hevi, hcond, Option.bind_some, Option.map_some, Option.map_none,
          Bool.false_eq_true, if_false, ↓reduceIte]
      | true => simp only [hevi, hcond, Option.bind_some, Option.map_some, ↓reduceIte]
  have hUfilter : U.filter ctxCondB =
      (List.range s.length).filterMap
        (fun i => (x.event i).bind (fun ev => if ctxCondB ev then some ev.untimed else none)) := by
    show ((List.range s.length).filterMap (fun i => (x.event i).map Ev.untimed)).filter
        ctxCondB = _
    rw [filter_filterMap_bind]
    refine filterMap_ext _ (fun i _ => ?_)
    cases hevi : x.event i with
    | none => rfl
    | some ev =>
      cases hcond : ctxCondB ev with
      | false =>
        simp only [hevi, Option.map_some, Option.bind_some, ctxCondB_untimed, hcond, ↓reduceIte]
      | true =>
        simp only [hevi, Option.map_some, Option.bind_some, ctxCondB_untimed, hcond, ↓reduceIte]
  rw [phaseAfter_map_snd, hTmap, ← foldl_phaseStep_map_untimed T .p0, hTuntimed,
    ← hUfilter, ← foldl_phaseStep_filter_stay U hstayU .p0, ← hphaseU]

end Gabbro.Core.Goal
