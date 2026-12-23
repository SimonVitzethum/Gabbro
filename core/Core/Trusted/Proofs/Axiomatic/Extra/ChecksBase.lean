module

public import Core.Trusted.Proofs.Axiomatic.Extra.ChecksGrant

/- Checks of an event list that give the legs of B beyond the nineteen guarantees for the execution read from it: each check is a computation over the list, so a small execution keeps the leg
  by evaluation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}

/-- Two events at `i` and `j` of the list clash under `p`. -/
def clashAt (p : Ev → Ev → Bool) (evs : List Ev) (i j : Nat) : Bool :=
  match evs[i]?, evs[j]? with
  | some a, some b => p a b
  | _, _ => false

/-- No two different positions of the list clash under `p`. -/
def noClash (p : Ev → Ev → Bool) (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => (List.range evs.length).all fun j => decide (i = j) || !clashAt p evs i j

theorem noClash_spec {p : Ev → Ev → Bool} (h : noClash p evs = true) {i j : Nat} {a b : Ev}
    (hi : evs[i]? = some a) (hj : evs[j]? = some b) (hne : i ≠ j) : p a b = false := by
  have hil := (List.getElem?_eq_some_iff.mp hi).1
  have hjl := (List.getElem?_eq_some_iff.mp hj).1
  have h1 := List.all_eq_true.mp h i (List.mem_range.mpr hil)
  have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hjl)
  rw [decide_eq_false hne, Bool.false_or, Bool.not_eq_true'] at h2
  unfold clashAt at h2
  rw [hi, hj] at h2
  exact h2

/-- An access and an erasure of its cell. -/
def eraseClash : Ev → Ev → Bool
  | .access h _ _ _, .erase _ h' => decide (h'.base = h.base) && decide (h'.gen = h.gen)
  | .devWrite h _, .erase _ h' => decide (h'.base = h.base) && decide (h'.gen = h.gen)
  | _, _ => false

/-- The event reads the word `l` besides an access (`Ev.ReadsMem`), as a test. -/
def readsB : Ev → Nat → Bool
  | .ctEq _ a b _ _ _ _, l => decide (l = a.base) || decide (l = b.base)
  | .crypto _ _ (some (n, _)) .., l => decide (l = n)
  | _, _ => false

/-- The event writes the word `l` besides an access (`Ev.WritesMem`), as a test. -/
def writesB : Ev → Nat → Bool
  | .wrap _ _ d, l => decide (l = d)
  | _, _ => false

theorem readsB_of {e : Ev} {l : Nat} (h : e.ReadsMem l) : readsB e l = true := by
  cases e with
  | ctEq c a b d fa fb t =>
    rcases h with h | h
    · show (decide (l = a.base) || decide (l = b.base)) = true
      rw [decide_eq_true h, Bool.true_or]
    · show (decide (l = a.base) || decide (l = b.base)) = true
      rw [decide_eq_true h, Bool.or_true]
  | crypto c k n p al d nf =>
    rcases n with _ | ⟨n, v⟩
    · cases h
    · show decide (l = n) = true
      exact decide_eq_true h
  | _ => cases h

theorem writesB_of {e : Ev} {l : Nat} (h : e.WritesMem l) : writesB e l = true := by
  cases e with
  | wrap c k d =>
    show decide (l = d) = true
    exact decide_eq_true h
  | _ => cases h

theorem ofHw_of_touch {e : Ev} {l : Nat} (h : e.ReadsMem l ∨ e.WritesMem l) : e.ofHw = false := by
  cases e <;> first | rfl | (rcases h with h | h <;> cases h)

/-- An event of another context that touches the word an access writes, or writes the word it accesses. -/
def touchClash : Ev → Ev → Bool
  | a, .access _ e2 _ _ => !decide (a.ctx = e2.ctx) && (readsB a e2.loc || writesB a e2.loc) &&
      (e2.kind.writes || writesB a e2.loc)
  | _, _ => false

/-- A wrap and an event of another context that touches its destination. -/
def wrapClash : Ev → Ev → Bool
  | .wrap c _ d, b => !decide (c = b.ctx) && (readsB b d || writesB b d)
  | _, _ => false

/-- An event of another context that touches a word of a cell an erasure erases (the cell's extent read
    from the allocations among `evs`). -/
def eraseTouchClash (evs : List Ev) : Ev → Ev → Bool
  | .drainDev l, .erase _ h =>
      evs.any (fun e => match e with
        | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => decide (h.base + off = l))
        | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => decide (h.base + off = l))
        | _ => false)
  | .drainDevTo _ e _, .erase _ h =>
      evs.any (fun x => match x with
        | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => decide (h.base + off = e.loc))
        | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => decide (h.base + off = e.loc))
        | _ => false)
  | a, .erase c h => !decide (a.ctx = c) &&
      evs.any (fun e => match e with
        | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => readsB a (h.base + off) || writesB a (h.base + off))
        | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => readsB a (h.base + off) || writesB a (h.base + off))
        | _ => false)
  | _, _ => false

/-- The general arm of `eraseTouchClash` for an erasure, when the event is no device drain. -/
theorem eraseTouchClash_erase (evs : List Ev) (a : Ev) (c : Ctx) (h : Handle)
    (hd : ∀ l, a ≠ .drainDev l) (hd2 : ∀ h' e' v, a ≠ .drainDevTo h' e' v) :
    eraseTouchClash evs a (.erase c h) = (!decide (a.ctx = c) &&
      evs.any (fun e => match e with
        | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => readsB a (h.base + off) || writesB a (h.base + off))
        | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => readsB a (h.base + off) || writesB a (h.base + off))
        | _ => false)) := by
  cases a with
  | drainDev l => exact absurd rfl (hd l)
  | drainDevTo h' e' v => exact absurd rfl (hd2 h' e' v)
  | _ => rfl

theorem erasesOrdered_of (h : noClash eraseClash evs = true) (h2 : noClash touchClash evs = true)
    (h3 : noClash wrapClash evs = true) (h4 : noClash (eraseTouchClash evs) evs = true) :
    ErasesOrdered (Execution.ofList evs dom) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro i j e l c h' hi htouch hj hl
    by_cases hne : i = j
    · subst hne
      rw [hi] at hj
      cases hj
      rcases htouch with ht | ht <;> cases ht
    · have hc := noClash_spec h4 hi hj hne
      have hctx : e.ctx = c := by
        by_cases hcx : e.ctx = c
        · exact hcx
        · exfalso
          obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
          have ht : (readsB e l || writesB e l) = true := by
            rcases htouch with ht | ht
            · rw [readsB_of ht, Bool.true_or]
            · rw [writesB_of ht, Bool.or_true]
          rcases hcr with ⟨c0, du, ly, q, haev⟩ | ⟨c0, du, ly, q, cv, haev⟩
          · have hmem : Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly q ∈ evs :=
              List.mem_of_getElem? haev
            have hmatch : (match Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly q with
                | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h'.base ∧ g = h'.gen) &&
                    (List.range sz).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))
                | _ => false) = true := by
              show (decide (h'.base = h'.base ∧ h'.gen = h'.gen) &&
                (List.range size).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))) = true
              rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
              exact List.any_eq_true.mpr ⟨l - h'.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
                by rw [Nat.add_sub_cancel' h1]; exact ht⟩
            have hcl : eraseTouchClash evs e (.erase c h') = true := by
              have hd : ∀ l0, e ≠ .drainDev l0 := by
                intro l0 hl0
                subst hl0
                cases ht
              have hd2 : ∀ h0 e0 v0, e ≠ .drainDevTo h0 e0 v0 := by
                intro h0 e0 v0 hl0
                subst hl0
                cases ht
              rw [eraseTouchClash_erase evs e c h' hd hd2]
              simp only [decide_eq_false hcx, Bool.not_false, Bool.true_and]
              exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
            rw [hc] at hcl
            cases hcl
          · have hmem : Ev.allocFresh c0 h'.base size h'.gen o lb kd pu du ly q cv ∈ evs :=
              List.mem_of_getElem? haev
            have hmatch : (match Ev.allocFresh c0 h'.base size h'.gen o lb kd pu du ly q cv with
                | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h'.base ∧ g = h'.gen) &&
                    (List.range sz).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))
                | _ => false) = true := by
              show (decide (h'.base = h'.base ∧ h'.gen = h'.gen) &&
                (List.range size).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))) = true
              rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
              exact List.any_eq_true.mpr ⟨l - h'.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
                by rw [Nat.add_sub_cancel' h1]; exact ht⟩
            have hcl : eraseTouchClash evs e (.erase c h') = true := by
              have hd : ∀ l0, e ≠ .drainDev l0 := by
                intro l0 hl0
                subst hl0
                cases ht
              have hd2 : ∀ h0 e0 v0, e ≠ .drainDevTo h0 e0 v0 := by
                intro h0 e0 v0 hl0
                subst hl0
                cases ht
              rw [eraseTouchClash_erase evs e c h' hd hd2]
              simp only [decide_eq_false hcx, Bool.not_false, Bool.true_and]
              exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
            rw [hc] at hcl
            cases hcl
      have hofe : e.ofHw = false := ofHw_of_touch htouch
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Hb.po ⟨hlt, e, _, hi, hj, hctx, hofe, rfl⟩)
      · exact Or.inr (Hb.po ⟨hgt, _, e, hj, hi, hctx.symm, rfl, hofe⟩)
  · intro i j hh e c h' hi hj _ _ hb hg
    by_cases hne : i = j
    · subst hne
      rw [hi] at hj
      cases hj
    · have := noClash_spec h hi hj hne
      simp only [eraseClash, hb, hg, decide_true, Bool.and_self, Bool.true_eq_false] at this
  · intro i j l w hh ee c h' hi hj hp _ _ hl
    by_cases hne : i = j
    · subst hne
      rw [hi] at hj
      cases hj
    · exfalso
      have hc := noClash_spec h4 hi hj hne
      obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
      rcases hcr with ⟨c0, du, ly, q, haev⟩ | ⟨c0, du, ly, q, cv, haev⟩
      · have hmem : Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly q ∈ evs :=
          List.mem_of_getElem? haev
        have hmatch : (match Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly q with
            | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h'.base ∧ g = h'.gen) &&
                (List.range sz).any (fun off => decide (h'.base + off = l))
            | _ => false) = true := by
          show (decide (h'.base = h'.base ∧ h'.gen = h'.gen) &&
            (List.range size).any (fun off => decide (h'.base + off = l))) = true
          rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
          exact List.any_eq_true.mpr ⟨l - h'.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
            by rw [Nat.add_sub_cancel' h1]; exact decide_eq_true rfl⟩
        have hcl : eraseTouchClash evs (.drainDev l) (.erase c h') = true := by
          show evs.any (fun x => match x with
            | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h'.base ∧ g = h'.gen) &&
                (List.range sz).any (fun off => decide (h'.base + off = l))
            | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h'.base ∧ g = h'.gen) &&
                (List.range sz).any (fun off => decide (h'.base + off = l))
            | _ => false) = true
          exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
        rw [hc] at hcl
        cases hcl
      · have hmem : Ev.allocFresh c0 h'.base size h'.gen o lb kd pu du ly q cv ∈ evs :=
          List.mem_of_getElem? haev
        have hmatch : (match Ev.allocFresh c0 h'.base size h'.gen o lb kd pu du ly q cv with
            | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h'.base ∧ g = h'.gen) &&
                (List.range sz).any (fun off => decide (h'.base + off = l))
            | _ => false) = true := by
          show (decide (h'.base = h'.base ∧ h'.gen = h'.gen) &&
            (List.range size).any (fun off => decide (h'.base + off = l))) = true
          rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
          exact List.any_eq_true.mpr ⟨l - h'.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
            by rw [Nat.add_sub_cancel' h1]; exact decide_eq_true rfl⟩
        have hcl : eraseTouchClash evs (.drainDev l) (.erase c h') = true := by
          show evs.any (fun x => match x with
            | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h'.base ∧ g = h'.gen) &&
                (List.range sz).any (fun off => decide (h'.base + off = l))
            | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h'.base ∧ g = h'.gen) &&
                (List.range sz).any (fun off => decide (h'.base + off = l))
            | _ => false) = true
          exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
        rw [hc] at hcl
        cases hcl
  · intro i j h' e' v w c h hi hj hp _ _ hl
    by_cases hne : i = j
    · subst hne
      rw [hi] at hj
      cases hj
    · exfalso
      have hc := noClash_spec h4 hi hj hne
      obtain ⟨a, size, o, lb, kd, pu, hcr, h1, h2⟩ := hl
      rcases hcr with ⟨c0, du, ly, q, haev⟩ | ⟨c0, du, ly, q, cv, haev⟩
      · have hmem : Ev.alloc c0 h.base size h.gen o lb kd pu du ly q ∈ evs :=
          List.mem_of_getElem? haev
        have hmatch : (match Ev.alloc c0 h.base size h.gen o lb kd pu du ly q with
            | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
                (List.range sz).any (fun off => decide (h.base + off = e'.loc))
            | _ => false) = true := by
          show (decide (h.base = h.base ∧ h.gen = h.gen) &&
            (List.range size).any (fun off => decide (h.base + off = e'.loc))) = true
          rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
          exact List.any_eq_true.mpr ⟨e'.loc - h.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
            by rw [Nat.add_sub_cancel' h1]; exact decide_eq_true rfl⟩
        have hcl : eraseTouchClash evs (.drainDevTo h' e' v) (.erase c h) = true := by
          show evs.any (fun x => match x with
            | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
                (List.range sz).any (fun off => decide (h.base + off = e'.loc))
            | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
                (List.range sz).any (fun off => decide (h.base + off = e'.loc))
            | _ => false) = true
          exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
        rw [hc] at hcl
        cases hcl
      · have hmem : Ev.allocFresh c0 h.base size h.gen o lb kd pu du ly q cv ∈ evs :=
          List.mem_of_getElem? haev
        have hmatch : (match Ev.allocFresh c0 h.base size h.gen o lb kd pu du ly q cv with
            | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
                (List.range sz).any (fun off => decide (h.base + off = e'.loc))
            | _ => false) = true := by
          show (decide (h.base = h.base ∧ h.gen = h.gen) &&
            (List.range size).any (fun off => decide (h.base + off = e'.loc))) = true
          rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
          exact List.any_eq_true.mpr ⟨e'.loc - h.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
            by rw [Nat.add_sub_cancel' h1]; exact decide_eq_true rfl⟩
        have hcl : eraseTouchClash evs (.drainDevTo h' e' v) (.erase c h) = true := by
          show evs.any (fun x => match x with
            | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
                (List.range sz).any (fun off => decide (h.base + off = e'.loc))
            | .allocFresh _ b sz g _ _ _ _ _ _ shp _ => decide (b = h.base ∧ g = h.gen) &&
                (List.range sz).any (fun off => decide (h.base + off = e'.loc))
            | _ => false) = true
          exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
        rw [hc] at hcl
        cases hcl
  · intro i j hh e a d c h' hi hj _ _ hb hg
    by_cases hne : i = j
    · subst hne
      rw [hi] at hj
      cases hj
    · have := noClash_spec h hi hj hne
      simp only [eraseClash, hb, hg, decide_true, Bool.and_self, Bool.true_eq_false] at this
  · intro i j e l h2' e2 a2 d2 hi htouch hj hloc hcond
    by_cases hne : i = j
    · subst hne
      rw [hi] at hj
      cases hj
      rcases htouch with ht | ht <;> cases ht
    · have hc := noClash_spec h2 hi hj hne
      have hctx : e.ctx = e2.ctx := by
        by_cases hcx : e.ctx = e2.ctx
        · exact hcx
        · exfalso
          have ht : (readsB e e2.loc || writesB e e2.loc) = true := by
            rcases htouch with ht | ht
            · rw [← hloc] at ht
              rw [readsB_of ht, Bool.true_or]
            · rw [← hloc] at ht
              rw [writesB_of ht, Bool.or_true]
          have hw : (e2.kind.writes || writesB e e2.loc) = true := by
            rcases hcond with hw | hw
            · rw [hw, Bool.true_or]
            · rw [← hloc] at hw
              rw [writesB_of hw, Bool.or_true]
          have hcl : touchClash e (.access h2' e2 a2 d2) = true := by
            show (!decide (e.ctx = e2.ctx) && (readsB e e2.loc || writesB e e2.loc) &&
              (e2.kind.writes || writesB e e2.loc)) = true
            rw [decide_eq_false hcx, ht, hw]
            rfl
          rw [hc] at hcl
          cases hcl
      have hofe : e.ofHw = false := ofHw_of_touch htouch
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Hb.po ⟨hlt, e, _, hi, hj, hctx, hofe, rfl⟩)
      · exact Or.inr (Hb.po ⟨hgt, _, e, hj, hi, hctx.symm, rfl, hofe⟩)
  · intro i j e e' l hi hj hw ht hne
    have hc := noClash_spec h3 hi hj hne
    cases e with
    | wrap c k d =>
      have hl : l = d := hw
      subst hl
      have hctx : c = e'.ctx := by
        by_cases hcx : c = e'.ctx
        · exact hcx
        · exfalso
          have htb : (readsB e' l || writesB e' l) = true := by
            rcases ht with ht | ht
            · rw [readsB_of ht, Bool.true_or]
            · rw [writesB_of ht, Bool.or_true]
          have hcl : wrapClash (.wrap c k l) e' = true := by
            show (!decide (c = e'.ctx) && (readsB e' l || writesB e' l)) = true
            rw [decide_eq_false hcx, htb]
            rfl
          rw [hc] at hcl
          cases hcl
      have hofe' : e'.ofHw = false := ofHw_of_touch ht
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Hb.po ⟨hlt, _, e', hi, hj, hctx, rfl, hofe'⟩)
      · exact Or.inr (Hb.po ⟨hgt, e', _, hj, hi, hctx.symm, hofe', rfl⟩)
    | _ => cases hw
