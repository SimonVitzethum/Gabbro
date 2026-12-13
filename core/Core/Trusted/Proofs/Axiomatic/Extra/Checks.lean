module

public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/- Checks of an event list that give the legs of B beyond the nineteen guarantees for the execution read from it: each check is a computation over the list, so a small execution keeps the leg
  by evaluation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {evs : List Ev} {dom : Ctx → Nat} {outside : Ctx → Bool}

theorem mem_of_event {i : Nat} {e : Ev} (h : (Execution.ofList evs dom).event i = some e) : e ∈ evs :=
  List.mem_of_getElem? h

theorem lt_of_event {i : Nat} {e : Ev} (h : (Execution.ofList evs dom).event i = some e) : i < evs.length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- Every checked clause holds. -/
def clausesOk (evs : List Ev) : Bool := evs.all fun e => match e with
  | .clause _ h => h
  | _ => true

theorem clausesKept_of (h : clausesOk evs = true) : ClausesKept (Execution.ofList evs dom) := by
  intro i c b he
  exact List.all_eq_true.mp h _ (mem_of_event he)

/-- The event creates the cell of `h`. -/
def isAllocOf (h : Handle) : Ev → Bool
  | .alloc _ b _ g _ _ _ _ _ _ => decide (b = h.base) && decide (g = h.gen)
  | _ => false

/-- The event, if it creates a cell, gives it a label into which `lb` flows. -/
def labelAbove (lb : Nat) : Ev → Bool
  | .alloc _ _ _ _ _ l _ _ _ _ => decide (lb &&& l = lb)
  | _ => true

/-- Every write stores data whose label flows into the label of its cell: zero, or a label below that of every
    creation of the cell, of which there is one. -/
def writesFit (evs : List Ev) : Bool := evs.all fun e => match e with
  | .access h ev _ _ => !ev.kind.writes || decide (ev.label = 0) ||
      (evs.any (isAllocOf h) && evs.all fun a => !isAllocOf h a || labelAbove ev.label a)
  | _ => true

theorem storesWithinLabel_of (h : writesFit evs = true) : StoresWithinLabel (Execution.ofList evs dom) := by
  intro i hh e a d he hw lb hcl
  have hc := List.all_eq_true.mp h _ (mem_of_event he)
  change (!e.kind.writes || decide (e.label = 0) ||
    (evs.any (isAllocOf hh) && evs.all fun a => !isAllocOf hh a || labelAbove e.label a)) = true at hc
  rw [hw, Bool.not_true, Bool.false_or] at hc
  show e.label &&& lb = e.label
  rcases Bool.or_eq_true_iff.mp hc with h0 | h1
  · rw [decide_eq_true_eq] at h0
    rw [h0, Nat.zero_and]
  · rw [Bool.and_eq_true] at h1
    obtain ⟨hany, hall⟩ := h1
    rcases hcl with ⟨n, size, owner, kind, purpose, c, dur, ly, hn⟩ | ⟨hnone, hlb⟩
    · have := List.all_eq_true.mp hall _ (mem_of_event hn)
      simp only [isAllocOf, labelAbove, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
        decide_eq_true_eq] at this
      exact this
    · exfalso
      obtain ⟨f, hf, hfa⟩ := List.any_eq_true.mp hany
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hf
      cases f with
      | alloc c b size g owner l kind purpose dur ly =>
        simp only [isAllocOf, Bool.and_eq_true, decide_eq_true_eq] at hfa
        obtain ⟨hb, hg⟩ := hfa
        subst hb
        subst hg
        exact hnone n size owner l kind purpose ⟨c, dur, ly, hn⟩
      | _ => cases hfa

/-- The context a spawn starts, the context an end ends, whether an event is a crash. -/
def spawnedCtx : Option Ev → Option Ctx
  | some (.spawn _ d _) => some d
  | _ => none

def endedCtx : Option Ev → Option Ctx
  | some (.endCtx d) => some d
  | some (.preempt _ d _) => some d
  | _ => none

theorem spawnedCtx_some {o : Option Ev} {d : Ctx} (h : spawnedCtx o = some d) : ∃ c₀ dm, o = some (.spawn c₀ d dm) := by
  cases o with
  | none => cases h
  | some e => cases e <;> cases h <;> exact ⟨_, _, rfl⟩

/-- The grant at `i` goes to a context that runs: `0` or one spawned before with no crash since, and in either
    case neither ended nor forced out before. -/
def grantRunsAt (evs : List Ev) (i : Nat) (d : Ctx) : Bool :=
  (decide (d = 0) || (List.range i).any fun s => decide (spawnedCtx evs[s]? = some d) &&
      (List.range i).all fun k => decide (s < k → isCrash evs[k]? = false)) &&
    (List.range i).all fun e => decide (endedCtx evs[e]? ≠ some d)

/-- Every grant goes to a context that runs. -/
def grantsRun (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.grant _ d _ _) => grantRunsAt evs i d
    | _ => true

/-- Every share goes to a context that runs, as every grant does. -/
def sharesRun (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.share _ d _) => grantRunsAt evs i d
    | _ => true

theorem outsideCleared_of {hw : Hw} (h : grantsRun evs = true) (hs : sharesRun evs = true) (cl : Ctx → Nat) :
    OutsideCleared (Execution.ofList evs dom) hw (fun _ => false) cl := by
  refine ⟨fun i c d hh _ ho => (by cases ho), fun i c d hh a he _ _ => ?_,
    fun i c d hh he _ _ => ?_, fun _ _ _ _ _ => rfl⟩
  have he' : evs[i]? = some (.grant c d hh a) := he
  have hi : i < evs.length := lt_of_event he
  have hg : grantRunsAt evs i d = true := by
    have hm := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [he'] at hm
    exact hm
  simp only [grantRunsAt, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hg
  obtain ⟨h0, hend⟩ := hg
  refine ⟨?_, fun e he hee => ?_⟩
  · rcases h0 with h0 | ⟨s, hs, hsp, hnc⟩
    · exact Or.inl h0
    · obtain ⟨c₀, dm, hes⟩ := spawnedCtx_some hsp
      refine Or.inr ⟨s, c₀, dm, hes, hs, fun k h1 h2 hk => ?_⟩
      have hc := hnc k h2 h1
      rw [show evs[k]? = some .crash from hk] at hc
      cases hc
  · have hc := hend e he
    rcases hee with hee | ⟨c₀, hs, hee⟩
    · have hee' : evs[e]? = some (.endCtx d) := hee
      rw [hee'] at hc
      exact absurd rfl hc
    · have hee' : evs[e]? = some (.preempt c₀ d hs) := hee
      rw [hee'] at hc
      exact absurd rfl hc
  have he' : evs[i]? = some (.share c d hh) := he
  have hi : i < evs.length := lt_of_event he
  have hg : grantRunsAt evs i d = true := by
    have hm := List.all_eq_true.mp hs i (List.mem_range.mpr hi)
    rw [he'] at hm
    exact hm
  simp only [grantRunsAt, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hg
  obtain ⟨h0, hend⟩ := hg
  refine ⟨?_, fun e he hee => ?_⟩
  · rcases h0 with h0 | ⟨s, hs2, hsp, hnc⟩
    · exact Or.inl h0
    · obtain ⟨c₀, dm, hes⟩ := spawnedCtx_some hsp
      refine Or.inr ⟨s, c₀, dm, hes, hs2, fun k h1 h2 hk => ?_⟩
      have hc := hnc k h2 h1
      rw [show evs[k]? = some .crash from hk] at hc
      cases hc
  · have hc := hend e he
    rcases hee with hee | ⟨c₀, hsx, hee⟩
    · have hee' : evs[e]? = some (.endCtx d) := hee
      rw [hee'] at hc
      exact absurd rfl hc
    · have hee' : evs[e]? = some (.preempt c₀ d hsx) := hee
      rw [hee'] at hc
      exact absurd rfl hc

/-- No share. -/
def noShare (evs : List Ev) : Bool := evs.all fun e => match e with
  | .share .. => false
  | _ => true

theorem sharesConfined_of (h : noShare evs = true) : SharesConfined (Execution.ofList evs dom) := by
  intro i c d hh he
  have := List.all_eq_true.mp h _ (mem_of_event he)
  cases this

/-- The allocation `a` creates the cell of `h` with a slot at the offset of `ev` of its type and width, and is no
    cell of code if `ev` writes. -/
def allocFits (h : Handle) (ev : Event) : Ev → Bool
  | .alloc _ b s g _ _ k _ _ ly => decide (b = h.base) && decide (g = h.gen) &&
      decide (h.base ≤ ev.loc) && decide (ly (ev.loc - h.base) = some (ev.ty, ev.width)) &&
      decide (ev.loc - h.base + ev.width ≤ s) &&
      (!ev.kind.writes || !decide (k = .code))
  | _ => false

/-- Every access goes to a slot an allocation of its cell before it declares with its type and width. -/
def typedOk (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.access h ev _ _) => (List.range i).any fun n => match evs[n]? with
        | some f => allocFits h ev f
        | none => false
    | some (.free _ h _) => h.write
    | some (.erase _ h) => h.write
    | _ => true

theorem typed_of (h : typedOk evs = true) : Typed (Execution.ofList evs dom) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd => by cases hd⟩
  · intro i hh e a d he
    have he' : evs[i]? = some (.access hh e a d) := he
    have hi : i < evs.length := (List.getElem_of_getElem? he').1
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [he'] at hc
    obtain ⟨n, hnmem, hfit⟩ := List.any_eq_true.mp hc
    have hnl : n < i := List.mem_range.mp hnmem
    have hle : n < evs.length := by omega
    obtain ⟨f, hfn⟩ : ∃ f, evs[n]? = some f := by
      cases hfn : evs[n]? with
      | none =>
        rw [List.getElem?_eq_none_iff] at hfn
        exact absurd hfn (by omega)
      | some f =>
        exact ⟨f, rfl⟩
    rw [hfn] at hfit
    cases f
    case alloc c b size g owner label kind purpose dur ly =>
      simp only [allocFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      have hb : b = hh.base := hfit.1.1.1.1.1
      have hg : g = hh.gen := hfit.1.1.1.1.2
      have hlo : hh.base ≤ e.loc := hfit.1.1.1.2
      have hly : ly (e.loc - hh.base) = some (e.ty, e.width) := hfit.1.1.2
      have hsz : e.loc - hh.base + e.width ≤ size := hfit.1.2
      have hcode := hfit.2
      subst hb
      subst hg
      refine ⟨n, c, size, owner, label, kind, purpose, dur, ly, hfn, hnl, hlo, hly, hsz, fun hw hk => ?_⟩
      rw [hw, hk, Bool.not_true, Bool.false_or, decide_eq_true (rfl : CellKind.code = CellKind.code), Bool.not_true] at hcode
      cases hcode
    all_goals
      change false = true at hfit
      cases hfit
  · intro i c hh d he
    have he' : evs[i]? = some (.free c hh d) := he
    have hi : i < evs.length := (List.getElem_of_getElem? he').1
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [he'] at hc
    exact hc
  · intro i c hh he
    have he' : evs[i]? = some (.erase c hh) := he
    have hi : i < evs.length := (List.getElem_of_getElem? he').1
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    rw [he'] at hc
    exact hc

/-- Typed access with the creation bound is satisfiable: one allocation and one read of its declared slot. -/
theorem typed_erfuellbar : ∃ x : Execution, Typed x :=
  ⟨Execution.ofList [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)),
    .access ⟨0, 0, true⟩ ⟨0, .read, 0, .na, 0, none, 1, 0, 0⟩ none 0] (fun _ => 0), typed_of rfl⟩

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
  | _, _ => false

/-- The event reads the word `l` besides an access (`Ev.ReadsMem`), as a test. -/
def readsB : Ev → Nat → Bool
  | .ctEq _ a b _ _ _, l => decide (l = a.base) || decide (l = b.base)
  | .crypto _ _ (some (n, _)) .., l => decide (l = n)
  | _, _ => false

/-- The event writes the word `l` besides an access (`Ev.WritesMem`), as a test. -/
def writesB : Ev → Nat → Bool
  | .wrap _ _ d, l => decide (l = d)
  | _, _ => false

theorem readsB_of {e : Ev} {l : Nat} (h : e.ReadsMem l) : readsB e l = true := by
  cases e with
  | ctEq c a b d fa fb =>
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
  | a, .erase c h => !decide (a.ctx = c) &&
      evs.any (fun e => match e with
        | .alloc _ b sz g _ _ _ _ _ _ => decide (b = h.base ∧ g = h.gen) &&
            (List.range sz).any (fun off => readsB a (h.base + off) || writesB a (h.base + off))
        | _ => false)
  | _, _ => false

theorem erasesOrdered_of (h : noClash eraseClash evs = true) (h2 : noClash touchClash evs = true)
    (h3 : noClash wrapClash evs = true) (h4 : noClash (eraseTouchClash evs) evs = true) :
    ErasesOrdered (Execution.ofList evs dom) := by
  refine ⟨?_, ?_, ?_, ?_⟩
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
          obtain ⟨c0, du, ly, haev⟩ := hcr
          have ht : (readsB e l || writesB e l) = true := by
            rcases htouch with ht | ht
            · rw [readsB_of ht, Bool.true_or]
            · rw [writesB_of ht, Bool.or_true]
          have hmem : Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly ∈ evs :=
            List.mem_of_getElem? haev
          have hmatch : (match Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly with
              | .alloc _ b sz g _ _ _ _ _ _ => decide (b = h'.base ∧ g = h'.gen) &&
                  (List.range sz).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))
              | _ => false) = true := by
            show (decide (h'.base = h'.base ∧ h'.gen = h'.gen) &&
              (List.range size).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))) = true
            rw [decide_eq_true ⟨rfl, rfl⟩, Bool.true_and]
            exact List.any_eq_true.mpr ⟨l - h'.base, List.mem_range.mpr ((Nat.sub_lt_iff_lt_add h1).mpr (by rw [Nat.add_comm]; exact h2)),
              by rw [Nat.add_sub_cancel' h1]; exact ht⟩
          have hcl : eraseTouchClash evs e (.erase c h') = true := by
            show (!decide (e.ctx = c) &&
              evs.any (fun x => match x with
                | .alloc _ b sz g _ _ _ _ _ _ => decide (b = h'.base ∧ g = h'.gen) &&
                    (List.range sz).any (fun off => readsB e (h'.base + off) || writesB e (h'.base + off))
                | _ => false)) = true
            simp only [decide_eq_false hcx, Bool.not_false, Bool.true_and]
            exact List.any_eq_true.mpr ⟨_, hmem, hmatch⟩
          rw [hc] at hcl
          cases hcl
      have hofe : e.ofHw = false := ofHw_of_touch htouch
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl (Hb.po ⟨hlt, e, _, hi, hj, hctx, hofe, rfl⟩)
      · exact Or.inr (Hb.po ⟨hgt, _, e, hj, hi, hctx.symm, rfl, hofe⟩)
  · intro i j hh e a d c h' hi hj hb hg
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

/-- Two asks of one question. -/
def askClash : Ev → Ev → Bool
  | .ask _ q, .ask _ q' => decide (q = q')
  | _, _ => false

theorem askOnce_of (h : noClash askClash evs = true) : AskOnce (Execution.ofList evs dom) := by
  intro i j c c' q hi hj hne
  have := noClash_spec h hi hj hne
  simp only [askClash, decide_true, Bool.true_eq_false] at this

/-- Two spawns of one context. -/
def spawnClash : Ev → Ev → Bool
  | .spawn _ c _, .spawn _ c' _ => decide (c = c')
  | _, _ => false

/-- No spawn of context `0`. -/
def noSpawnZero (evs : List Ev) : Bool := evs.all fun e => match e with
  | .spawn _ c _ => !decide (c = 0)
  | _ => true

/-- No forced exit. -/
def noPreemptEv (evs : List Ev) : Bool := evs.all fun e => match e with
  | .preempt .. => false
  | _ => true

/-- The spawns of the list are spawned once per start, context `0` never. -/
theorem spawnOnce_base (h0 : noSpawnZero evs = true) (h : noClash spawnClash evs = true) :
    (∀ i c d, (Execution.ofList evs dom).event i ≠ some (.spawn c 0 d)) ∧
    ∀ i j c₁ c₂ c' d₁ d₂, (Execution.ofList evs dom).event i = some (.spawn c₁ c' d₁) →
      (Execution.ofList evs dom).event j = some (.spawn c₂ c' d₂) → i ≠ j →
      (Execution.ofList evs dom).CrashBetween i j ∨ (Execution.ofList evs dom).CrashBetween j i := by
  refine ⟨fun i c d he => ?_, fun i j c₁ c₂ c' d₁ d₂ hi hj hne => ?_⟩
  · have := List.all_eq_true.mp h0 _ (mem_of_event he)
    simp only [decide_true, Bool.not_true, Bool.false_eq_true] at this
  · have := noClash_spec h hi hj hne
    simp only [spawnClash, decide_true, Bool.true_eq_false] at this

theorem spawnOnce_of {dev : Ctx → Bool} (h0 : noSpawnZero evs = true) (h : noClash spawnClash evs = true)
    (hp : noPreemptEv evs = true) : SpawnsConfined (Execution.ofList evs dom) dev := by
  refine ⟨(spawnOnce_base h0 h).1, (spawnOnce_base h0 h).2, fun j c c' hs he => ?_⟩
  have := List.all_eq_true.mp hp _ (mem_of_event he)
  cases this

/-- Every spawn goes into the domain the start map gives the spawned context. -/
def spawnsHome (dom : Ctx → Nat) (evs : List Ev) : Bool := evs.all fun e => match e with
  | .spawn _ c d => decide (d = dom c)
  | _ => true

theorem switchesDeclared_of (h : spawnsHome dom evs = true) :
    (Execution.ofList evs dom).SwitchesDeclared (fun _ _ => true) :=
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ he => by
    have := List.all_eq_true.mp h _ (mem_of_event he)
    simp only [decide_eq_true_eq] at this
    exact this⟩

/-- Two acquisitions of one lock at different ranks. -/
def rankClash : Ev → Ev → Bool
  | .lockAcquire _ l r, .lockAcquire _ l' r' => decide (l = l') && !decide (r = r')
  | _, _ => false

theorem lockRanked_of (h : noClash rankClash evs = true) : LockRanked (Execution.ofList evs dom) := by
  intro i j c c' l r r' hi hj
  by_cases hne : i = j
  · subst hne
    rw [hi] at hj
    cases hj
    rfl
  · have := noClash_spec h hi hj hne
    change (decide (l = l) && !decide (r = r')) = false at this
    rw [decide_eq_true rfl, Bool.true_and] at this
    by_cases hr : r = r'
    · exact hr
    · rw [decide_eq_false hr] at this
      cases this

end Gabbro.Core.Axiomatic
