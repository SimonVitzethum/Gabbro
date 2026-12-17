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
  | .alloc _ b _ g _ _ _ _ _ _ shp => decide (b = h.base) && decide (g = h.gen)
  | _ => false

/-- The event, if it creates a cell, gives it a label into which `lb` flows. -/
def labelAbove (lb : Nat) : Ev → Bool
  | .alloc _ _ _ _ _ l _ _ _ _ shp => decide (lb &&& l = lb)
  | _ => true

/-- The event allocates at `base`, frees the cell at `base`, or crashes: it replaces the recorded cell
    there or frees it. A quarantine or revoke keeps its size and generation and only quarantines it. -/
def replacesAt (base : Nat) : Ev → Bool
  | .alloc _ b _ _ _ _ _ _ _ _ _ => decide (b = base)
  | .free _ h _ _ => decide (h.base = base)
  | .crash => true
  | _ => false

/-- Every write stores data whose label flows into the label of its cell: zero, or a label below that of every
    creation of the cell in the whole list, with some creation of the cell before the write still the recorded
    cell at its base then (no later allocation there, free there or crash before the write). -/
def writesFit (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
  | some (.access h ev _ _) => !ev.kind.writes || decide (ev.label = 0) ||
      (((List.range i).any fun j => (evs[j]?).elim false fun a =>
          isAllocOf h a && (List.range i).all fun k =>
            (evs[k]?).elim true fun b => !(decide (j < k) && replacesAt h.base b)) &&
        (evs.all fun a => !isAllocOf h a || labelAbove ev.label a))
  | some _ => true
  | none => true

/-- A creation still recorded at its base before a later index: allocations, frees and crashes in between
    would replace or free it, quarantines and revokes only quarantine it. -/
theorem cellsAt_alloc_current {j : Nat} {base size gen : Nat}
    {c owner label purpose dur shp : Nat} {kk : CellKind} {ly' : Nat → Option (Nat × Nat)}
    (halloc : evs[j]? = some (.alloc c base size gen owner label kk purpose dur ly' shp)) :
    ∀ {i : Nat}, j < i →
      (∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt base b = false) →
      ∃ st, (Execution.ofList evs dom).cellsAt i base = some (size, gen, st) ∧
        st ≠ CellState.freed := by
  intro i
  induction i with
  | zero => intro hji; omega
  | succ i ih =>
    intro hji hbad
    by_cases hji' : j = i
    · subst hji'
      refine ⟨CellState.live, ?_, by decide⟩
      show Execution.cellsStep (evs[j]?) _ base = some (size, gen, CellState.live)
      simp only [Execution.cellsStep, halloc, ↓reduceIte]
    · have hlt : j < i := by omega
      obtain ⟨st, hist, hst⟩ := ih hlt (fun k hjk hki b hb => hbad k hjk (by omega) b hb)
      cases hbi : evs[i]? with
      | none =>
        refine ⟨st, ?_, hst⟩
        show Execution.cellsStep (evs[i]?) _ base = _
        simp only [hbi, Execution.cellsStep]
        exact hist
      | some b =>
        have hrep := hbad i hlt (by omega) b hbi
        cases b with
        | alloc c' b' sz' g' o' l' k' pu' du' ly'' shp' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = b' from fun h => hrep h.symm)]
          exact hist
        | free c' h' du' shp' =>
          simp only [replacesAt, decide_eq_false_iff_not] at hrep
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hrep h.symm)]
          exact hist
        | quarantine c' h' =>
          by_cases hb : h'.base = base
          · refine ⟨CellState.quarantined, ?_, by decide⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, hb, ↓reduceIte, hist, Option.map_some]
          · refine ⟨st, ?_, hst⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hb h.symm)]
            exact hist
        | revoke c' h' =>
          by_cases hb : h'.base = base
          · refine ⟨CellState.quarantined, ?_, by decide⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, hb, ↓reduceIte, hist, Option.map_some]
          · refine ⟨st, ?_, hst⟩
            show Execution.cellsStep (evs[i]?) _ base = _
            simp only [hbi, Execution.cellsStep, if_neg (show ¬base = h'.base from fun h => hb h.symm)]
            exact hist
        | crash =>
          simp only [replacesAt] at hrep
          cases hrep
        | _ =>
          refine ⟨st, ?_, hst⟩
          show Execution.cellsStep (evs[i]?) _ base = _
          simp only [hbi, Execution.cellsStep]
          exact hist

theorem storesWithinLabel_of (h : writesFit evs = true) : StoresWithinLabel (Execution.ofList evs dom) := by
  intro i hh e a d he hw lb hcl
  have hi : evs[i]? = some (.access hh e a d) := he
  have hc := List.all_eq_true.mp h i (List.mem_range.mpr (lt_of_event he))
  rw [hi] at hc
  change (!e.kind.writes || decide (e.label = 0) ||
    (((List.range i).any fun j => (evs[j]?).elim false fun a =>
        isAllocOf hh a && (List.range i).all fun k =>
          (evs[k]?).elim true fun b => !(decide (j < k) && replacesAt hh.base b)) &&
      (evs.all fun a => !isAllocOf hh a || labelAbove e.label a))) = true at hc
  rw [hw, Bool.not_true, Bool.false_or] at hc
  show e.label &&& lb = e.label
  rcases Bool.or_eq_true_iff.mp hc with h0 | h1
  · rw [decide_eq_true_eq] at h0
    rw [h0, Nat.zero_and]
  · rw [Bool.and_eq_true] at h1
    obtain ⟨hany, hall⟩ := h1
    obtain ⟨j, hjmem, hj⟩ := List.any_eq_true.mp hany
    have hji : j < i := List.mem_range.mp hjmem
    cases hja : evs[j]? with
    | none => simp only [hja, Option.elim_none, Bool.false_eq_true] at hj
    | some ja =>
      rw [hja] at hj
      simp only [Option.elim_some] at hj
      rw [Bool.and_eq_true] at hj
      obtain ⟨hallocOf, hrange⟩ := hj
      cases ja with
      | alloc c b size g owner l kind purpose dur ly shp =>
        simp only [isAllocOf, Bool.and_eq_true, decide_eq_true_eq] at hallocOf
        obtain ⟨hb, hg⟩ := hallocOf
        subst hb
        subst hg
        have hbad : ∀ k, j < k → k < i → ∀ b, evs[k]? = some b → replacesAt hh.base b = false := by
          intro k hjk hki b hb
          have hk := List.all_eq_true.mp hrange k (List.mem_range.mpr hki)
          rw [hb] at hk
          simp only [Option.elim_some, hjk, decide_true, Bool.true_and] at hk
          cases hre : replacesAt hh.base b with
          | false => rfl
          | true => rw [hre] at hk; cases hk
        obtain ⟨st, hcells, hst⟩ := cellsAt_alloc_current (j := j) (base := hh.base) (size := size)
          (gen := hh.gen) hja hji hbad
        rcases hcl with ⟨n, size', owner, kind', purpose, st', ⟨c', dur', ly', _, hn⟩, hcells',
          hst'⟩ | ⟨hnone, hlb⟩
        · have hthis := List.all_eq_true.mp hall _ (mem_of_event hn)
          simp only [isAllocOf, labelAbove, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
            decide_eq_true_eq] at hthis
          exact hthis
        · exfalso
          exact hnone j size owner l kind purpose st ⟨⟨c, dur, ly, shp, hja⟩, hcells, hst⟩
      | _ => cases hallocOf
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
    | some (.grant _ d _ _ _) => grantRunsAt evs i d
    | _ => true

/-- Every share goes to a context that runs, as every grant does. -/
def sharesRun (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.share _ d _ _) => grantRunsAt evs i d
    | _ => true

theorem outsideCleared_of {hw : Hw} (h : grantsRun evs = true) (hs : sharesRun evs = true) (cl : Ctx → Nat) :
    OutsideCleared (Execution.ofList evs dom) hw (fun _ => false) cl := by
  refine ⟨fun i c d hh _ ho => (by cases ho), fun i c d hh a shp he _ _ => ?_,
    fun i c d hh shp he _ _ => ?_, fun _ _ _ _ _ => rfl⟩
  have he' : evs[i]? = some (.grant c d hh a shp) := he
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
  have he' : evs[i]? = some (.share c d hh shp) := he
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
  intro i c d hh shp he
  have := List.all_eq_true.mp h _ (mem_of_event he)
  cases this

/-- The allocation `a` creates the cell of `h` with a slot at the offset of `ev` of its type and positive width, and is no
    cell of code if `ev` writes. -/
def allocFits (h : Handle) (ev : Event) : Ev → Bool
  | .alloc _ b s g _ _ k _ _ ly shp => decide (b = h.base) && decide (g = h.gen) &&
      decide (h.base ≤ ev.loc) && decide (ly (ev.loc - h.base) = some (ev.ty, ev.width)) &&
      decide (ev.loc - h.base + ev.width ≤ s) && decide (0 < ev.width) &&
      (!ev.kind.writes || !decide (k = .code))
  | _ => false

/-- Every access goes to a slot an allocation of its cell before it declares with its type and width. -/
def typedOk (evs : List Ev) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.access h ev _ _) => (List.range i).any fun n => match evs[n]? with | some f => allocFits h ev f | none => false
    | some (.free _ h _ _) => h.write | some (.erase _ h) => h.write
    | _ => true

theorem typed_of (h : typedOk evs = true) : Typed (Execution.ofList evs dom) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd => by cases hd⟩
  · intro i hh e a d he
    have he' : evs[i]? = some (.access hh e a d) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc
    obtain ⟨n, hnmem, hfit⟩ := List.any_eq_true.mp hc
    have hle : n < evs.length :=
      lt_of_lt_of_le (List.mem_range.mp hnmem) (Nat.le_of_lt (List.getElem_of_getElem? he').1)
    have hfn : evs[n]? = some evs[n] := List.getElem?_eq_getElem hle
    rw [hfn] at hfit
    cases hfg : evs[n]
    case alloc c b size g owner label kind purpose dur ly shp =>
      rw [hfg] at hfit hfn
      simp only [allocFits, Bool.and_eq_true, decide_eq_true_eq] at hfit
      have hb := hfit.1.1.1.1.1.1
      have hg := hfit.1.1.1.1.1.2
      have hlo := hfit.1.1.1.1.2
      have hly := hfit.1.1.1.2
      have hsz := hfit.1.1.2
      have hwpos := hfit.1.2
      have hcode := hfit.2
      rw [hb, hg] at hfn
      refine ⟨n, c, size, owner, label, kind, purpose, dur, ly, shp, hfn, List.mem_range.mp hnmem, hlo, hly, hwpos, hsz, fun hw hk => ?_⟩
      rw [hw, hk, Bool.not_true, Bool.false_or, decide_eq_true (rfl : CellKind.code = CellKind.code), Bool.not_true] at hcode; cases hcode
    all_goals (rw [hfg] at hfit; change false = true at hfit; cases hfit)
  · intro i c hh d shp he
    have he' : evs[i]? = some (.free c hh d shp) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc; exact hc
  · intro i c hh he
    have he' : evs[i]? = some (.erase c hh) := he
    have hc := List.all_eq_true.mp h i (List.mem_range.mpr (List.getElem_of_getElem? he').1)
    rw [he'] at hc; exact hc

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
        | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h.base ∧ g = h.gen) &&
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
          obtain ⟨c0, du, ly, q, haev⟩ := hcr
          have ht : (readsB e l || writesB e l) = true := by
            rcases htouch with ht | ht
            · rw [readsB_of ht, Bool.true_or]
            · rw [writesB_of ht, Bool.or_true]
          have hmem : Ev.alloc c0 h'.base size h'.gen o lb kd pu du ly q ∈ evs :=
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
            show (!decide (e.ctx = c) &&
              evs.any (fun x => match x with
                | .alloc _ b sz g _ _ _ _ _ _ shp => decide (b = h'.base ∧ g = h'.gen) &&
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
