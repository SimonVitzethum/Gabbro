module

public import Core.Trusted.Proofs.Ref.Satisfiable.Secret
import Mathlib.Tactic.IntervalCases

/-
  Allocations that grow upwards keep apart: when every earlier allocation lies below a base and has at most
  one word, a new one-word allocation at that base overlaps no cell, whatever was freed, quarantined or
  revoked in between.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The step allocates below `B` a cell of at most one word, or allocates nothing. -/
def Step.allocBelow (B : Nat) : Step → Bool
  | .alloc _ base size .. => Nat.ble (base + 1) B && Nat.ble size 1
  | .allocFresh _ base size .. => Nat.ble (base + 1) B && Nat.ble size 1
  | _ => true

theorem cells_below_step {B : Nat} {s : State} {r : Step} (hr : r.allocBelow B = true)
    (hs : ∀ b cell, s.cells b = some cell → b < B ∧ cell.size ≤ 1)
    (hres : ∀ snap : Snap, r ≠ .restore snap) :
    ∀ b cell, (r.apply s).cells b = some cell → b < B ∧ cell.size ≤ 1 := by
  intro b cell hb
  cases r with
  | alloc c base size label kind purpose dur layout exec shp =>
    simp only [Step.allocBelow, Bool.and_eq_true] at hr
    simp only [Step.apply, upd] at hb
    split at hb
    · next h =>
      cases hb
      subst h
      exact ⟨Nat.le_of_ble_eq_true hr.1, Nat.le_of_ble_eq_true hr.2⟩
    · exact hs b cell hb
  | free c via dur shp =>
    simp only [Step.apply, upd] at hb
    split at hb
    · next h =>
      subst h
      cases hx : s.cells via.loc with
      | none =>
        rw [hx] at hb
        cases hb
      | some x =>
        rw [hx] at hb
        cases hb
        exact hs _ x hx
    · exact hs b cell hb
  | quarantine c via =>
    simp only [Step.apply, upd] at hb
    split at hb
    · next h =>
      subst h
      cases hx : s.cells via.loc with
      | none =>
        rw [hx] at hb
        cases hb
      | some x =>
        rw [hx] at hb
        cases hb
        exact hs _ x hx
    · exact hs b cell hb
  | revoke c via =>
    simp only [Step.apply, upd] at hb
    split at hb
    · next h =>
      subst h
      cases hx : s.cells via.loc with
      | none =>
        rw [hx] at hb
        cases hb
      | some x =>
        rw [hx] at hb
        cases hb
        exact hs _ x hx
    · exact hs b cell hb
  | crash =>
    simp only [Step.apply] at hb
    cases hx : s.cells b with
    | none =>
      rw [hx] at hb
      cases hb
    | some x =>
      rw [hx] at hb
      cases hb
      exact hs _ x hx
  | restore snap => exact absurd rfl (hres snap)
  | allocFresh c base size label kind purpose dur layout exec shp content =>
    simp only [Step.allocBelow, Bool.and_eq_true] at hr
    simp only [Step.apply, upd] at hb
    split at hb
    · next h =>
      cases hb
      subst h
      exact ⟨Nat.le_of_ble_eq_true hr.1, Nat.le_of_ble_eq_true hr.2⟩
    · exact hs b cell hb
  | crashWarm =>
    simp only [Step.apply] at hb
    cases hx : s.cells b with
    | none =>
      rw [hx] at hb
      cases hb
    | some x =>
      rw [hx] at hb
      cases hb
      exact hs _ x hx
  | _ => exact hs b cell hb

theorem cells_below_after {B : Nat} {s : State} {run : Run} (hr : run.all (Step.allocBelow B) = true)
    (hs : ∀ b cell, s.cells b = some cell → b < B ∧ cell.size ≤ 1)
    (hres : ∀ snap : Snap, .restore snap ∉ run) :
    ∀ b cell, (s.after run).cells b = some cell → b < B ∧ cell.size ≤ 1 := by
  revert hres
  induction run generalizing s with
  | nil =>
    intro _
    exact hs
  | cons r rest ih =>
    intro hres
    simp only [List.all_cons, Bool.and_eq_true] at hr
    exact ih (s := r.apply s) hr.2
      (cells_below_step hr.1 hs (fun snap heq => hres snap (heq ▸ List.mem_cons_self)))
      (fun snap hmem => hres snap (List.mem_cons_of_mem r hmem))

/-- A one-word allocation at `B` after a run whose allocations lie below `B` is memory-safe. -/
theorem allocAt_safe {B : Nat} (d : Ctx → Domain) (l : Run) (hl : l.all (Step.allocBelow B) = true)
    (hres : ∀ snap : Snap, .restore snap ∉ l) (hB : B + 1 ≤ 2 ^ 64)
    {c : Ctx} {label : Label} {kind : Kind} {purpose dur : Nat} :
    memorySafeAt ((State.empty d).after l) (.alloc c B 1 label kind purpose dur secretLayout false 0) := by
  have hinv := cells_below_after (s := State.empty d) hl (fun _ _ h => by cases h) hres
  refine ⟨fun b cell h _ => Or.inl ?_, fun cell h => ?_, fun h => (by cases h), by omega, hB, fun off ty w _ hl => ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩, fun _ _ hd => (by first | cases hd | (rw [durRegion_after _ _ hres] at hd; cases hd))⟩
  · have h1 := hinv b cell h
    exact Nat.le_trans (Nat.add_le_add_left h1.2 b) h1.1
  · exact absurd (hinv B cell h).1 (Nat.lt_irrefl B)

/-- Satisfiable: a failed size-zero allocation step creates nothing and is memory-safe. -/
theorem allocFail_zero_memorySafe {c : Ctx} {label : Label} {kind : Kind} {purpose dur owner : Nat}
    {layout : Nat → Option (Nat × Nat)} {exec : Bool} {shp : Label} (s : State) :
    MemorySafe s [.allocFail c 0 label kind purpose dur layout exec owner shp] := by
  intro k st hk
  cases k with
  | zero =>
    have h : st = .allocFail c 0 label kind purpose dur layout exec owner shp := by
      have h' := hk
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
      exact h'.symm
    subst h
    exact True.intro
  | succ k =>
    have h' := hk
    simp only [List.getElem?_cons_succ, List.getElem?_nil] at h'
    cases h'

/-- Satisfiable: a run with one transient run of summed duration 100 and one tick of 3 meets budget 10. -/
theorem budgetsMet_spec_erfuellbar :
    BudgetsMet (fun _ => some 10) (State.empty (fun _ => 0) none)
      [.spec 0 0 1 0 0 [] 100, .tick 0 3 false] := by
  refine budgetsMet_of_total (fun _ => rfl) ?_ (fun snap hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at hmem)
  intro d b hb
  cases hb
  exact Nat.le_of_ble_eq_true rfl

/-- A handle to the cell at `n`. -/
def capAt (n : Nat) : Cap := { loc := n, gen := 0, write := true }

/-- A key cell for purpose `3`, a nonce cell, a cryptographic operation with both, a data cell, a wrap of the
    key into it, and a comparison of the data cell with itself. -/
def cryptoRun : Run :=
  [.alloc 0 1 1 0 .key 3 0 secretLayout false 0, .alloc 0 2 1 0 .nonce 0 0 secretLayout false 0,
   .crypto 0 (capAt 1) (some 2) 3 none 0, .alloc 0 3 1 0 .data 0 0 secretLayout false 0, .wrap 0 (capAt 1) 3,
   .ctEq 0 (capAt 3) (capAt 3) 7 none]

theorem cryptoRun_memorySafe : MemorySafe (State.empty fun _ => 0) cryptoRun := by
  unfold MemorySafe
  exact allSteps_step (allocAt_safe (B := 1) (fun _ => 0) [] rfl (fun snap hmem => by cases hmem) (by omega))
    (allSteps_step (allocAt_safe (B := 2) (fun _ => 0) (cryptoRun.take 1) rfl (fun snap hmem => by have h2 := List.mem_of_mem_take hmem; simp only [cryptoRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h2) (by omega))
    (allSteps_step ⟨⟨List.Mem.tail _ (List.Mem.head _), _, rfl, rfl, rfl⟩, fun n hn => by
      cases hn
      exact ⟨capAt 2, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl⟩⟩
    (allSteps_step (allocAt_safe (B := 3) (fun _ => 0) (cryptoRun.take 3) rfl (fun snap hmem => by have h2 := List.mem_of_mem_take hmem; simp only [cryptoRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h2) (by omega))
    (allSteps_step ⟨⟨List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), _, rfl, rfl, rfl⟩, _, rfl, rfl,
      Nat.lt_succ_self 0, rfl, capAt 3, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl, rfl⟩
    (allSteps_step ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
      ⟨_, rfl, Nat.lt_succ_self 0⟩, _, rfl, Nat.lt_succ_self 0⟩ (allSteps_done _))))))

theorem cryptoRun_crypto : CryptoHygienic (State.empty fun _ => 0) cryptoRun := by
  unfold CryptoHygienic cryptoRun
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step ⟨⟨_, rfl, rfl, rfl, Nat.lt_succ_self 0⟩, rfl, (fun n hn => by
        cases hn
        exact ⟨⟨_, rfl, rfl, Nat.lt_succ_self 0⟩, ⟨capAt 2, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl⟩,
          fun h => by cases h⟩), (fun h => absurd h (not_tagPurpose (Nat.le_of_ble_eq_true rfl))),
        Or.inr ⟨(fun h => by cases h), (fun h => by cases h)⟩⟩
    (allSteps_step True.intro (allSteps_step ⟨⟨_, rfl, rfl, Nat.lt_succ_self 0⟩, _, rfl, rfl, rfl, capAt 3,
      ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl, rfl⟩ (allSteps_step
      ⟨fun cell h => by
        have h3 : ((State.empty fun _ => 0).after (cryptoRun.take 5)).cells (capAt 3).loc =
            some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
        change ((State.empty fun _ => 0).after (cryptoRun.take 5)).cells (capAt 3).loc = some cell at h
        rw [h3] at h
        injection h with h'
        subst h'
        decide, fun cell h => by
        have h3 : ((State.empty fun _ => 0).after (cryptoRun.take 5)).cells (capAt 3).loc =
            some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
        change ((State.empty fun _ => 0).after (cryptoRun.take 5)).cells (capAt 3).loc = some cell at h
        rw [h3] at h
        injection h with h'
        subst h'
        decide⟩
      (allSteps_done _))))))
  · intro i j _ _ dest _ _ ev _ _ hi hj hij _ _
    have h1 : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 : j < 6 := (List.getElem?_eq_some_iff.mp hj).1
    interval_cases i <;> cases hi <;> interval_cases j <;> cases hj
  · intro i j _ _ dest _ a b _ _ hi hj _ hor
    have h1 : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 : j < 6 := (List.getElem?_eq_some_iff.mp hj).1
    interval_cases i <;> cases hi <;> interval_cases j <;> cases hj <;>
      rcases hor with ⟨_, hne⟩ | ⟨_, hne⟩ <;> exact absurd rfl hne
  · intro i j _ _ dest _ via hi hj _ _
    have h1 : i < 6 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 : j < 6 := (List.getElem?_eq_some_iff.mp hj).1
    interval_cases i <;> cases hi <;> interval_cases j <;> cases hj

/-- A read of the data cell at `3`. -/
def wrapEraseEv : Event :=
  { ctx := 0, kind := .read, loc := 3, order := .na, value := 0, rf := none, width := 1, ty := 0, label := 0 }

/-- A key cell, a data cell, a wrap into the data cell, an erasure of the data cell, and a read of it:
    the erasure settles the wrapped destination word, so the read back is hygienic. -/
def wrapEraseRun : Run :=
  [.alloc 0 1 1 0 .key 3 0 secretLayout false 0, .alloc 0 3 1 0 .data 0 0 secretLayout false 0,
   .wrap 0 (capAt 1) 3, .erase 0 (capAt 3), .access 0 (capAt 3) wrapEraseEv none 0]

/-- The wrap-erase run is cryptographically hygienic: the intervening erasure, not a write, converges
    the wrap destination before the read. -/
theorem wrapErase_erfuellbar : CryptoHygienic (State.empty fun _ => 0) wrapEraseRun := by
  unfold CryptoHygienic wrapEraseRun
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step ⟨⟨_, rfl, rfl, Nat.lt_succ_self 0⟩, _, rfl, rfl, rfl, capAt 3,
      ⟨List.Mem.head _, _, rfl, rfl, rfl⟩, rfl, rfl⟩ (allSteps_step True.intro
    (allSteps_step (fun cell h => by
        have h3 : ((State.empty fun _ => 0).after (wrapEraseRun.take 4)).cells (capAt 3).loc =
            some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
        change ((State.empty fun _ => 0).after (wrapEraseRun.take 4)).cells (capAt 3).loc = some cell at h
        rw [h3] at h
        injection h with h'
        subst h'
        decide) (allSteps_done _)))))
  · intro i j _ _ dest _ _ ev _ _ hi hj hij hloc hkind
    have h1 : i < 5 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 : j < 5 := (List.getElem?_eq_some_iff.mp hj).1
    interval_cases i <;> interval_cases j <;> cases hi <;> cases hj
    exact ⟨3, _, by omega, by omega, rfl, ⟨_, rfl, Nat.le_refl 3, Nat.lt_succ_self 3⟩⟩
  · intro i j _ _ dest _ a b _ _ hi hj _ hor
    have h1 : i < 5 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 : j < 5 := (List.getElem?_eq_some_iff.mp hj).1
    interval_cases i <;> cases hi <;> interval_cases j <;> cases hj
  · intro i j _ _ dest _ via hi hj _ _
    have h1 : i < 5 := (List.getElem?_eq_some_iff.mp hi).1
    have h2 : j < 5 := (List.getElem?_eq_some_iff.mp hj).1
    interval_cases i <;> cases hi <;> interval_cases j <;> cases hj

theorem cryptoRun_constTime : ConstTime trivialDecl.constDuration (State.empty fun _ => 0) cryptoRun := by
  unfold ConstTime cryptoRun
  exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step (fun n h => by cases h; rfl) (allSteps_done _))))))

/-- The cryptographic run keeps every guarantee of A. -/
theorem cryptoRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) cryptoRun := by
  have hctx : ∀ r ∈ cryptoRun, r.ctx = 0 := oneCtx_of_all rfl
  refine ⟨⟨cryptoRun_memorySafe, ?_, ?_, ?_, cryptoRun_crypto, ?_, ?_, ?_, ?_, cryptoRun_constTime, raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, requiredOrdered_of_all rfl⟩, ?_, crashImages_of_noCrash (noCrash_of_all rfl), ?_,
      boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals (first | exact True.intro | exact releasesDeclared_of_quiet rfl | intro _hcoh)
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl

/-- A cell whose rights are kept and which is then quarantined, a cell revoked, a context spawned and a cell
    shared with it, and a cell granted to context `0`, which runs. -/
def cellRun : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .protect 0 (capAt 1) 0, .quarantine 0 { capAt 1 with write := false } 0,
   .alloc 0 2 1 0 .data 0 0 secretLayout false 0, .revoke 0 (capAt 2) 0,
   .alloc 0 3 1 0 .data 0 0 secretLayout false 0, .spawn 0 1 0, .share 0 1 (capAt 3) 0,
   .alloc 0 4 1 0 .data 0 0 secretLayout false 0, .grant 0 0 (capAt 4) none 0]

theorem cellRun_memorySafe : MemorySafe (State.empty fun _ => 0) cellRun := by
  unfold MemorySafe
  exact allSteps_step (allocAt_safe (B := 1) (fun _ => 0) [] rfl (fun snap hmem => by cases hmem) (by omega))
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
    (allSteps_step (allocAt_safe (B := 2) (fun _ => 0) (cellRun.take 3) rfl (fun snap hmem => by have h2 := List.mem_of_mem_take hmem; simp only [cellRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h2) (by omega))
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
    (allSteps_step (allocAt_safe (B := 3) (fun _ => 0) (cellRun.take 5) rfl (fun snap hmem => by have h2 := List.mem_of_mem_take hmem; simp only [cellRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h2) (by omega))
    (allSteps_step True.intro
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
    (allSteps_step (allocAt_safe (B := 4) (fun _ => 0) (cellRun.take 8) rfl (fun snap hmem => by have h2 := List.mem_of_mem_take hmem; simp only [cellRun, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq] at h2) (by omega))
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩ (allSteps_done _))))))))))

theorem cellRun_confinement : Confinement (State.empty fun _ => 0) cellRun := by
  unfold Confinement cellRun
  exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step rfl (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩ (allSteps_step True.intro
    (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩ (allSteps_done _))))))))))

theorem cellRun_shares : SharesConfinedRun (State.empty fun _ => 0) cellRun := by
  unfold SharesConfinedRun cellRun
  exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step ⟨List.Mem.head _, _, rfl, rfl, rfl⟩ (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_done _))))))))))

theorem cellRun_erasure : Erasure trivialDecl.outside (State.empty fun _ => 0) cellRun := by
  have hw2 : (Step.apply (Step.apply (State.empty fun _ => 0)
      (.alloc 0 1 1 0 .data 0 0 secretLayout false 0)) (.protect 0 (capAt 1) 0)).written = [] := rfl
  have hs2 : (Step.apply (Step.apply (State.empty fun _ => 0)
      (.alloc 0 1 1 0 .data 0 0 secretLayout false 0)) (.protect 0 (capAt 1) 0)).secretWrites = [] := rfl
  have hw4 : (Step.apply (Step.apply (Step.apply (Step.apply (State.empty fun _ => 0)
      (.alloc 0 1 1 0 .data 0 0 secretLayout false 0)) (.protect 0 (capAt 1) 0))
      (.quarantine 0 { capAt 1 with write := false } 0))
      (.alloc 0 2 1 0 .data 0 0 secretLayout false 0)).written = [] := rfl
  have hs4 : (Step.apply (Step.apply (Step.apply (Step.apply (State.empty fun _ => 0)
      (.alloc 0 1 1 0 .data 0 0 secretLayout false 0)) (.protect 0 (capAt 1) 0))
      (.quarantine 0 { capAt 1 with write := false } 0))
      (.alloc 0 2 1 0 .data 0 0 secretLayout false 0)).secretWrites = [] := rfl
  unfold Erasure cellRun
  exact allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step ⟨(by intro _ _ _ _ _ _ hw; rw [hw2] at hw; cases hw),
      (by intro _ hw; rw [hs2] at hw; cases hw)⟩
    (allSteps_step True.intro
    (allSteps_step ⟨(by intro _ _ _ _ _ _ hw; rw [hw4] at hw; cases hw),
      (by intro _ hw; rw [hs4] at hw; cases hw)⟩
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_done _))))))))))

/-- The cell run keeps every guarantee of A. -/
theorem cellRun_erfuellbar : ABundle trivialDecl hwZero (State.empty fun _ => 0) cellRun := by
  have hctx : ∀ r ∈ cellRun, r.ctx = 0 := oneCtx_of_all rfl
  have hcrypto : CryptoHygienic (State.empty fun _ => 0) cellRun := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step True.intro (allSteps_done _))))))))))
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 10 := by have hh := (List.getElem?_eq_some_iff.mp hi).1; simpa only [cellRun, List.length_cons, List.length_nil] using hh
      interval_cases i <;> simp only [cellRun] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 10 := by have hh := (List.getElem?_eq_some_iff.mp hi).1; simpa only [cellRun, List.length_cons, List.length_nil] using hh
      interval_cases i <;> simp only [cellRun] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 10 := by have hh := (List.getElem?_eq_some_iff.mp hi).1; simpa only [cellRun, List.length_cons, List.length_nil] using hh
      interval_cases i <;> simp only [cellRun] at hi <;> cases hi
  refine ⟨⟨cellRun_memorySafe, ?_, ?_, ?_, hcrypto, cellRun_erasure, cellRun_confinement, ?_, ?_, ?_,
      raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl), budgetsMet_none, ⟨?_, requiredOrdered_of_all rfl⟩, ?_, crashImages_of_noCrash (noCrash_of_all rfl), ?_,
      boundsMet_trivial, ?_, ?_⟩,
    ⟨disjointRun_of_small rfl (fun _ _ h => by cases h), lockExclusive_of_noAcquire (noAcquire_of_all rfl),
      ?_, ?_, ?_, ?_, cellRun_shares, ?_⟩, ?_, protocolsKept_none, ?_⟩
  all_goals (try refine leakFree_of_all ?_)
  all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
  all_goals first | exact True.intro | exact releasesDeclared_of_quiet rfl | rfl | (intro _ h; cases h; done) | (intro h; cases h; done) |
    exact ⟨fun h => (by rcases h with h | h <;> cases h), fun _ _ => rfl⟩ |
    exact fun _ => ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => ⟨rfl, Or.inl rfl⟩⟩

end Gabbro.Core.Ref
