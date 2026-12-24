module
public import Core.Trusted.Proofs.Solo.Next.Snoc
public import Core.Trusted.Proofs.Solo.Next.Twin
public import Core.Trusted.Proofs.Solo.Cells
public import Core.Trusted.Proofs.Ideal.Later.Carry

/-
  A solo execution with one more event of the program context that creates no cell (`Ev.Adds`): every step of the
  execution is a step there (`Solo.carries`).
-/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- An event the program context can add: an instruction that creates no cell, or what an instruction owes. -/
def Ev.Adds : Ev → Prop
  | .tick c _ _ | .touch c _ _ | .allocFail c .. | .free c _ _ _ | .send c .. | .ask c _ | .clause c _ | .endCtx c _ =>
    c = 0
  | .access _ e _ _ => e.ctx = 0
  | _ => False

theorem Ev.Adds.ctx_eq {e : Ev} (h : e.Adds) : e.ctx = 0 ∧ e.ofHw = false := by
  cases e <;> first | exact ⟨h, rfl⟩ | exact h.elim

section
variable {x : Execution} (hx : x.WellFormed)
include hx

theorem upTo_past {j : Nat} (hj : x.size ≤ j) : x.upTo j = x.upTo x.size := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Execution.upTo, Execution.upTo, List.range_add, List.filterMap_append, filterMap_none (l := List.map _ _),
    List.append_nil]
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact hx.end_ (Nat.le_add_right _ _)

theorem heldList_past (c : Ctx) {j : Nat} (hj : x.size ≤ j) : x.heldList c j = x.heldList c x.size := by
  have h := upTo_past hx hj
  rw [Execution.upTo, Execution.upTo] at h
  rw [Execution.heldList, Execution.heldList, h]

theorem shapeAt_past {j : Nat} (hj : x.size ≤ j) : x.shapeAt j = x.shapeAt x.size := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Execution.shapeAt, hx.end_ (Nat.le_add_right _ _)]
    exact ih (Nat.le_add_right _ _)

theorem not_past (hh : x.handoff = canonicalHandoff x.event) {i j : Nat} (h : Hb x i j) : j < x.size := by
  induction h with
  | po h => exact (hx.poIn _ _ h).2
  | sw h =>
    refine Nat.lt_of_not_le fun hj => ?_
    obtain ⟨d, h1⟩ := (h.forth (fun _ _ h => hx.hbForward _ _ (.po h)) hh).2
    cases (hx.end_ hj).symm.trans h1
  | trans _ _ _ ih => exact ih
end

section
variable {x : Execution} {hw : Hw} {e : Ev} (S : Solo x hw)
include S

theorem Solo.simple (k : Nat) (d : Ev) (h : x.event k = some d) : d.Plain := by
  rcases S.ev _ _ h with h' | h' | h' <;> cases h' <;> trivial

variable (hh : x.handoff = canonicalHandoff x.event) (ha : e.Adds)
include hh ha

theorem Solo.twin : Twin x (x.snoc 0 e) x.size where
  toBelow := snoc_below S.wf hh
  wx := S.wf
  wy := snoc_wellFormed S.wf hh ha.ctx_eq.1 ha.ctx_eq.2
  cx k b s g o l kd p h := by
    rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> exact S.wf.lt h
  cy k b s g o l kd p h := by
    rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> rcases snoc_cases S.wf h with ⟨h, _⟩ | ⟨_, rfl⟩ <;>
      first | exact h | exact ha.elim
  px := S.simple
  py k d h := by
    rcases snoc_cases S.wf h with ⟨_, h⟩ | ⟨_, rfl⟩
    · exact S.simple _ _ h
    · cases d <;> first | trivial | exact ha.elim

/-- Every step of a solo execution is a step of it with one more event of the program context. -/
theorem Solo.carries : Carries x (x.snoc 0 e) x.size where
  toBelow := snoc_below S.wf hh
  free _ := rfl
  domainAt _ h := (S.twin hh ha).domainAt h
  domainDet c i _ := (S.twin hh ha).domainDet c i i
  wordLabel l lb _ := (S.twin hh ha).wordLabel _ l lb
  cellLabel hi h := (S.twin hh ha).cellLabel hi h
  made := by
    have T := S.twin hh ha
    funext a b s g o l k p
    exact propext ⟨fun h => T.symm.created (T.cy _ _ _ _ _ _ _ _ h) h, fun h => T.created (T.cx _ _ _ _ _ _ _ _ h) h⟩
  authIdx hi h := (S.twin hh ha).authIdx hi h
  readsAt hi h := (S.twin hh ha).readsAt hi h
  silent hj h := (S.twin hh ha).silent hj h
  late {hf c j d t t' ins} h hd := by
    have T := S.twin hh ha
    rcases Nat.lt_or_ge j x.size with hj | hj
    · exact ⟨j, T.silent hj h, T.domainAt hd⟩
    · have atEnd : AtTick (x.snoc 0 e) c x.size := fun m h => by
        rw [snoc_last] at h
        cases h
        exact ha
      cases h with
      | pick k i h0 =>
          rw [heldList_past S.wf _ hj, shapeAt_past S.wf hj, ← T.heldList c (Nat.le_refl _),
            ← T.shapeAt (Nat.le_refl _)]
          exact ⟨x.size, .pick k i atEnd, T.domainAt hd⟩
      | take m q i msg h1 h2 h3 => exact absurd (not_past S.wf hh h3) (Nat.not_lt.mpr hj)
      | takeNone m q h1 h0 =>
          refine ⟨x.size + 1, .takeNone m q (.inr fun k msg h2 h3 h4 => ?_) fun m h => ?_, T.domainAt hd⟩
          · exact absurd (not_past T.wy rfl h4) (Nat.lt_irrefl _)
          · cases (T.wy.end_ (Nat.le_refl _)).symm.trans h
      | const r v => exact ⟨0, .const r v, T.domainAt hd⟩
      | arith o r a b => exact ⟨0, .arith o r a b, T.domainAt hd⟩
      | jump k => exact ⟨0, .jump k, T.domainAt hd⟩
      | branchTaken r k h1 => exact ⟨0, .branchTaken r k h1, T.domainAt hd⟩
      | branchNext r k h1 => exact ⟨0, .branchNext r k h1, T.domainAt hd⟩
      | hash r a b => exact ⟨0, .hash r a b, T.domainAt hd⟩
      | msgPresent r m => exact ⟨0, .msgPresent r m, T.domainAt hd⟩
      | msgPayload r m => exact ⟨0, .msgPayload r m, T.domainAt hd⟩
      | flushTiming => exact ⟨0, .flushTiming, T.domainAt hd⟩

end
end Gabbro.Core.Axiomatic
