module

public import Core.Trusted.Proofs.AB.Several.Next.Twin

/-
  An execution of B with several contexts and one more event of one of them: every step of the execution is a step there
  (`carries_snoc`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What a step below `n` reads is the same in both, where `y` records nothing. -/
theorem Peers.carried {x y : Execution} {n : Nat} (T : Peers x y n) (hf : ∀ k, y.free k = none) : Carried x y n where
  toBelow := T.toBelow
  free := hf
  domainAt _ h := T.domainAt h
  domainDet c i _ := T.domainDet c i i
  wordLabel l lb _ := T.wordLabel _ l lb
  cellLabel hi h := T.cellLabel hi h
  made := by
    funext a b s g o l k p
    exact propext ⟨fun h => T.symm.created (T.cy _ _ _ _ _ _ _ _ h) h,
      fun h => T.created (T.cx _ _ _ _ _ _ _ _ h) h⟩
  authIdx hi h := T.authIdx hi h
  readsAt hi h := T.readsAt hi h
  silent hj h := T.silent hj h

/-- Every step of an execution with several contexts is a step of it with one more event of one of them. -/
theorem carries_snoc {x : Execution} {c : Ctx} {e : Ev} (hx : x.WellFormed)
    (hh : x.handoff = canonicalHandoff x.event) (ha : e.AddsOf c) (hs : ∀ i e, x.event i = some e → e.Shared)
    (ht : x.Takes e) (hd : ∀ s c₁ c' d, x.event s = some (.spawn c₁ c' d) → d = x.domain0 c') :
    Carries x (x.snoc c e) x.size where
  toCarried := (snoc_peers hx hh ha hs ht hd).carried fun _ => rfl
  late {hf c' j d t t' ins} h hdom := by
    have T := snoc_peers hx hh ha hs ht hd
    rcases Nat.lt_or_ge j x.size with hj | hj
    · exact ⟨j, T.silent hj h, T.domainAt hdom⟩
    · have atEnd : AtTick (x.snoc c e) c' x.size := fun m h => by
        rw [snoc_last] at h
        cases h
        exact ha.elim
      cases h with
      | pick k i h0 =>
          rw [heldList_past hx _ hj, shapeAt_past hx hj, ← T.heldList c' (Nat.le_refl _),
            ← T.shapeAt (Nat.le_refl _)]
          exact ⟨x.size, .pick k i atEnd, T.domainAt hdom⟩
      | take m q i msg h1 h2 h3 => exact absurd (not_past hx hh h3) (Nat.not_lt.mpr hj)
      | takeNone m q h1 h0 =>
          refine ⟨x.size + 1, .takeNone m q (.inr fun k msg h2 h3 h4 => ?_) fun m h => ?_, T.domainAt hdom⟩
          · exact absurd (not_past T.wy rfl h4) (Nat.lt_irrefl _)
          · cases (T.wy.end_ (Nat.le_refl _)).symm.trans h
      | const r v => exact ⟨0, .const r v, T.domainAt hdom⟩
      | arith o r a b => exact ⟨0, .arith o r a b, T.domainAt hdom⟩
      | jump k => exact ⟨0, .jump k, T.domainAt hdom⟩
      | branchTaken r k h1 => exact ⟨0, .branchTaken r k h1, T.domainAt hdom⟩
      | branchNext r k h1 => exact ⟨0, .branchNext r k h1, T.domainAt hdom⟩
      | hash r a b => exact ⟨0, .hash r a b, T.domainAt hdom⟩
      | msgPresent r m => exact ⟨0, .msgPresent r m, T.domainAt hdom⟩
      | msgPayload r m => exact ⟨0, .msgPayload r m, T.domainAt hdom⟩
      | flushTiming => exact ⟨0, .flushTiming, T.domainAt hdom⟩

end Gabbro.Core.Axiomatic
