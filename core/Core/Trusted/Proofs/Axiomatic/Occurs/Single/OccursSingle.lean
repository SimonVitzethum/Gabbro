module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursShare
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-!
  A one-event execution with no handle use, no cited answer and none of the gated event kinds is
  consistent at trivial parameters (`consistent_single_dev`, moved here for file size).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A one-event execution whose only event is no access, allocation, comparison, cryptographic
    operation, wrap, lock, grant, send, end, switch, preemption, free, quarantine, revoke or crash
    and which uses no handle and cites no answer is consistent at trivial parameters: every
    guarantee quantifies over events of those other kinds, and the remaining ones hold of a list
    with no requirement, crash, acquisition or reads-from. -/
theorem consistent_single_dev (e0 : Ev)
    (hmem : ∀ i e, (Execution.ofList [e0] (fun _ => 0)).event i = some e → i = 0 ∧ e = e0)
    (huses : ∀ c h, e0.Uses c h → False)
    (hcites : e0.cites = none)
    (hidx : ∀ k ∈ ([2, 17, 13, 12, 0, 1, 6, 20, 7, 10, 36, 14, 15, 29, 5, 3, 22, 27, 25, 16, 8, 38, 49, 50, 39, 57] :
      List Nat), e0.ctorIdx ≠ k)
    (hres : e0 ≠ .restore) (hfork : e0 ≠ .fork)
    (hct : e0.isCtEq = false) (hreq : e0.isRequire = false) (hcrash : e0.isCrash = false)
    (hacq : e0.isAcquire = false) (hnorf : e0.noRf = true) :
    Consistent (Execution.ofList [e0] (fun _ => 0)) (fun ch => ch) (some 0) (fun _ => none) (fun _ => true)
      (fun _ => false) true := by
  have hcontra : ∀ {ctor : Ev} {i : Nat},
      (Execution.ofList [e0] (fun _ => 0)).event i = some ctor →
      ctor.ctorIdx ∈ ([2, 17, 13, 12, 0, 1, 6, 20, 7, 10, 36, 14, 15, 29, 5, 3, 22, 27, 25, 16, 8, 38, 49, 50, 39, 57] :
        List Nat) → False := by
    intro ctor i hi hk
    exact hidx _ hk (congrArg Ev.ctorIdx (hmem i _ hi).2).symm
  have hnoSw : ∀ i j, ¬ Sw (Execution.ofList [e0] (fun _ => 0)) i j := by
    intro i j h
    rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj, _, _⟩ |
      ⟨c, c', _shp, hi, _, _⟩ | ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ |
      ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, _, _, hi, hj, _, _, hij, _⟩ |
      ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
      ⟨_, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ | ⟨_, _, _, hn, hj⟩ | ⟨_, _, _, hi, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _⟩
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ |
        ⟨⟨_, ho⟩, hi⟩ | ⟨_, _, _, _, _, hi, _, _⟩ |
        ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨hi, _⟩ |
        ⟨_, _, _, hi, _⟩⟩ <;>
        first
          | exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
          | (rcases hi with hi | hi <;>
              exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl)))
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · have hi0 := (hmem i _ hi).1
      have hj0 := (hmem j _ hj).1
      omega
    · have hi0 := (hmem i _ hi).1
      have hj0 := (hmem j _ hj).1
      omega
    · have hi0 := (hmem i _ hi).1
      have hj0 := (hmem j _ hj).1
      omega
    · obtain ⟨hdev, -, -, hlt, -, -, -⟩ := hn
      have hi0 := (hmem i _ hdev).1
      have hj0 := (hmem j _ hj).1
      omega
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
    · exact hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))
  refine ⟨ofList_wellFormed _ _ hnoSw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    required_ofList _ _ ?_, crash_ofList _ _ ?_, exclusive_ofList _ _ ?_,
    readsFromReal_ofList _ _ ?_⟩
  · refine ⟨?_, spatialCompare_ofList _ _ ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i h e a d hi
        exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
      · intro i h e hi
        exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · simp only [List.all_cons, List.all_nil, hct, Bool.not_false, Bool.and_true]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      obtain ⟨_, rfl⟩ := hmem i ev hi
      exact (huses c h hu).elim
    · intro i c key dest hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c key nl v purpose algo dur nf hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro f g base gen hf _
      rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
        exact (hcontra heq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 h1 _
      rcases h1 with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        exact (hcontra heq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i l w hh ee hi hn
      have hi0 := (hmem i _ hi).1
      have hlt := hn.2.2.2.1
      omega
    · intro i l hi
      exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i h e v hi
      exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i h e v w hi _
      exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · refine ⟨?_, ?_⟩
    · intro a b s g o l k p hCr
      rcases hCr with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        exact (hcontra heq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 h1 _ _ _ _
      rcases h1 with ⟨c, dur, ly, shp, heq⟩ | ⟨c, dur, ly, shp, cv, heq⟩ <;>
        exact (hcontra heq (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hne hloc hw hna
      exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i j h e a d l w hh ee hi _ _ _ _
      exact (hcontra hi (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i j l w hh ee h e a d _ hj _ _ _
      exact (hcontra hj (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i j h e a d h' e' v w _ hdrain _ _
      exact (hcontra hdrain (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i j h' e' v w h e a d hdrain _ _ _
      exact (hcontra hdrain (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c m ch r a hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c d h a shp hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hev _
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c l r shp hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c d h shp hev _
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c d l r shp hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c₀ c hs l r shp hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · intro i c d h a shp hev
    exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · refine ⟨?_, ?_⟩
    · intro i c l rank hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c l hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · intro i e a c m hi hc _
    obtain ⟨_, rfl⟩ := hmem i e hi
    rw [hcites] at hc
    cases hc
  · intro i c a b dur fa fb told n hev _
    exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · intro i c m ch r a hev
    exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i h e a d hev _
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c key nonce purpose algo d nf hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c key dest hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c a b dur fa fb told hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c key dest j h e a d hev _ _ _
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c key dest j c' a b dur fa fb told hev _ _ _
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c key dest j c' h hev _ _ _
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i hev
      obtain ⟨_, he0⟩ := hmem i _ hev
      exact hres he0.symm
    · intro i hev
      obtain ⟨_, he0⟩ := hmem i _ hev
      exact hfork he0.symm
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro i c d' shp hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i c d' shp hev
      exact (hcontra hev (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i h hend
      rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        exact (hcontra he (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
    · intro i h hend
      rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        exact (hcontra he (by simp only [List.mem_cons, List.not_mem_nil, or_false]; repeat (first | exact Or.inl rfl | apply Or.inr | exact rfl))).elim
  · intro d b hb
    cases hb
  · simp only [List.all_cons, List.all_nil, hreq, Bool.not_false, Bool.and_true]
  · simp only [List.all_cons, List.all_nil, hcrash, Bool.not_false, Bool.and_true]
  · simp only [List.all_cons, List.all_nil, hacq, Bool.not_false, Bool.and_true]
  · simp only [List.all_cons, List.all_nil, hnorf, Bool.and_true]



end Gabbro.Core.Axiomatic
