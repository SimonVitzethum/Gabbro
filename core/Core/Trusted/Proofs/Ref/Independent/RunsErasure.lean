module

public import Core.Trusted.Proofs.Ref.NonEmptyPinned
public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Ref.Independent.Runs1
public import Core.Trusted.Proofs.Ref.Independent.Runs2

@[expose] public section

namespace Gabbro.Core.Ref

/-- Leaving a domain with a secret not erased breaks only erasure. -/
theorem indep_erasure : IndependentLeg 5 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runErasure, ?_, fun i hi hne => ?_⟩
  · intro h
    rcases (h 3 _ rfl).2 (0, 1, 1, 0) (List.Mem.head _) rfl with
      ⟨d, _, hne, ⟨hst, _⟩, _⟩ | ⟨_, _, _, hd, _⟩
    · exact hne (decide_eq_true_iff.mp hst)
    · cases hd
  · have hleak : LeakFree (State.empty fun _ => 0) runErasure := by
      refine leakFree_of_all ?_
      unfold runErasure
      refine allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
        (allSteps_step ?_ (allSteps_done _))))
      simp only [leakFreeAtAll, leakFreeAt]
      refine ⟨?_, ?_, ?_⟩
      · intro cap hc
        simp only [Step.apply, State.empty, upd, decide_true, ↓reduceIte, List.mem_filter,
          List.mem_singleton, secretCap] at hc
        obtain ⟨h1, h2⟩ := hc
        exact (((decide_eq_false_iff_not).mp (Eq.mp (Bool.not_eq_true' _) h2)) h1).elim
      · intro l r hl
        cases hl
      · intro l
        rfl
    have hmem : MemorySafe (State.empty fun _ => 0) runErasure := by
      unfold MemorySafe runErasure
      refine allSteps_step
        (allocAt_safe (B := 1) (fun _ => 0) [] rfl (fun snap hmem => by cases hmem) (by omega))
        (allSteps_step ?_ (allSteps_step ?_ (allSteps_step True.intro (allSteps_done _))))
      · exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; exact Nat.le_of_ble_eq_true rfl, _, rfl,
          Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl, fun _ => rfl, Nat.le_refl 1,
          ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      · exact Or.inl ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, Or.inl rfl⟩
    have hctx : ∀ r ∈ runErasure, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
      | exact hleak
      | exact hmem
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
    all_goals (try refine leakFree_of_all ?_)
    all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
    all_goals (try (intro i c key dest hi; rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> cases hi))
    all_goals first
      | exact True.intro
      | rfl
      | (intro _ h; cases h; done)
      | (intro h; cases h; done)
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (fun snap hmem => by cases hmem) (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          ⟨_, rfl, Nat.lt_succ_self _⟩, _, rfl, Nat.lt_succ_self _⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; exact Nat.le_of_ble_eq_true rfl, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | exact ⟨fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          rfl, fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          rfl⟩
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | (refine ⟨?_, rfl⟩
         simp only [Usable, Step.apply, State.empty, upd, decide_true, ↓reduceIte]
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | (simp only [leakFreeAtAll, leakFreeAt, Step.apply, State.empty, upd, decide_true, ↓reduceIte,
           List.mem_filter, List.mem_singleton]
         refine ⟨?_, fun l r hl => by cases hl, fun l => rfl⟩
         intro cap hc
         obtain ⟨h1, h2⟩ := hc
         exact (((decide_eq_false_iff_not).mp (Eq.mp (Bool.not_eq_true' _) h2)) h1).elim)
      | exact releasesDeclared_of_quiet rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | exact List.Mem.head _

end Gabbro.Core.Ref
