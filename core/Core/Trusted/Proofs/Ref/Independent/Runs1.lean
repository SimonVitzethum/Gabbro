module

public import Core.Trusted.Proofs.Ref.NonEmptyPinned
public import Core.Trusted.Proofs.Memory.Bytes
public import Core.Trusted.Proofs.Ref.Independent.Tools

/-
  Each of the first eleven core legs of A is independent of the others: a small run breaks it and keeps
  every other core leg.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A read of the word `1` by context `0` that finds `0`. -/
def readEv : Event := { ctx := 0, kind := .read, loc := 1, order := .na, value := 0, rf := none, width := 1, ty := 0 }

/-- Two answers to the question `1`. -/
def ans4 : Msg := { qid := 1, label := 0, payload := 4 }
def ans5 : Msg := { qid := 1, label := 0, payload := 5 }

/-- A message of label `1`. -/
def highMsg : Msg := { qid := 2, label := 1, payload := 0 }

def runMemorySafe : Run := [.access 0 (capAt 1) readEv none 0]
def runToctou : Run := [.ask 0 1, .recv 0 ans4, .recv 0 ans5, .send 0 ans4 0 false (some ans4)]
def runLeak : Run := [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .endCtx 0 0]
def runDownFlow : Run := [.send 0 highMsg 0 false none]
def runCrypto : Run := [.alloc 0 1 1 0 .key 3 0 secretLayout false 0, .access 0 (capAt 1) readEv none 0]
def runErasure : Run :=
  [.alloc 0 1 1 1 .data 0 0 secretLayout false 0, .access 0 secretCap secretEv none 0,
   .free 0 secretCap 0 0, .switchDomain 0 1 0]
def runConfinement : Run := [.spawn 0 0 0]
def runLock : Run := [.lockRelease 0 1]
def runAsk : Run := [.ask 0 1, .ask 0 1]
def runConstTime : Run := [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .ctEq 0 (capAt 1) (capAt 1) 3 none]

/-- An access through a handle never held breaks only memory safety. -/
theorem indep_memorySafe : IndependentLeg 0 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runMemorySafe, ?_, fun i hi hne => ?_⟩
  · intro h
    obtain ⟨⟨hm, _⟩, _⟩ := h 0 _ rfl
    cases hm
  · have hctx : ∀ r ∈ runMemorySafe, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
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
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          ⟨_, rfl, Nat.lt_succ_self _⟩, _, rfl, Nat.lt_succ_self _⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | exact ⟨fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide, fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide⟩
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A send resting on an answer that a newer one replaced breaks only TOCTOU freedom. -/
theorem indep_toctou : IndependentLeg 1 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runToctou, ?_, fun i hi hne => ?_⟩
  · intro h
    obtain ⟨h1, _⟩ := h 3 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runToctou, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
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
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          ⟨_, rfl, Nat.lt_succ_self _⟩, _, rfl, Nat.lt_succ_self _⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | exact ⟨fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide, fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide⟩
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A context that ends holding a live cell breaks only leak freedom. -/
theorem indep_leak : IndependentLeg 2 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runLeak, ?_, fun i hi hne => ?_⟩
  · intro h
    have ho : Owes (State.empty fun _ => 0) runLeak 1 0 (capAt 1) :=
      .made (k := 0) (st := .alloc 0 1 1 0 .data 0 0 secretLayout false 0) (size := 1) rfl rfl rfl rfl
    exact (h 1 _ rfl).1 (capAt 1) ho _ rfl rfl ⟨rfl, fun h => by change none = some _ at h; cases h⟩ rfl
  · have hctx : ∀ r ∈ runLeak, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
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
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          ⟨_, rfl, Nat.lt_succ_self _⟩, _, rfl, Nat.lt_succ_self _⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | exact ⟨fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide, fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide⟩
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_⟩ <;>
          first
            | (intro _ _ h; cases h; done)
            | (intro _ h; cases h; done)
            | (intro h; cases h; done)
            | (intro off ty w _ hl; exact ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩)
            | (intro _ _ hd; cases hd; done))

/-- A secret sent on a public channel breaks only the flow leg. -/
theorem indep_downFlow : IndependentLeg 3 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runDownFlow, ?_, fun i hi hne => ?_⟩
  · intro h
    rcases h 0 _ rfl with h1 | h1 <;> cases h1
  · have hctx : ∀ r ∈ runDownFlow, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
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
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          ⟨_, rfl, Nat.lt_succ_self _⟩, _, rfl, Nat.lt_succ_self _⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | exact ⟨fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide, fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide⟩
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A read of a key cell as data breaks only cryptographic hygiene. -/
theorem indep_crypto : IndependentLeg 4 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runCrypto, ?_, fun i hi hne => ?_⟩
  · intro h
    exact h.1 1 _ rfl _ rfl rfl
  · have hctx : ∀ r ∈ runCrypto, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx (noDrain_of_all rfl) (noDrainTo_of_all rfl)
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
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩,
          ⟨_, rfl, Nat.lt_succ_self _⟩, _, rfl, Nat.lt_succ_self _⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | exact ⟨fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide, fun cell h => by
          have h3 : ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc =
              some ({ size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live, layout := secretLayout, exec := false } : Cell) := rfl
          change ((State.empty fun _ => 0).after (runConstTime.take 1)).cells (capAt 1).loc = some cell at h
          rw [h3] at h
          injection h with h'
          subst h'
          decide⟩
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | exact faithfulAt_access_read rfl rfl rfl rfl rfl
      | exact faithfulAt_access_write rfl rfl rfl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_⟩ <;>
          first
            | (intro _ _ h; cases h; done)
            | (intro _ h; cases h; done)
            | (intro h; cases h; done)
            | (intro off ty w _ hl; exact ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩)
            | (intro _ _ hd; cases hd; done))
end Gabbro.Core.Ref
