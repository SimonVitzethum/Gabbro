module

public import Core.Trusted.Proofs.Ref.Independent.Runs1
public import Core.Trusted.Proofs.Ref.Independent.Runs2
public import Core.Trusted.Proofs.Ref.Independent.Runs1

/-
  Crash images are independent of the other core legs: two contexts write `6` and `5` to one word with
  atomic writes they do not order, the second persists the word and the machine crashes. The state of A has
  `6` durable, so crash consistency holds with the recovery invariant "the word holds `6`"; but the first
  write may reach durable memory after the persist, so a crash image holds `5`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Atomic writes of `5` by context `0` and of `6` by context `1`. -/
def a5 : Event := { ctx := 0, kind := .write, loc := 1, order := .rlx, value := 5, rf := none, width := 1, ty := 0 }
def a6 : Event := { ctx := 1, kind := .write, loc := 1, order := .rlx, value := 6, rf := none, width := 1, ty := 0 }

/-- After a crash the word `1` holds `6`. -/
def crash6Decl : Decl := { trivialDecl with recover := fun img => img 1 == 6 }

def runCrashImg : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .spawn 0 1 0, .share 0 1 (capAt 1),
   .access 0 (capAt 1) a5 none 0, .access 1 (capAt 1) a6 none 0, .persist 1 (capAt 1), .crash]

/-- The contents in which the first write is durable. -/
def crashImg5 : Loc → Nat := fun l => if l = 1 then 5 else 0

theorem runCrashImg_unordered : ¬ StepHb runCrashImg 3 4 := by
  have hs : ¬ stepSync runCrashImg 3 4 := not_stepSync_access (c1 := 0) (v1 := capAt 1) (e1 := a5) (a1 := none)
    (d1 := 0) rfl rfl (fun e => by cases e) (fun _ _ e => by cases e)
  have hc : (Step.access 0 (capAt 1) a5 none 0).ctx ≠ (Step.access 1 (capAt 1) a6 none 0).ctx := fun e => by cases e
  exact not_stepHb_next rfl rfl hc hs

theorem runCrashImg_consistent : CrashConsistent crash6Decl (State.empty fun _ => 0) runCrashImg := by
  unfold CrashConsistent runCrashImg
  refine allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro (allSteps_step True.intro
    (allSteps_step True.intro (allSteps_step True.intro (allSteps_step (fun img h => ?_) (allSteps_done _)))))))
  show (img 1 == 6) = true
  rcases h 1 with h1 | h1
  · rw [h1]
    rfl
  · cases h1

/-- The persist alternative of `MayPersistStep` is satisfiable with the update before the persist: the third
    step writes the word the fifth step persists, with no crash between them, before the crash at the sixth. -/
theorem mayPersistStep_erfuellbar :
    MayPersistStep (State.empty fun _ => 0) runCrashImg 3 1 6 := by
  refine Or.inr (Or.inl ⟨5, ⟨_, rfl, _, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩,
    fun h => absurd (stepHb_lt h) (by omega), by omega, ?_, by omega⟩)
  intro k hk h1 h2
  obtain rfl : k = 4 := by omega
  cases hk

/-- The first write may reach durable memory after the persist of the second: a crash image holds `5`. -/
theorem runCrashImg_image : DurableImageStep (State.empty fun _ => 0) runCrashImg 6 crashImg5 := by
  intro l
  by_cases hl : l = 1
  · subst hl
    refine Or.inl ⟨3, _, rfl, ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩, rfl, by omega,
      Or.inr (Or.inl ⟨5, ⟨_, rfl, _, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩,
        fun h => absurd (stepHb_lt h) (by omega), by omega, ?_, by omega⟩), ?_⟩
    · intro k hk h1 h2
      obtain rfl : k = 4 := by omega
      cases hk
    · intro u' hu hb hlt _
      have h2 := stepHb_lt hb
      rcases u' with _ | _ | _ | _ | _ | _ | u'
      all_goals first | omega | skip
      · exact runCrashImg_unordered hb
      · obtain ⟨r, hr, hw | hs⟩ := hu <;> cases hr <;> first | exact hw | exact hs
  · refine Or.inr (Or.inl ⟨if_neg hl, fun u hu _ _ => ?_⟩)
    obtain ⟨r, hr, hw | hs⟩ := hu
    · rcases u with _ | _ | _ | _ | _ | _ | _ | u <;> cases hr <;> first | exact hw | exact hl hw.2.symm
    · rcases u with _ | _ | _ | _ | _ | _ | _ | u <;> cases hr <;>
        first | exact hs | exact hl (Nat.le_antisymm (Nat.le_of_lt_succ hs.2.2) hs.2.1)

/-- The one live cell of the initial-word witness below. -/
def durableInitCell : Cell :=
  { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
    layout := fun _ => none, exec := false }

/-- A start whose word `0` is `9` while its durable contents are `0`. -/
def durableInitState : State :=
  { State.empty (fun _ => 0) with
    cells := fun l => if l = 0 then some durableInitCell else none,
    word := fun l => if l = 0 then 9 else 0 }

/-- A persist of the cell at `0`, then a crash. -/
def runInitPersist : Run := [.persist 0 { loc := 0, gen := 0, write := true }, .crash]

/-- The initial word is a crash image of the persist run by the third disjunct of `DurableImageStep`:
    the persist is the first step, no update happens-before it, and no update certainly persists. -/
theorem durableInitWord_erfuellbar :
    DurableImageStep durableInitState runInitPersist 1 durableInitState.word := by
  have hstep : ∀ u, u < 1 → ∀ r, runInitPersist[u]? = some r →
      r = Step.persist 0 { loc := 0, gen := 0, write := true } := by
    intro u hu r hr
    rcases u with _ | u
    · cases hr; rfl
    · omega
  have hnotupd : ∀ (u : Nat) (l : Loc), UpdatesStep durableInitState runInitPersist u l → u < 1 → False := by
    intro u l hu hu1
    obtain ⟨r, hr, hw | hs⟩ := hu
    · have hrr := hstep u hu1 r hr
      rw [hrr] at hw
      exact hw.elim
    · have hrr := hstep u hu1 r hr
      rw [hrr] at hs
      cases hs
  intro l
  by_cases hl : l = 0
  · subst hl
    refine Or.inr (Or.inr ⟨0, ⟨_, rfl, ⟨durableInitCell, rfl, Nat.le_refl 0, Nat.lt_succ_self 0⟩⟩,
      by omega, fun c hc => (Nat.not_lt_zero c hc).elim, rfl,
      fun u _ hb => (Nat.not_lt_zero u (stepHb_lt hb)).elim,
      fun u hu hu1 _ => False.elim (hnotupd u 0 hu hu1)⟩)
  · refine Or.inr (Or.inl ⟨?_, fun u hu hu1 _ => False.elim (hnotupd u l hu hu1)⟩)
    have hw0 : durableInitState.word l = 0 := if_neg hl
    rw [hw0]
    exact rfl

/-- A crash image that a write unordered with the persist leaves behind breaks only crash images. -/
theorem indep_crashImages : IndependentLeg 14 := by
  refine ⟨crash6Decl, unitPageHw, fun _ => 0, runCrashImg, ?_, fun i hi hne => ?_⟩
  · intro h
    have hc := h 6 rfl crashImg5 runCrashImg_image
    cases hc
  · skip
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_atomic rfl
      | exact runCrashImg_consistent
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
    all_goals (repeat' (first | exact allSteps_done _ | refine allSteps_step ?_ ?_))
    all_goals (try (intro i c key dest hi; rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i <;> cases hi))
    all_goals (try exact ⟨fun h => (by cases h), fun _ _ => ⟨rfl, rfl⟩⟩)
    all_goals first
      | exact True.intro
      | rfl
      | (intro _ h; cases h; done)
      | (intro h; cases h; done)
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_⟩ <;> first
          | (intro cap hc cell hcell hgen hstart
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil,
               List.mem_filter, List.mem_singleton] at hc
             obtain ⟨rfl, hne⟩ := hc
             cases hne)
          | (intro cap hc
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil] at hc)
          | (intro l r hl; cases hl)
          | (intro l; rfl))
      | (refine ⟨?_, rfl⟩
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | exact List.Mem.head _

/-- Leaving a domain with a secret not erased breaks only erasure. -/
theorem indep_erasure : IndependentLeg 5 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runErasure, ?_, fun i hi hne => ?_⟩
  · intro h
    exact (h 3 _ rfl).2 _ (List.Mem.head _) rfl
  · have hctx : ∀ r ∈ runErasure, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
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
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_⟩ <;> first
          | (intro cap hc cell hcell hgen hstart
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil,
               List.mem_filter, List.mem_singleton] at hc
             obtain ⟨rfl, hne⟩ := hc
             cases hne)
          | (intro cap hc
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil] at hc)
          | (intro l r hl; cases hl)
          | (intro l; rfl))
      | (refine ⟨?_, rfl⟩
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | exact List.Mem.head _

/-- Spawning a running context again breaks only confinement. -/
theorem indep_confinement : IndependentLeg 6 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runConfinement, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := h 0 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runConfinement, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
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
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_⟩ <;> first
          | (intro cap hc cell hcell hgen hstart
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil,
               List.mem_filter, List.mem_singleton] at hc
             obtain ⟨rfl, hne⟩ := hc
             cases hne)
          | (intro cap hc
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil] at hc)
          | (intro l r hl; cases hl)
          | (intro l; rfl))
      | (refine ⟨?_, rfl⟩
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | exact List.Mem.head _

/-- Releasing a lock not held breaks only lock discipline. -/
theorem indep_lock : IndependentLeg 7 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runLock, ?_, fun i hi hne => ?_⟩
  · intro h
    obtain ⟨r, hr⟩ := h 0 _ rfl
    cases hr
  · have hctx : ∀ r ∈ runLock, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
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
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_⟩ <;> first
          | (intro cap hc cell hcell hgen hstart
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil,
               List.mem_filter, List.mem_singleton] at hc
             obtain ⟨rfl, hne⟩ := hc
             cases hne)
          | (intro cap hc
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil] at hc)
          | (intro l r hl; cases hl)
          | (intro l; rfl))
      | (refine ⟨?_, rfl⟩
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | exact List.Mem.head _

/-- Asking a question while one is still unanswered breaks only answer provenance. -/
theorem indep_ask : IndependentLeg 8 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runAsk, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 : (1 : Nat) ≤ 0 := h 1 _ rfl
    omega
  · have hctx : ∀ r ∈ runAsk, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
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
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_⟩ <;> first
          | (intro cap hc cell hcell hgen hstart
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil,
               List.mem_filter, List.mem_singleton] at hc
             obtain ⟨rfl, hne⟩ := hc
             cases hne)
          | (intro cap hc
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil] at hc)
          | (intro l r hl; cases hl)
          | (intro l; rfl))
      | (refine ⟨?_, rfl⟩
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | exact List.Mem.head _

/-- A comparison off the declared duration breaks only constant time. -/
theorem indep_constTime : IndependentLeg 9 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runConstTime, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := h 1 _ rfl 7 rfl
    cases h1
  · have hctx : ∀ r ∈ runConstTime, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
    all_goals first | exact absurd rfl hne | omega | skip
    all_goals (try (show Required _ _; refine ⟨?_, requiredOrdered_of_all rfl⟩))
    all_goals first
      | exact raceFree_of_oneCtx hctx
      | (intro d b hb; cases hb)
      | exact budgetsMet_none
      | exact boundsMet_of_none (fun _ => rfl) (fun _ => rfl)
      | exact crashImages_of_noCrash (noCrash_of_all rfl)
      | exact protocolsKept_none
      | skip
    all_goals (try (refine CryptoHygienic.mk_of_allSteps ?_ ?_))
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
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_⟩ <;> first
          | (intro cap hc cell hcell hgen hstart
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil,
               List.mem_filter, List.mem_singleton] at hc
             obtain ⟨rfl, hne⟩ := hc
             cases hne)
          | (intro cap hc
             simp only [Step.apply, State.empty, upd, ↓reduceIte, List.not_mem_nil] at hc)
          | (intro l r hl; cases hl)
          | (intro l; rfl))
      | (refine ⟨?_, rfl⟩
         exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩)
      | exact List.Mem.head _

/-- Every core leg of A but crash consistency is independent of the others. Crash consistency is not: in a
    memory-safe run from the start it follows from crash images (`crashConsistent_of_images`). -/
theorem aCore_independent : ∀ j, j < 22 → j ≠ 13 → IndependentLeg j := by
  intro j hj hne
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · exact indep_memorySafe
  · exact indep_toctou
  · exact indep_leak
  · exact indep_downFlow
  · exact indep_crypto
  · exact indep_erasure
  · exact indep_confinement
  · exact indep_lock
  · exact indep_ask
  · exact indep_constTime
  · exact indep_race
  · exact indep_budget
  · exact indep_required
  · exact absurd rfl hne
  · exact indep_crashImages
  · exact indep_clause
  · exact indep_hold
  · exact indep_faithful
  · exact indep_outside
  · exact indep_release
  · exact indep_protocol
  · exact indep_reach
  · omega

end Gabbro.Core.Ref
