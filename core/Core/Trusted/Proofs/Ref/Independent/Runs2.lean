module

public import Core.Trusted.Proofs.Ref.Independent.Tools

/-
  The remaining core legs of A but crash images and crash consistency are independent of the others:
  a small run breaks each and keeps every other core leg.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Plain writes of `5` by context `0` and of `6` by context `1`, and a read of `7` where `0` is. -/
def w5 : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
def w6 : Event := { ctx := 1, kind := .write, loc := 1, order := .na, value := 6, rf := none, width := 1, ty := 0 }
def badRead : Event := { ctx := 0, kind := .read, loc := 1, order := .na, value := 7, rf := none, width := 1, ty := 0 }

/-- A public message. -/
def pubMsg : Msg := { qid := 1, label := 0, payload := 0 }

def budgetDecl : Decl := { trivialDecl with budget := fun _ => some 0 }
def holdDecl : Decl := { trivialDecl with holdLimit := fun _ => some 0 }
def outsideDecl : Decl := { trivialDecl with outside := fun c => c == 1 }
def protoDecl : Decl := { trivialDecl with protocol := fun _ => some [] }
def reachDecl : Decl := { trivialDecl with reach := fun _ => some ([], []) }

def runRace : Run :=
  [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .spawn 0 1 0, .share 0 1 (capAt 1) 0,
   .access 0 (capAt 1) w5 none 0, .access 1 (capAt 1) w6 none 0]
def runBudget : Run := [.tick 0 1 false]
def runRequired : Run := [.require 0 1]
def runClause : Run := [.clause 0 false]
def runHold : Run := [.lockWait 0 1, .lockAcquire 0 1 1, .tick 0 1 false]
def runFaithful : Run := [.alloc 0 1 1 0 .data 0 0 secretLayout false 0, .access 0 (capAt 1) badRead none 0]
def runOutside : Run := [.spawn 0 1 0]
def runRelease : Run := [.send 0 pubMsg 0 true none]
def runProtocol : Run := [.send 0 pubMsg 0 false none]

theorem runRace_unordered : ¬ StepHb runRace 3 4 := by
  have hs : ¬ stepSync runRace 3 4 := not_stepSync_access (c1 := 0) (v1 := capAt 1) (e1 := w5) (a1 := none) (d1 := 0)
    rfl rfl ⟨(fun e => by simp only [runRace] at e; injection e with h; cases h), (fun e => by simp only [runRace] at e; injection e with h; cases h)⟩ (fun _ _ _ e => by cases e) (fun _ _ _ e => by cases e)
  have hc : (Step.access 0 (capAt 1) w5 none 0).ctx ≠ (Step.access 1 (capAt 1) w6 none 0).ctx := fun e => by cases e
  exact not_stepHb_next rfl rfl hc hs

/-- Two plain writes of different contexts after a share, unordered, break only race freedom. -/
theorem indep_race : IndependentLeg 10 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runRace, ?_, fun i hi hne => ?_⟩
  · intro h
    exact h.1 3 4 (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, rfl, rfl, ⟨rfl, fun e => (by cases e), Or.inl rfl⟩,
      Or.inl rfl, runRace_unordered, fun h' => absurd (stepHb_lt h') (by omega)⟩)
  · skip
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
    all_goals (try exact fun _ => ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => ⟨rfl, Or.inl rfl⟩⟩)
    all_goals first
      | exact True.intro
      | rfl
      | (intro _ h; cases h; done)
      | (intro h; cases h; done)
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_⟩ <;>
          first
            | (intro _ _ h; cases h; done)
            | (intro _ h; cases h; done)
            | (intro h; cases h; done)
            | (intro off ty w _ hl; exact ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩)
            | (intro _ _ hd; cases hd; done))

/-- Time beyond a budget of zero breaks only budgets. -/
theorem indep_budget : IndependentLeg 11 := by
  refine ⟨budgetDecl, unitPageHw, fun _ => 0, runBudget, ?_, fun i hi hne => ?_⟩
  · intro h
    refine Nat.not_succ_le_zero 0 (h 0 0 rfl 0 1 (Nat.zero_le _) fun m _ hm => ?_)
    obtain rfl : m = 0 := by omega
    exact ⟨(fun e => by injection e with h; cases h), (fun e => by injection e with h; cases h)⟩
  · have hctx : ∀ r ∈ runBudget, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- Requiring a point never marked breaks only order obligations. -/
theorem indep_required : IndependentLeg 12 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runRequired, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := (show Required _ _ from h).1 0 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runRequired, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A clause that does not hold breaks only the clauses. -/
theorem indep_clause : IndependentLeg 15 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runClause, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := h 0 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runClause, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- Waiting for a lock, taking it in ticket order, and time passing while holding it with a hold
    limit of zero breaks only the bounds. -/
theorem indep_hold : IndependentLeg 16 := by
  refine ⟨holdDecl, unitPageHw, fun _ => 0, runHold, ?_, fun i hi hne => ?_⟩
  · intro h
    exact Nat.not_succ_le_zero 0 ((h 2 _ rfl).2.1 1 0 0 1 rfl rfl).1
  · have hctx : ∀ r ∈ runHold, r.ctx = 0 := oneCtx_of_all rfl
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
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
      | (refine And.intro ?_ (And.intro rfl (And.intro ?_ rfl)) <;>
          first | (intro _ _ h; cases h; done) | (intro _ h; cases h; done))
      | exact True.intro
      | rfl
      | (intro _ h; cases h; done)
      | (intro h; cases h; done)
      | exact allocAt_safe (B := 1) (fun _ => 0) [] rfl (by omega)
      | exact ⟨List.Mem.head _, _, rfl, rfl, rfl⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, ⟨List.Mem.head _, _, rfl, rfl, rfl⟩⟩
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A read reporting a value it does not read breaks only faithful events. -/
theorem indep_faithful : IndependentLeg 17 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runFaithful, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := (h 1 _ rfl).2.2 rfl rfl
    cases h1
  · have hctx : ∀ r ∈ runFaithful, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | (refine ⟨?_, ?_, ?_, by omega, by omega, ?_, ?_⟩ <;>
          first
            | (intro _ _ h; cases h; done)
            | (intro _ h; cases h; done)
            | (intro h; cases h; done)
            | (intro off ty w _ hl; exact ⟨secretLayout_pos off ty w hl, secretLayout_fits off ty w hl⟩)
            | (intro _ _ hd; cases hd; done))

/-- Starting an outside party as a context breaks only outside clearance. -/
theorem indep_outside : IndependentLeg 18 := by
  refine ⟨outsideDecl, unitPageHw, fun _ => 0, runOutside, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := h 0 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runOutside, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A release on a channel without a declared release breaks only declared releases. -/
theorem indep_release : IndependentLeg 19 := by
  refine ⟨trivialDecl, unitPageHw, fun _ => 0, runRelease, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := h.1 0 _ rfl rfl
    cases h1
  · have hctx : ∀ r ∈ runRelease, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A send on a channel whose protocol allows none breaks only the protocols. -/
theorem indep_protocol : IndependentLeg 20 := by
  refine ⟨protoDecl, unitPageHw, fun _ => 0, runProtocol, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := (h 0 [] rfl).1
    cases h1 with
    | step hm _ => cases hm
  · have hctx : ∀ r ∈ runProtocol, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

/-- A send outside an empty reach breaks only reach. -/
theorem indep_reach : IndependentLeg 21 := by
  refine ⟨reachDecl, unitPageHw, fun _ => 0, runProtocol, ?_, fun i hi hne => ?_⟩
  · intro h
    have h1 := (h 0 _ rfl).2 _ rfl
    cases h1
  · have hctx : ∀ r ∈ runProtocol, r.ctx = 0 := oneCtx_of_all rfl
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
      | exact ⟨⟨List.Mem.head _, _, rfl, rfl, rfl⟩, by show (1 : Nat) < 2 ^ 64; omega, _, rfl, Nat.le_refl _, Nat.lt_succ_self _, fun _ => rfl, rfl,
          fun _ => rfl, Nat.le_refl 1, fun vp ps sz hm => by cases hm⟩
      | (refine ⟨rfl, ?_, ?_⟩ <;> intro _ h <;> first | (cases h; done) | rfl)
      | (intro cell h; cases h; intro hk; cases hk; done)
      | (refine ⟨fun _ _ h => ?_, rfl, fun _ h => ?_⟩ <;> cases h <;> done)
      | exact fun _ => rfl
      | exact Or.inr rfl
      | exact Or.inl rfl
      | exact releasesDeclared_of_quiet rfl
      | exact ⟨fun _ => rfl, fun _ h => by cases h⟩
      | exact ⟨fun _ _ => rfl, fun _ h => by cases h⟩
      | (constructor <;> first | (intro h; cases h; done) | (intro _ _; rfl))
      | exact List.Mem.head _

end Gabbro.Core.Ref
