module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursShare

/-
  Every kind of event occurs in a consistent run: the witness run is consistent and holds each of the
  33 event constructors at a known index, so every event shares its constructor index with an event of
  that run.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

theorem occursAtAlloc : occursX.event 1 = some (.alloc 0 100 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) := rfl

theorem occursAtAccess : occursX.event 11 = some (.access occursH0 occursRead none 0) := rfl

theorem occursAtErase : occursX.event 13 = some (.erase 0 occursHe) := rfl

theorem occursAtGrant : occursX.event 14 = some (.grant 0 0 occursH1 none 0) := rfl

theorem occursAtWrap : occursX.event 15 = some (.wrap 0 occursHkey 100) := rfl

theorem occursAtCrypto : occursX.event 16 = some (.crypto 0 occursHkey none 5 none 0 none) := rfl

theorem occursAtProtect : occursX.event 18 = some (.protect 0 occursHp) := rfl

theorem occursAtQuarantine : occursX.event 19 = some (.quarantine 0 occursHq) := rfl

theorem occursAtFree : occursX.event 20 = some (.free 0 occursHf 0 0) := rfl

theorem occursAtRevoke : occursX.event 21 = some (.revoke 0 occursHr) := rfl

theorem occursAtSend : occursX.event 23 = some (.send 0 ⟨0, 0, 0⟩ 0 false none) := rfl

theorem occursAtAsk : occursX.event 24 = some (.ask 0 11) := rfl

theorem occursAtSpawn : occursX.event 25 = some (.spawn 0 1 0) := rfl

theorem occursAtRecv : occursX.event 26 = some (.recv 0 ⟨11, 0, 0⟩) := rfl

theorem occursAtEndCtx : occursX.event 27 = some (.endCtx 2) := rfl

theorem occursAtJoin : occursX.event 28 = some (.join 0 2) := rfl

theorem occursAtEndCtx99 : occursX.event 29 = some (.endCtx 99) := rfl

theorem occursAtSwitchDomain : occursX.event 49 = some (.switchDomain 0 1) := rfl

theorem occursAtClockRead : occursX.event 31 = some (.clockRead 0 0) := rfl

theorem occursAtLockAcquire : occursX.event 32 = some (.lockAcquire 0 0 5) := rfl

theorem occursAtLockRelease : occursX.event 33 = some (.lockRelease 0 0) := rfl

theorem occursAtCtEq : occursX.event 34 = some (.ctEq 0 occursH0 occursH0 0 none none) := rfl
theorem occursAtCrash : occursX.event 0 = some .crash := rfl
theorem occursAtPersist : occursX.event 12 = some (.persist 0 occursH0) := rfl
theorem occursAtMark : occursX.event 39 = some (.mark 0 9) := rfl
theorem occursAtRequire : occursX.event 40 = some (.require 0 9) := rfl

theorem occursAtFence : occursX.event 36 = some (.fence 0 .na) := rfl
theorem occursAtClause : occursX.event 37 = some (.clause 0 true) := rfl
theorem occursAtFault : occursX.event 41 = some (.fault 1000 0) := rfl
theorem occursAtLockWait : occursX.event 30 = some (.lockWait 0 0) := rfl
theorem occursAtTick : occursX.event 38 = some (.tick 0 0 false) := rfl
theorem occursAtTouch : occursX.event 50 = some (.touch 0 0 0) := rfl
theorem occursAtSpec : occursX.event 51 = some (.spec 0 0 0 0 0 [] 0) := rfl
theorem occursAtNoise : occursX.event 52 = some (.noise 0 0) := rfl

theorem occursAtWriteBack : occursX.event 53 = some (.writeBack 1000) := rfl

theorem occursAtGlitch : occursX.event 54 = some (.glitch 0 0 0 0 ⟨0, 0, false⟩) := rfl

theorem occursAtPreempt : occursX.event 55 = some (.preempt 0 1 []) := rfl

/-- The events of the allocation-failure witness run: one failed allocation. -/
def evsAF : List Ev := [.allocFail 0 1 0 .data 0 0 (fun _ => none) false]

/-- The allocation-failure witness run: a single event, the failed allocation. -/
def xAF : Execution := Execution.ofList evsAF (fun _ => 0)

/-- The only event of the allocation-failure run is its failed allocation at index `0`. -/
theorem xAF_cases : ∀ i e, xAF.event i = some e →
    i = 0 ∧ e = .allocFail 0 1 0 .data 0 0 (fun _ => none) false := by
  intro i e h
  have h' : evsAF[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi : i = 0 := by omega
  subst hi
  rw [show evsAF[0]? = some (.allocFail 0 1 0 .data 0 0 (fun _ => none) false) from rfl] at h'
  exact ⟨rfl, (Option.some.inj h').symm⟩

/-- The failed allocation synchronises with nothing. -/
theorem xAF_noSw : ∀ i j, ¬ Sw xAF i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩⟩
  · rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- The allocation-failure run is well formed. -/
theorem xAF_wf : xAF.WellFormed := ofList_wellFormed _ _ xAF_noSw

/-- Spatial safety of the allocation-failure run: it has no access and no comparison. -/
theorem xAF_spatial : Spatial xAF := by
  refine ⟨?_, fun i _ _ _ _ _ _ hi => by
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq⟩
  intro i h e a d hi
  rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Temporality of the allocation-failure run: the failed allocation uses no handle, ends no cell and
    creates none. -/
theorem xAF_temporal : Temporal xAF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hev huses
    rcases xAF_cases i ev hev with ⟨_, rfl⟩
    cases huses
  · intro i c key dest hev
    rcases xAF_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xAF_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rcases xAF_cases _ _ heq with ⟨_, h2⟩ <;> cases h2
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, _, heq⟩ := hca
    rcases xAF_cases _ _ heq with ⟨_, heq⟩; cases heq

/-- Disjointness of the allocation-failure run: it creates no cell. -/
theorem xAF_disjoint : Disjoint xAF := by
  have hsize : ∀ a b s g o l k p, xAF.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    rcases xAF_cases _ _ heq with ⟨_, heq⟩; cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  obtain ⟨c, dur, _, _, heq⟩ := ha
  rcases xAF_cases _ _ heq with ⟨_, heq⟩; cases heq

/-- Race freedom of the allocation-failure run: it has no access. -/
theorem xAF_raceFree : RaceFree xAF := by
  intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
  rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Currency of the allocation-failure run: it has no access, send or grant. -/
theorem xAF_current : Current xAF := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c m ch r a hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c d h a shp hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- The allocation-failure run leaks nothing: it ends no context. -/
theorem xAF_noLeak : NoLeak xAF := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h hi _
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c l r hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
    · intro w hw hwi
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c d h hi _
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c d l r hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
    · intro w hw hwi
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c₀ c hsx l r hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
    · intro w hw hwi
      rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Confinement of the allocation-failure run: it grants nothing. -/
theorem xAF_confined : Confined xAF := by
  intro i c d h a shp hi
  rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Lock discipline of the allocation-failure run: it acquires and releases no lock. -/
theorem xAF_lockDiscipline : LockDiscipline xAF := by
  constructor
  · intro i c l rank hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c l hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Answer provenance of the allocation-failure run: the failed allocation cites no answer. -/
theorem xAF_askProvenance : AskProvenance xAF := by
  intro i e a c m hi hc _
  rcases xAF_cases i e hi with ⟨_, rfl⟩
  cases hc

/-- Constant time of the allocation-failure run: it compares nothing. -/
theorem xAF_constTime : ConstTime xAF (some 0) := by
  intro i c a b dur fa fb n hi _
  rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- No downward flow in the allocation-failure run: it sends nothing. -/
theorem xAF_noDownFlow : NoDownFlow xAF := by
  intro i c m ch r a hi
  rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Cryptographic hygiene of the allocation-failure run: it accesses, encrypts, wraps and compares
    nothing. -/
theorem xAF_cryptoHygiene : CryptoHygiene xAF := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c key nonce purpose algo d nf hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c key dest hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq
  · intro i c a b dur fa fb hct
    rcases xAF_cases i _ hct with ⟨_, heq⟩; cases heq
  · intro i c key dest hi
    rcases xAF_cases _ _ hi with ⟨_, heq⟩; cases heq

/-- Erasure of the allocation-failure run: it switches no domain. -/
theorem xAF_erasure : Erasure xAF (fun _ => false) := by
  refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
  all_goals rcases xAF_cases _ _ hi with ⟨_, heq⟩ <;> cases heq

/-- Budgets of the allocation-failure run: its only event takes no time. -/
theorem xAF_budgetsMet : BudgetsMet xAF (fun _ => some 0) := by
  intro d b hb is hnodup _ hall
  have hzero : (is.filterMap fun i => (xAF.event i).map Ev.archDuration).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    rcases (Option.map_eq_some_iff.mp hxi) with ⟨e, hev, rfl⟩
    rcases xAF_cases i e hev with ⟨_, rfl⟩
    rfl
  rw [hzero]
  exact Nat.zero_le b

/-- The allocation-failure run is consistent. -/
theorem xAF_consistent : Consistent xAF (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) :=
  ⟨xAF_wf, xAF_spatial, xAF_temporal, xAF_disjoint, xAF_raceFree, xAF_current, xAF_noLeak,
    xAF_confined, xAF_lockDiscipline, xAF_askProvenance, xAF_constTime, xAF_noDownFlow,
    xAF_cryptoHygiene, xAF_erasure, xAF_budgetsMet, required_ofList _ _ rfl, crash_ofList _ _ rfl,
    exclusive_ofList _ _ rfl, readsFromReal_ofList _ _ rfl⟩

/-- The failed allocation occurs in the allocation-failure run at index `0`. -/
theorem occursAtAllocFail : xAF.event 0 = some (.allocFail 0 1 0 .data 0 0 (fun _ => none) false) := rfl

/-- Independence of the guarantee predicates: for each guarantee some execution breaks it and satisfies all
    others, with the parameters (`d`, budget, recover, outside) chosen freely per witness. This is
    predicate independence over abstract executions, not independence over executions of a code; the goal's
    `NonVacuous` in `Goal.Statement` is the code-realised form. (Moved here from Tier 1: no leg of the goal
    over Tier 1 uses it.) -/
def GuaranteesIndependent : Prop :=
  ∀ k, k < guaranteeCount → ∃ (x : Execution) (d : Option Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) →
    Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool),
    (∀ j, j < guaranteeCount → j ≠ k → (GuaranteeList x d budget recover outside)[j]!) ∧
      ¬ (GuaranteeList x d budget recover outside)[k]!

/-- Every kind of event occurs in some consistent run, with the parameters (`d`, budget, recover, outside)
    chosen freely per event kind. -/
def EveryEventOccurs : Prop :=
  ∀ e : Ev, ∃ (x : Execution) (d : Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool), Consistent x d budget recover outside ∧ ∃ i f, x.event i = some f ∧
      f.ctorIdx = e.ctorIdx

/-- B's guarantee predicates are not degenerate: they are independent over abstract executions, and every
    kind of event occurs in a consistent run, the parameters chosen freely per witness in both. -/
def NonVacuousB : Prop :=
  GuaranteesIndependent ∧ EveryEventOccurs

/-- Every kind of event occurs in a consistent run. -/
theorem everyEventOccurs : EveryEventOccurs := by
  intro e
  cases e with
  | alloc _ _ _ _ _ _ _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 1, _, occursAtAlloc, rfl⟩
  | allocFail _ _ _ _ _ _ _ _ => exact ⟨xAF, 0, (fun _ => some 0), (fun _ => true), (fun _ => false), xAF_consistent, 0, _, occursAtAllocFail, rfl⟩
  | free _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 20, _, occursAtFree, rfl⟩
  | access _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 11, _, occursAtAccess, rfl⟩
  | send _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 23, _, occursAtSend, rfl⟩
  | recv _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 26, _, occursAtRecv, rfl⟩
  | grant _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 14, _, occursAtGrant, rfl⟩
  | quarantine _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 19, _, occursAtQuarantine, rfl⟩
  | endCtx _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 27, _, occursAtEndCtx, rfl⟩
  | fault _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 41, _, occursAtFault, rfl⟩
  | lockWait _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 30, _, occursAtLockWait, rfl⟩
  | touch _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 50, _, occursAtTouch, rfl⟩
  | spec _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 51, _, occursAtSpec, rfl⟩
  | noise _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 52, _, occursAtNoise, rfl⟩
  | writeBack _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 53, _, occursAtWriteBack, rfl⟩
  | spawn _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 25, _, occursAtSpawn, rfl⟩
  | join _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 28, _, occursAtJoin, rfl⟩
  | switchDomain _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 49, _, occursAtSwitchDomain, rfl⟩
  | clockRead _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 31, _, occursAtClockRead, rfl⟩
  | crypto _ _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 16, _, occursAtCrypto, rfl⟩
  | wrap _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 15, _, occursAtWrap, rfl⟩
  | lockAcquire _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 32, _, occursAtLockAcquire, rfl⟩
  | lockRelease _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 33, _, occursAtLockRelease, rfl⟩
  | ask _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 24, _, occursAtAsk, rfl⟩
  | ctEq _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 34, _, occursAtCtEq, rfl⟩
  | crash => exact ⟨occursX, 0, _, _, _, occursConsistent, 0, _, occursAtCrash, rfl⟩
  | persist _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 12, _, occursAtPersist, rfl⟩
  | mark _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 39, _, occursAtMark, rfl⟩
  | require _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 40, _, occursAtRequire, rfl⟩
  | protect _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 18, _, occursAtProtect, rfl⟩
  | fence _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 36, _, occursAtFence, rfl⟩
  | revoke _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 21, _, occursAtRevoke, rfl⟩
  | erase _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 13, _, occursAtErase, rfl⟩
  | clause _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 37, _, occursAtClause, rfl⟩
  | share _ _ _ => exact ⟨xShare, 0, _, _, _, xShare_consistent, 1, _, rfl, rfl⟩
  | tick _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 38, _, occursAtTick, rfl⟩
  | glitch _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 54, _, occursAtGlitch, rfl⟩
  | preempt _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 55, _, occursAtPreempt, rfl⟩

/-- Well-formedness with a crash is satisfiable: the occurrence witness is well formed and its first event is a crash. -/
theorem wellFormed_erfuellbar : ∃ x : Execution, x.WellFormed ∧ ∃ k, x.event k = some .crash :=
  ⟨occursX, occursConsistent.wellFormed, 0, occursAtCrash⟩

end Gabbro.Core.Axiomatic
