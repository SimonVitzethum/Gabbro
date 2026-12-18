module

public import Core.Trusted.Proofs.K3.M1.Inout2.MemRunsA
public import Core.Trusted.Proofs.K3.Goal.FreeInoutRunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-A invariant for `p_mem` from a free admissible start: the reference invariant
  is the canonical `MemRefInv` (a catalogue-conformant start is empty, so it is kept
  verbatim), and the control invariant keeps the canonical label, message and branch
  bookkeeping of `MemCtlInv` while the number and handle registers are free until the
  body instructions write them: register `0` is `512` from the constant on, register
  `4` is `0` from the store on, register `2` is `7` between its constant and the load,
  and register `3` is `7` at the addition. On the allocation-failure path registers `2`
  and `3` keep their free start values, since the empty handle is never used there.
  The canonical clauses that pinned the free registers before their first write are
  `True` here, at the same component positions.
-/

/-- The control invariant of context `0` for `p_mem` from a free start, apart from the
    registers and the handle correlated with the address in `MemInvFree`. -/
def MemCtlInvFree (l : Ctl) : Prop :=
  (∀ r, l.lab r = 0) ∧ (∀ r, l.rel r = false) ∧ (∀ r, l.msg r = none) ∧
  (∀ r, l.msgLab r = 0) ∧ (∀ r, l.taken r = 0) ∧ (∀ e ∈ l.ctl, e.1 = 0) ∧
  True ∧ (∀ r, l.capLab r = 0) ∧ True ∧ True ∧ True ∧ True

/-- The invariant of `p_mem` over machine A from a free start. -/
def MemInvFree (base : Nat) (u : CSys) : Prop :=
  MemRefInv u.ref ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 ∨ (u.ctl 0).pc = base + 2 ∨
    (u.ctl 0).pc = base + 3 ∨ (u.ctl 0).pc = base + 4 ∨ (u.ctl 0).pc = base + 5 ∨
    (u.ctl 0).pc = base + 6 ∨ (u.ctl 0).pc = base + 7 ∨ (u.ctl 0).pc = base + 8 ∨
    (u.ctl 0).pc = base + 9 ∨ (u.ctl 0).pc = base + 10) ∧
  (∀ c, c ≠ 0 → (u.ctl c).pc = base ∧ CtlZeroInvFree (u.ctl c)) ∧
  MemCtlInvFree (u.ctl 0) ∧
  True ∧
  (base + 1 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 512) ∧
  ((u.ctl 0).pc = base + 6 ∨ (u.ctl 0).pc = base + 7 ∨ (u.ctl 0).pc = base + 8 →
    (u.ctl 0).reg 4 = 0) ∧
  (base + 5 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ base + 8 → (u.ctl 0).reg 2 = 7) ∧
  True ∧
  ((u.ctl 0).pc = base + 8 → (u.ctl 0).reg 3 = 7) ∧
  True ∧
  ((u.ctl 0).pc = base ∨ (u.ctl 0).pc = base + 1 →
    ∀ l cell, u.ref.cells l = some cell → cell.state = .freed) ∧
  (u.ref.shapeLab = 0 ∧ (base + 2 ≤ (u.ctl 0).pc →
    ((∃ b g, (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧
      (∃ cell, u.ref.cells b = some cell ∧ cell.state = .live ∧ cell.gen = g ∧
        cell.size = 512) ∧
      (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0 ∧ b + 512 ≤ 2 ^ 64 ∧
      (u.ctl 0).reg 8 = 1 ∧ (u.ctl 0).pc ≠ base + 3 ∧
      ((u.ctl 0).pc ≤ base + 6 → u.ref.word b = 0) ∧
      (base + 7 ≤ (u.ctl 0).pc → u.ref.word b = 7) ∧
      (base + 9 ≤ (u.ctl 0).pc → (u.ctl 0).reg 3 = 14)) ∨
    ((u.ctl 0).cap 1 = noCap ∧ (u.ctl 0).reg 8 = 0 ∧
      (∀ l cell, u.ref.cells l = some cell → cell.state = .freed) ∧
      ((u.ctl 0).pc = base + 2 ∨ (u.ctl 0).pc = base + 3 ∨
        (u.ctl 0).pc = base + 9 ∨ (u.ctl 0).pc = base + 10)))))

/-- The canonical reference invariant of `p_mem` at a catalogue-conformant free start
    (no durable region, every domain `0`). -/
theorem memRefInvFree_init {s : State} (hs : AdmissibleStart s)
    (hdom : ∀ c, s.dom c = 0) (hdurn : s.durRegion = none) :
    MemRefInv s := by
  obtain ⟨hcells, hword, hheld, hended, hevents, _helapsed, hnonces, hkeysUsed, hkeysOnce,
    hlocks, hasked, hmarked, hdurableS, hdirty, hreceived, hprompted, haskedBy, hlockRank,
    hsecret, hwritten, hstarted, _hacqAt, _hacqDom, hshared, hstartDom, _hnextTicket,
    _hserving, hticket, hbypass, hsince, hrevoked, hcreator, hspawner, hforced, _hshape,
    _harch, _hdevCache, hdevPending⟩ := hs
  have hinDur : ∀ l, s.inDurable l = false := fun l => by
    simp only [State.inDurable, hdurn]
  refine ⟨fun c => congrFun hstarted c, fun c => congrFun hended c, hdom, fun c => ?_,
    hdurn, ?_, ?_, fun l => ?_, fun l => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, hnonces, hkeysUsed, hkeysOnce, hshared, hrevoked, hforced, fun l => congrFun hlocks l,
    fun c l => ?_, fun l => congrFun hlockRank l, fun c => congrFun hspawner c,
    fun l g => congrFun (congrFun hcreator l) g, hdevPending⟩
  · rw [congrFun hstartDom c]
    exact hdom c
  · intro l cell hl
    rw [congrFun hcells l] at hl
    cases hl
  · intro l₁ l₂ c₁ c₂ h1 _ h2 _
    rw [congrFun hcells l₁] at h1
    cases h1
  · rw [congrFun hword l]
    exact Or.inl (if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h)))
  · rw [congrFun hdurableS l]
    exact Or.inl (if_neg (fun h => Bool.false_ne_true (hinDur l ▸ h)))
  · intro p hp
    rw [hdirty] at hp
    cases hp
  · intro p hp
    rw [hwritten] at hp
    cases hp
  · rw [hsecret]
    rfl
  · intro p hp
    rw [hreceived] at hp
    cases hp
  · rw [hprompted]
    rfl
  · exact hasked
  · exact haskedBy
  · exact hmarked
  · intro c _
    rw [congrFun hheld c]
    exact fun p hp => (List.not_mem_nil hp).elim
  · intro l hl
    rw [hsince] at hl
    exact (List.not_mem_nil hl).elim
  · intro p hp
    rw [hbypass] at hp
    cases hp
  · rw [hevents]
    exact fun ev hev => (List.not_mem_nil hev).elim
  · rw [congrFun (congrFun hticket c) l]
    rfl

/-- A free admissible start at `p_mem` keeps the free-start invariant. -/
theorem memInvFree_init {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) {s : State} {ctl : Ctx → Ctl}
    (hs : AdmissibleStart s) (hdom : s.dom = M.initDom txt)
    (hdurn : s.durRegion = none) (hctl : AdmissibleCtl (M.code txt) ctl) :
    MemInvFree base ⟨s, ctl, fun _ => 0, []⟩ := by
  have hdom0 : ∀ c, s.dom c = 0 := fun c => (congrFun hdom c).trans (F.domainsF c)
  have hzero : ∀ c, CtlZeroInvFree (ctl c) := fun c =>
    ⟨fun r => (hctl c).2.1 r |>.1, fun r => (hctl c).2.1 r |>.2.2.2.1,
      fun r => (hctl c).2.1 r |>.2.2.2.2.1, fun r => (hctl c).2.1 r |>.2.1,
      fun r => (hctl c).2.1 r |>.2.2.1, fun r => (hctl c).2.1 r |>.2.2.2.2.2, (hctl c).2.2⟩
  have hpcinit : (ctl 0).pc = base := (hctl 0).1.trans (F.entryEq 0)
  obtain ⟨hcells, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, -,
    -, -, -, -, -, -, -, -, hshape, -, -, -⟩ := hs
  refine ⟨memRefInvFree_init hs hdom0 hdurn, Or.inl hpcinit, ?_, ?_, True.intro, ?_, ?_, ?_,
    True.intro, ?_, True.intro, ?_, ?_, ?_⟩
  · intro c _
    exact ⟨(hctl c).1.trans (F.entryEq c), hzero c⟩
  · exact ⟨fun r => (hctl 0).2.1 r |>.1, fun r => (hctl 0).2.1 r |>.2.2.2.1,
      fun r => (hctl 0).2.1 r |>.2.2.2.2.1, fun r => (hctl 0).2.1 r |>.2.1,
      fun r => (hctl 0).2.1 r |>.2.2.2.2.2,
      fun e he => by rw [(hctl 0).2.2] at he; exact (List.not_mem_nil he).elim,
      True.intro, fun r => (hctl 0).2.1 r |>.2.1, True.intro, True.intro, True.intro,
      True.intro⟩
  · intro hle
    rw [hpcinit] at hle
    omega
  · intro hle
    rw [hpcinit] at hle
    rcases hle with hle | hle | hle <;> omega
  · intro hle
    obtain ⟨hle1, -⟩ := hle
    rw [hpcinit] at hle1
    omega
  · intro hbad
    rw [hpcinit] at hbad
    omega
  · intro _ l cell hl
    rw [congrFun hcells l] at hl
    cases hl
  · exact hshape
  · intro hle
    rw [hpcinit] at hle
    omega

/-- The context starting in a free-start invariant state of `p_mem` is `0`. -/
theorem mem_ctx_eq_zero_free {base : Nat} {u : CSys} (hu : MemInvFree base u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.1.1 c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- Closing the branches of a free-start invariant control of `p_mem` keeps the
    invariant. -/
theorem memCtlInvFree_atJoin {l : Ctl} (hl : MemCtlInvFree l) (code : Code) :
    MemCtlInvFree (l.atJoin code) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, -, -, -, -⟩ := hl
  have haj := RefAB.ctl_atJoin_fields_gen code (l := l)
  refine ⟨fun r => by rw [haj.2.2.1 r]; exact h1 r,
    fun r => by rw [haj.2.2.2.2.2.1 r]; exact h2 r,
    fun r => by rw [haj.2.2.2.2.1 r]; exact h3 r, h4, h5,
    fun e he => h6 e (List.mem_filter.mp he).1,
    True.intro, h8, True.intro, True.intro, True.intro, True.intro⟩

end Gabbro.Core.Goal.M1.Inout
