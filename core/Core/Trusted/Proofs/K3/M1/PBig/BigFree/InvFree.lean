module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big.SegHelp

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The free-entry invariant of `p_big`: `PBigInv` with the entry register clause
  weakened exactly where the loader may leave an arbitrary register. At program
  counter `pBigBase + 4` the first instruction of the crypto segment writes
  register `0` (value `512`) before any instruction reads it, so the clause
  `(u.ctl 0).pc ≤ pBigBase + 4 → (u.ctl 0).reg 0 = 0` is dropped; every other
  clause is unchanged (in particular register `5` at `pBigBase + 1`, which the
  constant at `pBigBase` writes before the branch reads it). A free invariant
  state at a program counter of at least `pBigBase + 5` satisfies the canonical
  invariant, since there the dropped disjunct is false.
-/

/-- The free-entry invariant of the states reachable at `p_big` from an admissible
    start: `PBigInv` with the register-`0` entry clause dropped. -/
structure PBigInvFree (u : CSys) : Prop where
  started : ∀ c, u.ref.started c = decide (c = 0)
  ended : (∀ c, c ≠ 0 → u.ref.ended c = false) ∧
    ((u.ctl 0).pc ≠ pBigBase + 147 → u.ref.ended 0 = false) ∧ (u.ref.ended 0 = true → (u.ctl 0).pc = pBigBase + 147)
  pcRange : pBigBase ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 147 ∧ ∀ c, c ≠ 0 → (u.ctl c).pc = pBigBase
  dom : ∀ c, u.ref.dom c =
    if c = 0 then (if (u.ctl 0).pc ≤ pBigBase + 141 then 0 else if (u.ctl 0).pc ≤ pBigBase + 142 then 1 else 0)
    else 0
  startDom : ∀ c, u.ref.startDom c = 0
  cells : ∀ b cell, u.ref.cells b = some cell → (0 < cell.size ∧ cell.size ≤ 512) ∧ cell.label = 0 ∧
    cell.exec = false ∧ (∀ off, off < cell.size → cell.layout off = some (0, 1)) ∧ b + cell.size ≤ 2 ^ 64 ∧
    ((cell.kind = .data ∧ cell.purpose = 0) ∨ (cell.kind = .key ∧ cell.purpose = 3) ∨
      (cell.kind = .nonce ∧ cell.purpose = 0))
  disjoint : ∀ b b' cell cell', u.ref.cells b = some cell → u.ref.cells b' = some cell' →
    b ≠ b' → cell.state ≠ .freed → cell'.state ≠ .freed → b + cell.size ≤ b' ∨ b' + cell'.size ≤ b
  support : ∃ L : List (Nat × Nat), L.Nodup ∧ (∀ p ∈ L, 0 < p.2 ∧ p.2 ≤ 512) ∧
    L.length ≤ (u.ctl 0).pc ∧ ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
      (b, cell.size) ∈ L
  durRegion : u.ref.durRegion = none
  labs : ∀ c r, (u.ctl c).lab r = 0 ∧ (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    ∀ e ∈ (u.ctl c).ctl, e.1 = 0
  rel : (∀ c r, r ≠ 6 → (u.ctl c).rel r = false) ∧
    (pBigBase + 119 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 121 → (u.ctl 0).rel 6 = true ∧ (u.ctl 0).reg 6 < 2 ^ 64)
  reg0 : (((u.ctl 0).pc = pBigBase + 28 ∨ (u.ctl 0).pc = pBigBase + 29) → (u.ctl 0).reg 0 = 0) ∧
    (((pBigBase + 5 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 27) ∨
    (pBigBase + 30 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 141)) →
      (u.ctl 0).reg 0 = 512) ∧
    (pBigBase + 142 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 0)
  regVals : ((pBigBase + 34 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 37) ∨
  (pBigBase + 43 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 46) ∨
      (pBigBase + 57 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 59) ∨
      (pBigBase + 65 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 68) ∨
      (pBigBase + 74 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 77) ∨
      (pBigBase + 83 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 85) ∨
      (pBigBase + 91 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 93) ∨
      (pBigBase + 115 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 120) ∨
      (pBigBase + 132 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 133) → (u.ctl 0).reg 2 = 7) ∧
    (((pBigBase + 35 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 36) ∨
    (pBigBase + 44 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 45) ∨
      (u.ctl 0).pc = pBigBase + 58 ∨ (pBigBase + 66 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 67) ∨
      (pBigBase + 75 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 76) ∨ (u.ctl 0).pc = pBigBase + 84 ∨
      (u.ctl 0).pc = pBigBase + 92 ∨
      (pBigBase + 116 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 118)) → (u.ctl 0).reg 3 = 0) ∧
    ((u.ctl 0).pc = pBigBase + 95 ∨ (u.ctl 0).pc = pBigBase + 96 ∨ (u.ctl 0).pc = pBigBase + 97 ∨
      (u.ctl 0).pc = pBigBase + 98 ∨ (u.ctl 0).pc = pBigBase + 99 ∨
      (u.ctl 0).pc = pBigBase + 101 ∨ (u.ctl 0).pc = pBigBase + 102 ∨ (u.ctl 0).pc = pBigBase + 103 ∨
      (u.ctl 0).pc = pBigBase + 104 ∨ (u.ctl 0).pc = pBigBase + 105 →
      (u.ctl 0).reg 3 = 1) ∧
    ((u.ctl 0).pc = pBigBase + 1 ∨ (u.ctl 0).pc = pBigBase + 140 → (u.ctl 0).reg 5 = 1)
  capLive1 : ((u.ctl 0).pc = pBigBase + 26 ∨ (pBigBase + 33 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 37) ∨
      (pBigBase + 42 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 46) ∨ (u.ctl 0).pc = pBigBase + 51 ∨
      (pBigBase + 56 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 59) ∨
      (pBigBase + 64 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 68) ∨
      (pBigBase + 73 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 77) ∨
      (pBigBase + 82 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 85) ∨
      (pBigBase + 90 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 93) ∨
      (pBigBase + 98 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 99) ∨
      (pBigBase + 104 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 106) ∨
      (pBigBase + 111 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 119) ∨
      (u.ctl 0).pc = pBigBase + 122 → CapLive u.ref ((u.ctl 0).cap 1) .data 0) ∧
    ((pBigBase + 8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16) ∨
    (u.ctl 0).pc = pBigBase + 20 ∨ (u.ctl 0).pc = pBigBase + 21 ∨
    (pBigBase + 131 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 133) →
      CapLive u.ref ((u.ctl 0).cap 1) .key 3) ∧
    (pBigBase + 114 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 120 → CapLive u.ref ((u.ctl 0).cap 4) .data 0) ∧
    ((pBigBase + 11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 17) ∨
    (u.ctl 0).pc = pBigBase + 20 → CapLive u.ref ((u.ctl 0).cap 2) .nonce 0) ∧
    (pBigBase + 14 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 18 → CapLive u.ref ((u.ctl 0).cap 3) .data 0)
  capDistinct : ((pBigBase + 11 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 2).loc) ∧
    (pBigBase + 14 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    (pBigBase + 14 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 17 →
      ((u.ctl 0).cap 2).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    ((pBigBase + 112 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 119) ∧
      ((u.ctl 0).cap 4) ≠ noCap →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 4).loc))
  content : ((pBigBase + 117 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 118) →
      u.ref.word ((u.ctl 0).cap 1).loc = 7 ∧
        ((u.ctl 0).pc = pBigBase + 118 → u.ref.word ((u.ctl 0).cap 4).loc = 7)) ∧
    (((pBigBase + 9 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 14) ∧
      (u.ctl 0).reg 8 = 1) → u.ref.word ((u.ctl 0).cap 2).loc = 0)
  marked : pBigBase + 138 ≤ (u.ctl 0).pc → 0 ∈ u.ref.marked
  askedCount : (u.ctl 0).pc ≤ pBigBase + 143 → u.ref.askedBy.count (0, 0) = 0
  noncesWeak : ∀ x ∈ u.ref.noncesSeen, ∃ cell, u.ref.cells x.1.1 = some cell ∧
    x.1.2 ≤ cell.gen
  noncesStrict : ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
    x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = pBigBase + 15 ∨ (u.ctl 0).pc = pBigBase + 16))
  keysUsedWeak : ∀ x ∈ u.ref.keysUsed, ∃ cell, u.ref.cells x.1 = some cell ∧
    x.2 ≤ cell.gen
  keysUsedStrict : ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = pBigBase + 15 ∨ (u.ctl 0).pc = pBigBase + 16 ∨ (u.ctl 0).pc = pBigBase + 133))
  keysOnceWeak : ∀ x ∈ u.ref.keysOnce, ∃ cell, u.ref.cells x.1 = some cell ∧
    x.2 ≤ cell.gen
  keysOnceStrict : ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (u.ctl 0).pc = pBigBase + 133)
  ticketLocks : (((u.ctl 0).pc ≤ pBigBase + 134 → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc ≤ pBigBase + 134 → u.ref.nextTicket 0 = u.ref.serving 0) ∧
    (((u.ctl 0).pc = pBigBase + 135 ∨ (u.ctl 0).pc = pBigBase + 136) →
      (((u.ctl 0).pc = pBigBase + 135 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = none) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = none))) ∨
      ((u.ctl 0).pc = pBigBase + 136 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = some (0, 0)) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = some (0, 0)))))) ∧
    (pBigBase + 136 ≤ (u.ctl 0).pc → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc = pBigBase + 136 → u.ref.locks 0 = some (0, 0)) ∧
    ((u.ctl 0).pc ≠ pBigBase + 136 ∧ (u.ctl 0).pc ≠ pBigBase + 135 → u.ref.locks 0 = none))
  received : ∀ p ∈ u.ref.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64
  msgFacts : ∀ m, (u.ctl 0).msg 1 = some m → m.label = 0 ∧ m.payload < 2 ^ 64
  failCase : PBigFailAt ((u.ctl 0).pc) u
  shapeLab : u.ref.shapeLab = 0
  devPending : u.ref.devPending = []
  creator0 : ∀ b cell, u.ref.cells b = some cell → u.ref.creator b cell.gen = 0

/-- A canonical invariant state satisfies the free invariant. -/
theorem pBigInvFree_of_inv {u : CSys} (hu : PBigInv u) : PBigInvFree u :=
  ⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
    hu.support, hu.durRegion, hu.labs, hu.rel,
    ⟨fun h => hu.reg0.1 (Or.inr h), hu.reg0.2.1, hu.reg0.2.2⟩, hu.regVals, hu.capLive1, hu.capDistinct,
    hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
    hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
    hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending, hu.creator0⟩

/-- A free invariant state at a program counter beyond the entry segment satisfies
    the canonical invariant: the dropped disjunct is false there. -/
theorem pBigInv_of_invFree {u : CSys} (hpc : pBigBase + 5 ≤ (u.ctl 0).pc)
    (hu : PBigInvFree u) : PBigInv u :=
  ⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
    hu.support, hu.durRegion, hu.labs, hu.rel,
    ⟨fun h => by
      rcases h with h | h | h
      · exact absurd h (by omega)
      · exact hu.reg0.1 (Or.inl h)
      · exact hu.reg0.1 (Or.inr h), hu.reg0.2.1, hu.reg0.2.2⟩, hu.regVals, hu.capLive1, hu.capDistinct,
    hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
    hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
    hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending, hu.creator0⟩

/-- The invariant reads only the reference state and the control, not the
    microarchitectural state or the timeline: it transports across a system with the
    same reference state and control. -/
theorem pBigInvFree_same_ref_ctl {u v : CSys} (hu : PBigInvFree u) (href : v.ref = u.ref)
    (hctl : v.ctl = u.ctl) : PBigInvFree v := by
  cases v with
  | mk refv ctlv uarchv timelinev =>
    subst href
    subst hctl
    exact ⟨hu.started, hu.ended, hu.pcRange, hu.dom, hu.startDom, hu.cells, hu.disjoint,
      hu.support, hu.durRegion, hu.labs, hu.rel, hu.reg0, hu.regVals, hu.capLive1, hu.capDistinct,
      hu.content, hu.marked, hu.askedCount, hu.noncesWeak, hu.noncesStrict, hu.keysUsedWeak,
      hu.keysUsedStrict, hu.keysOnceWeak, hu.keysOnceStrict, hu.ticketLocks, hu.received,
      hu.msgFacts, hu.failCase, hu.shapeLab, hu.devPending, hu.creator0⟩

/-- A started context of a free invariant state is context `0`. -/
theorem pBig_ctx_eq_zero_free {u : CSys} (hu : PBigInvFree u) {c : Ctx}
    (hst : u.ref.started c = true) : c = 0 := by
  have hdec : decide (c = 0) = true := by
    rw [← hu.started c]
    exact hst
  simp only [decide_eq_true_eq] at hdec
  exact hdec

/-- The free start state of `p_big` keeps the free invariant: `durableOfText p_big`
    is `none`, so the reference state is the canonical empty start (its `word` is
    zero everywhere), and the entry controls are admissible (labels, release flags
    and message bookkeeping canonical; number and handle registers free, which the
    free invariant does not constrain at the entry program counter). -/
theorem pBigInvFree_init {M : CodeModel} (hM : M.elaborate = elaborateText)
    {s : State} {ctl : Ctx → Ctl} (hs : AdmissibleStart s)
    (hdom : s.dom = M.initDom p_big) (hdurr : s.durRegion = durableOfText p_big)
    (hctl : AdmissibleCtl (M.code p_big) ctl) :
    PBigInvFree ⟨s, ctl, fun _ => 0, []⟩ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, hdurable, -⟩ := pBig_declAt
  obtain ⟨hcells, -, -, hended, -, -, hnonces, hkeysUsed, hkeysOnce, hlocks, -, hmarked, -, -, hreceived,
    -, haskedBy, -, -, -, hstarted, -, -, -, hstartDom, hnextTicket, hserving, hticket, -, -, -, -, -, -,
    hshapeLab, -, -, hdevPending⟩ := hs
  have hentry : ∀ c, (ctl c).pc = pBigBase := fun c => ((hctl c).1).trans (pBig_entry hM c)
  have hpc0 : (ctl 0).pc = pBigBase := hentry 0
  have hdom0 : ∀ c, s.dom c = 0 := by
    intro c
    have h1 : s.dom c = domainsOfText p_big c := congrFun hdom c
    rw [h1]
    exact hdomains c
  have hticket0 : s.ticket 0 0 = none := congrFun (congrFun hticket 0) 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact congrFun hstarted c
  · refine ⟨fun c _ => congrFun hended c, fun _ => congrFun hended 0, ?_⟩
    intro h
    rw [congrFun hended 0] at h
    cases h
  · refine ⟨?_, ?_, ?_⟩
    · rw [hpc0]
    · rw [hpc0]
      omega
    · intro c _
      exact hentry c
  · intro c
    show s.dom c =
      if c = 0 then (if (ctl 0).pc ≤ pBigBase + 141 then 0 else if (ctl 0).pc ≤ pBigBase + 142 then 1 else 0)
      else 0
    rw [hdom0 c, hpc0]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [show (pBigBase ≤ pBigBase + 141) by omega, ↓reduceIte]
    · simp only [hc0, ↓reduceIte]
  · intro c
    show s.startDom c = 0
    rw [congrFun hstartDom c]
    exact hdom0 c
  · intro b cell hb
    rw [congrFun hcells b] at hb
    cases hb
  · intro b b' cell cell' hb
    rw [congrFun hcells b] at hb
    cases hb
  · refine ⟨[], List.nodup_nil, ?_, ?_, ?_⟩
    · intro p hp
      cases hp
    · exact Nat.zero_le _
    · intro b cell hb _
      rw [congrFun hcells b] at hb
      cases hb
  · show s.durRegion = none
    exact hdurr.trans hdurable
  · intro c r
    refine ⟨((hctl c).2.1 r).1, ((hctl c).2.1 r).2.1, ((hctl c).2.1 r).2.2.1, ?_⟩
    intro e he
    have he2 : e ∈ (ctl c).ctl := he
    rw [(hctl c).2.2] at he2
    cases he2
  · refine ⟨fun c r _ => ((hctl c).2.1 r).2.2.2.1, ?_⟩
    intro h
    rw [hpc0] at h
    exact absurd h.1 (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [hpc0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_⟩
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
  · intro h
    rw [hpc0] at h
    exact absurd h (by omega)
  · intro _
    show s.askedBy.count (0, 0) = 0
    rw [haskedBy]
    exact List.count_nil
  · intro x hx
    rw [hnonces] at hx
    cases hx
  · intro x hx
    rw [hnonces] at hx
    cases hx
  · intro x hx
    rw [hkeysUsed] at hx
    cases hx
  · intro x hx
    rw [hkeysUsed] at hx
    cases hx
  · intro x hx
    rw [hkeysOnce] at hx
    cases hx
  · intro x hx
    rw [hkeysOnce] at hx
    cases hx
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro _
      exact hticket0
    · intro _
      exact (congrFun hnextTicket 0).trans (congrFun hserving 0).symm
    · intro h
      rw [hpc0] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro _
      exact hticket0
    · intro h
      rw [hpc0] at h
      exact absurd h (by omega)
    · intro _
      exact congrFun hlocks 0
  · intro p hp
    rw [hreceived] at hp
    cases hp
  · intro m hm
    have hmsg : (ctl 0).msg 1 = none := ((hctl 0).2.1 1).2.2.2.2.1
    rw [hmsg] at hm
    cases hm
  · unfold PBigFailAt
    rw [hpc0]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h.1 (by omega),
      fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  · exact hshapeLab
  · exact hdevPending.1
  · intro b cell hb
    rw [hcells] at hb
    cases hb

end Gabbro.Core.Goal.M1
