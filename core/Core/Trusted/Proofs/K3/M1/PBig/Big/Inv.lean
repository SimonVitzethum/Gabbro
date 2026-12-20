module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
public import Core.Trusted.Proofs.K3.RunsA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The reachable-state invariant of machine A at `p_big` (assignment K3-W3): context `0`
  alone started, at a body address, in the domain its segment dictates; every cell a
  non-executable cell of label `0` of at most 512 words (a page cell is one page of at most
  `2 ^ 9` words, row `304`) in one of the three kinds the program allocates, live cells
  disjoint with a finite support list; every register, handle, message and control label is
  `0` (every size and page count is a constant, the control stays at label `0`, and the memory
  shape label `u.ref.shapeLab` stays `0`); register, handle, content, mark, ticket
  and nonce facts indexed by the program counter ranges of the segments that establish
  them. Body addresses are relative to `pBigBase`, the header length: the body
  starts at `pBigBase` and its last form, `stop`, stands at `pBigBase + 147`.
-/

/-- A handle register names a usable live cell of the given kind and purpose, writable. -/
def CapLive (s : State) (cap : Cap) (kind : Kind) (purpose : Nat) : Prop :=
  Usable s 0 cap ∧ cap.write = true ∧
    ∃ cell, s.cells cap.loc = some cell ∧ cell.kind = kind ∧ cell.purpose = purpose ∧
      0 < cell.size ∧ cell.size ≤ 512

/-- The allocation-failure facts at `p_big` at program counter `q`: after a failed
    `allocS`/`allocP` the status register is `0`, the handle register is `noCap` and is
    never used, and the cells held in the segment up to that point are exactly those the
    success-path clauses name; the failure blocks free precisely those cells. At the
    released send, the failure path (the constant-time comparison never ran) leaves
    register `6` at `0` with label `0`. -/
def PBigFailAt (q : Nat) (u : CSys) : Prop :=
  (((q = pBigBase + 24 ∨ q = pBigBase + 25 ∨ q = pBigBase + 31 ∨ q = pBigBase + 32 ∨
    q = pBigBase + 40 ∨ q = pBigBase + 41 ∨ q = pBigBase + 49 ∨ q = pBigBase + 50 ∨
    q = pBigBase + 54 ∨ q = pBigBase + 55 ∨ q = pBigBase + 62 ∨ q = pBigBase + 63 ∨
    q = pBigBase + 71 ∨ q = pBigBase + 72 ∨ q = pBigBase + 80 ∨ q = pBigBase + 81 ∨
    q = pBigBase + 88 ∨ q = pBigBase + 89 ∨ q = pBigBase + 109 ∨
    q = pBigBase + 110) →
    ((u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∨
    ((u.ctl 0).reg 8 = 1 ∧ CapLive u.ref ((u.ctl 0).cap 1) .data 0)) ∧
  ((q = pBigBase + 6 ∨ q = pBigBase + 7 ∨ q = pBigBase + 129 ∨
    q = pBigBase + 130) →
    ((u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∨
    ((u.ctl 0).reg 8 = 1 ∧ CapLive u.ref ((u.ctl 0).cap 1) .key 3)) ∧
  ((q = pBigBase + 9 ∨ q = pBigBase + 10 ∨ q = pBigBase + 11) →
    ((u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).cap 2 = noCap) ∨
    ((u.ctl 0).reg 8 = 1 ∧ CapLive u.ref ((u.ctl 0).cap 2) .nonce 0)) ∧
  ((q = pBigBase + 12 ∨ q = pBigBase + 13 ∨ q = pBigBase + 20) →
    ((u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).cap 3 = noCap) ∨
    ((u.ctl 0).reg 8 = 1 ∧ CapLive u.ref ((u.ctl 0).cap 3) .data 0)) ∧
  ((q = pBigBase + 112 ∨ q = pBigBase + 113 ∨ q = pBigBase + 122) →
    ((u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).cap 4 = noCap) ∨
    ((u.ctl 0).reg 8 = 1 ∧ CapLive u.ref ((u.ctl 0).cap 4) .data 0)) ∧
  ((q = pBigBase + 96 ∨ q = pBigBase + 97 ∨ q = pBigBase + 102 ∨
    q = pBigBase + 103) →
    ((u.ctl 0).reg 9 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∨
    ((u.ctl 0).reg 9 = 1 ∧ CapLive u.ref ((u.ctl 0).cap 1) .data 0)) ∧
  (q = pBigBase + 29 → (u.ctl 0).reg 8 = 0 ∧ (u.ctl 0).cap 1 = noCap) ∧
  (q = pBigBase + 21 ∧ (u.ctl 0).reg 8 = 0 →
    (u.ctl 0).cap 2 = noCap ∨ (u.ctl 0).cap 3 = noCap) ∧
  ((q = pBigBase + 6 ∨ q = pBigBase + 9 ∨ q = pBigBase + 12 ∨ q = pBigBase + 24 ∨
    q = pBigBase + 31 ∨ q = pBigBase + 40 ∨ q = pBigBase + 49 ∨ q = pBigBase + 54 ∨
    q = pBigBase + 62 ∨ q = pBigBase + 71 ∨ q = pBigBase + 80 ∨ q = pBigBase + 88 ∨
    q = pBigBase + 109 ∨ q = pBigBase + 112 ∨ q = pBigBase + 129) →
    (u.ctl 0).reg 8 = 0 ∨ (u.ctl 0).reg 8 = 1) ∧
  ((q = pBigBase + 7 ∨ q = pBigBase + 10 ∨ q = pBigBase + 13 ∨ q = pBigBase + 25 ∨
    q = pBigBase + 32 ∨ q = pBigBase + 41 ∨ q = pBigBase + 50 ∨ q = pBigBase + 55 ∨
    q = pBigBase + 63 ∨ q = pBigBase + 72 ∨ q = pBigBase + 81 ∨ q = pBigBase + 89 ∨
    q = pBigBase + 110 ∨ q = pBigBase + 113 ∨ q = pBigBase + 130) →
    (u.ctl 0).reg 8 = 0) ∧
  ((q = pBigBase + 96 ∨ q = pBigBase + 102) →
    (u.ctl 0).reg 9 = 0 ∨ (u.ctl 0).reg 9 = 1) ∧
  ((q = pBigBase + 97 ∨ q = pBigBase + 103) → (u.ctl 0).reg 9 = 0) ∧
  (q = pBigBase + 86 → Usable u.ref 0 ((u.ctl 0).cap 1)))

/-- The invariant of the states reachable at `p_big`. -/
structure PBigInv (u : CSys) : Prop where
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
  reg0 : (((u.ctl 0).pc ≤ pBigBase + 4 ∨ (u.ctl 0).pc = pBigBase + 28 ∨
  (u.ctl 0).pc = pBigBase + 29) → (u.ctl 0).reg 0 = 0) ∧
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

/-- A tick changes none of the reference fields the invariant reads. -/
theorem tick_fields {s : State} {c : Ctx} {d : Nat} {rd : Bool} :
    (Step.apply s (.tick c d rd)).cells = s.cells ∧
    (Step.apply s (.tick c d rd)).word = s.word ∧
    (Step.apply s (.tick c d rd)).held = s.held ∧
    (Step.apply s (.tick c d rd)).dom = s.dom ∧
    (Step.apply s (.tick c d rd)).startDom = s.startDom ∧
    (Step.apply s (.tick c d rd)).started = s.started ∧
    (Step.apply s (.tick c d rd)).ended = s.ended ∧
    (Step.apply s (.tick c d rd)).marked = s.marked ∧
    (Step.apply s (.tick c d rd)).noncesSeen = s.noncesSeen ∧
    (Step.apply s (.tick c d rd)).keysUsed = s.keysUsed ∧
    (Step.apply s (.tick c d rd)).keysOnce = s.keysOnce ∧
    (Step.apply s (.tick c d rd)).askedBy = s.askedBy ∧
    (Step.apply s (.tick c d rd)).received = s.received ∧
    (Step.apply s (.tick c d rd)).locks = s.locks ∧
    (Step.apply s (.tick c d rd)).ticket = s.ticket ∧
    (Step.apply s (.tick c d rd)).serving = s.serving ∧
    (Step.apply s (.tick c d rd)).nextTicket = s.nextTicket ∧
    (Step.apply s (.tick c d rd)).durRegion = s.durRegion ∧
    (Step.apply s (.tick c d rd)).shapeLab = s.shapeLab :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The creator field is kept by a step that does not change it and whose cells are
    generations of the cells before it. -/
theorem creator0_apply {s : State}
    (h0 : ∀ b cell, s.cells b = some cell → s.creator b cell.gen = 0) {st : Step}
    (hcr : (Step.apply s st).creator = s.creator)
    (hcell : ∀ b cell, (Step.apply s st).cells b = some cell →
      ∃ cell', s.cells b = some cell' ∧ cell'.gen = cell.gen) :
    ∀ b cell, (Step.apply s st).cells b = some cell →
      (Step.apply s st).creator b cell.gen = 0 := by
  intro b cell hb
  obtain ⟨cell', hb', hgen⟩ := hcell b cell hb
  rw [hcr, ← hgen]
  exact h0 b cell' hb'

/-- A step that changes no cell changes no creator either: every step but `alloc`
    leaves the creator field untouched, and an `alloc` always records a new cell. -/
theorem creator_apply_of_cells_eq {s : State} {st : Step}
    (h : (Step.apply s st).cells = s.cells) :
    (Step.apply s st).creator = s.creator := by
  cases st
  · -- `alloc`: the recorded cell differs; the hypothesis is contradictory.
    exfalso
    rename_i c base size label kind purpose dur layout exec shape
    have hb := congrFun h base
    have hcells : (Step.apply s (.alloc c base size label kind purpose dur layout exec
        shape)).cells = upd s.cells base (some
        { size := size, owner := s.dom c,
          gen := (s.cells base).elim 0 (fun cell => cell.gen + 1), label := label, kind := kind,
          purpose := purpose, state := CellState.live, layout := layout, exec := exec }) :=
      rfl
    rw [hcells, updAtSelf] at hb
    cases hcb : s.cells base with
    | none =>
      rw [hcb] at hb
      cases hb
    | some old =>
      rw [hcb] at hb
      simp only [Option.some.injEq] at hb
      have hgen := congrArg Cell.gen hb
      have hgen2 : old.gen + 1 = old.gen := hgen
      omega
  all_goals rfl

/-- A step whose cells are the old cells with the cell at `a` mapped by a
    generation-preserving function keeps every cell's creator at `0`, given
    the step before it did: every step but `alloc` leaves the creator field
    untouched, and an `alloc` cannot have this cell form at `a` or at its own
    base (its new cell has a fresh generation). -/
theorem creator0_apply_of_cells_upd_map {s : State} {st : Step} {a : Nat} {f : Cell → Cell}
    (hgen : ∀ cell, (f cell).gen = cell.gen)
    (h : ∀ b, (Step.apply s st).cells b =
      upd s.cells a ((s.cells a).map f) b)
    (h0 : ∀ b cell, s.cells b = some cell → s.creator b cell.gen = 0) :
    ∀ b cell, (Step.apply s st).cells b = some cell →
      (Step.apply s st).creator b cell.gen = 0 := by
  cases st
  · -- `alloc`: contradictory at its base, whichever `a` is.
    exfalso
    rename_i c base size label kind purpose dur layout exec shape
    have hbA := h base
    have hcells : (Step.apply s (.alloc c base size label kind purpose dur layout exec
        shape)).cells = upd s.cells base (some
        { size := size, owner := s.dom c,
          gen := (s.cells base).elim 0 (fun cell => cell.gen + 1), label := label, kind := kind,
          purpose := purpose, state := CellState.live, layout := layout, exec := exec }) :=
      rfl
    rw [hcells, updAtSelf] at hbA
    by_cases ha : a = base
    · subst ha
      rw [updAtSelf] at hbA
      cases hcb : s.cells a with
      | none =>
        rw [hcb] at hbA
        cases hbA
      | some old =>
        rw [hcb] at hbA
        simp only [Option.map_some, Option.some.injEq] at hbA
        have hgen2 := congrArg Cell.gen hbA
        rw [hgen old] at hgen2
        have hgen3 : old.gen + 1 = old.gen := hgen2
        omega
    · rw [updAtOther _ _ (Ne.symm ha)] at hbA
      cases hcb : s.cells base with
      | none =>
        rw [hcb] at hbA
        cases hbA
      | some old =>
        rw [hcb] at hbA
        simp only [Option.some.injEq] at hbA
        have hgen2 := congrArg Cell.gen hbA
        have hgen3 : old.gen + 1 = old.gen := hgen2
        omega
  all_goals
    intro b cell hb
    show s.creator b cell.gen = 0
    have hb' := hb
    rw [h b] at hb'
    by_cases hb1 : b = a
    · subst hb1
      rw [updAtSelf] at hb'
      cases hcv : s.cells b with
      | none =>
        rw [hcv] at hb'
        cases hb'
      | some c0 =>
        rw [hcv] at hb'
        simp only [Option.map_some, Option.some.injEq] at hb'
        subst hb'
        rw [hgen c0]
        exact h0 b c0 hcv
    · rw [updAtOther _ _ hb1] at hb'
      exact h0 b cell hb'

/-- A transient run changes none of the reference fields the invariant reads. -/
theorem spec_fields {s : State} {c : Ctx} {pc n cell w ds : Nat} {sc : List TChoice} :
    (Step.apply s (.spec c pc n cell w sc ds)).cells = s.cells ∧
    (Step.apply s (.spec c pc n cell w sc ds)).word = s.word ∧
    (Step.apply s (.spec c pc n cell w sc ds)).held = s.held ∧
    (Step.apply s (.tick c 0 false)).cells = s.cells :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A fold of label joins over labels that are all `0`, started at `0`, is `0`. -/
theorem foldl_or_zero {l : List (Nat × Nat)} :
    ∀ {a : Nat}, a = 0 → (∀ e ∈ l, e.1 = 0) → l.foldl (fun x e => x ||| e.1) a = 0 := by
  induction l with
  | nil =>
    intro a ha _
    exact ha
  | cons e l ih =>
    intro a ha hl
    have he : e.1 = 0 := hl e List.mem_cons_self
    have ha' : (a ||| e.1) = 0 := by
      rw [he, ha]
      simp only [Nat.or_zero]
    exact ih ha' (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))

/-- The open-control label of a control whose branch labels are all `0` is `0`. -/
theorem ctlLab_eq_zero_of_all_zero {l : Ctl} (hl : ∀ e ∈ l.ctl, e.1 = 0) : l.ctlLab = 0 :=
  foldl_or_zero rfl hl

/-- A fold of label joins over labels in `{0, 1 <<< 64}`, started in the set, stays in
    the set. -/
theorem foldl_or_mem {l : List (Nat × Nat)} :
    ∀ {a : Nat}, (a = 0 ∨ a = 1 <<< 64) →
      (∀ e ∈ l, e.1 = 0 ∨ e.1 = 1 <<< 64) →
      l.foldl (fun x e => x ||| e.1) a = 0 ∨ l.foldl (fun x e => x ||| e.1) a = 1 <<< 64 := by
  induction l with
  | nil =>
    intro a ha _
    exact ha
  | cons e l ih =>
    intro a ha hl
    have he : e.1 = 0 ∨ e.1 = 1 <<< 64 := hl e List.mem_cons_self
    have ha' : (a ||| e.1) = 0 ∨ (a ||| e.1) = 1 <<< 64 := by
      rcases ha with rfl | rfl <;> rcases he with h | h <;> rw [h] <;>
        simp only [Nat.or_zero, Nat.zero_or, Nat.or_self] <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl True.intro | exact Or.inr True.intro | exact
            True.intro
    exact ih ha' (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))

/-- The open-control label of a control whose branch labels lie in `{0, 1 <<< 64}` lies
    in the set. -/
theorem ctlLab_mem_of_mem {l : Ctl} (hl : ∀ e ∈ l.ctl, e.1 = 0 ∨ e.1 = 1 <<< 64) :
    l.ctlLab = 0 ∨ l.ctlLab = 1 <<< 64 :=
  foldl_or_mem (Or.inl rfl) hl

/-- The join of two zero labels is zero. -/
theorem joinLabel_eq_zero {a b : Nat} (ha : a = 0) (hb : b = 0) : joinLabel a b = 0 := by
  rw [ha, hb]
  simp only [joinLabel, Nat.zero_or]

/-- The join of two labels in `{0, 1 <<< 64}` lies in the set. -/
theorem joinLabel_mem {a b : Nat} (ha : a = 0 ∨ a = 1 <<< 64)
    (hb : b = 0 ∨ b = 1 <<< 64) : joinLabel a b = 0 ∨ joinLabel a b = 1 <<< 64 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [joinLabel, Nat.or_zero, Nat.zero_or, Nat.or_self] <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact Or.inl True.intro | exact Or.inr True.intro | exact True.intro

/-- The start state of `p_big` keeps the invariant. -/
theorem pBigInv_init {M : CodeModel} (hM : M.elaborate = elaborateText) :
    PBigInv (M.init p_big) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdomains, hdurable, -⟩ := pBig_declAt
  have hentryElab : ∀ c, (elaborateText p_big).entry c = pBigBase := by
    intro c
    rw [← pBig_code_eq hM]
    exact pBig_entry hM c
  have hinit : M.init p_big =
      codeInit (elaborateText p_big) (domainsOfText p_big) none := by
    simp only [CodeModel.init, pBig_code_eq hM, CodeModel.initDom, hdurable]
  rw [hinit]
  have hpcAll : ∀ c, ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl c).pc = pBigBase := by
    intro c
    simp only [codeInit, Ctl.init, hentryElab]
  have hpc3 : ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl 0).pc = pBigBase :=
    hpcAll 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    rfl
  · refine ⟨fun c _ => rfl, fun _ => rfl, ?_⟩
    intro h
    cases h
  · refine ⟨?_, ?_, ?_⟩
    · rw [hpc3]
    · rw [hpc3]
      omega
    · intro c _
      exact hpcAll c
  · intro c
    show domainsOfText p_big c =
      if c = 0 then (if ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl 0).pc ≤ pBigBase + 141
          then 0
        else if ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl 0).pc ≤ pBigBase + 142 then 1
        else 0) else 0
    rw [hdomains c, hpc3]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [show (pBigBase ≤ pBigBase + 141) by omega, ↓reduceIte]
    · simp only [hc0, ↓reduceIte]
  · intro c
    exact hdomains c
  · intro b cell hb
    cases hb
  · intro b b' cell cell' hb
    cases hb
  · refine ⟨[], List.nodup_nil, ?_, ?_, ?_⟩
    · intro p hp
      cases hp
    · exact Nat.zero_le _
    · intro b cell hb _
      cases hb
  · rfl
  · intro c r
    refine ⟨rfl, rfl, rfl, ?_⟩
    intro e he
    cases he
  · refine ⟨?_, ?_⟩
    · intro c r _
      rfl
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_⟩
    · intro _
      rfl
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro _
      rfl
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      rcases h with h | h
      · exact absurd h (by omega)
      · exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
  · refine ⟨?_, ?_⟩
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
    · intro h
      rw [hpc3] at h
      exact absurd h (by omega)
  · intro h
    rw [hpc3] at h
    exact absurd h (by omega)
  · intro _
    rfl
  · intro x hx
    cases hx
  · intro x hx cell _
    cases hx
  · intro x hx
    cases hx
  · intro x hx cell _
    cases hx
  · intro x hx
    cases hx
  · intro x hx cell _
    cases hx
  · apply And.intro
    · intro _
      rfl
    · apply And.intro
      · intro _
        rfl
      · apply And.intro
        · intro h
          rw [hpc3] at h
          exact absurd h (by omega)
        · apply And.intro
          · intro _
            rfl
          · apply And.intro
            · intro h
              rw [hpc3] at h
              exact absurd h (by omega)
            · intro _
              rfl
  · intro p hp
    cases hp
  · intro m hm
    cases hm
  · unfold PBigFailAt
    rw [hpc3]
    refine ⟨fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h.1 (by omega),
      fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega),
      fun h => absurd h (by omega), fun h => absurd h (by omega)⟩

  · rfl
  · rfl
  · intro b cell hb
    cases hb
end Gabbro.Core.Goal.M1
