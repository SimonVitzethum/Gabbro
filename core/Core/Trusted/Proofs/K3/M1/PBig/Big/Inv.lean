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
  disjoint with a finite support list; register `9` takes the status of the page allocations
  and is never read, so it alone may carry a label; register, handle, content, mark, ticket
  and nonce facts indexed by the program counter ranges of the segments that establish
  them. Body addresses are relative to `pBigBase`, the header length: the body
  starts at `pBigBase` and its last form, `stop`, stands at `pBigBase + 109`.
-/

/-- A handle register names a usable live cell of the given kind and purpose, writable. -/
def CapLive (s : State) (cap : Cap) (kind : Kind) (purpose : Nat) : Prop :=
  Usable s 0 cap ∧ cap.write = true ∧
    ∃ cell, s.cells cap.loc = some cell ∧ cell.kind = kind ∧ cell.purpose = purpose ∧
      0 < cell.size ∧ cell.size ≤ 512

/-- The invariant of the states reachable at `p_big`. -/
structure PBigInv (u : CSys) : Prop where
  started : ∀ c, u.ref.started c = decide (c = 0)
  ended : (∀ c, c ≠ 0 → u.ref.ended c = false) ∧
    ((u.ctl 0).pc ≠ pBigBase + 109 → u.ref.ended 0 = false) ∧ (u.ref.ended 0 = true → (u.ctl 0).pc = pBigBase + 109)
  pcRange : pBigBase ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 109 ∧ ∀ c, c ≠ 0 → (u.ctl c).pc = pBigBase
  dom : ∀ c, u.ref.dom c =
    if c = 0 then (if (u.ctl 0).pc ≤ pBigBase + 103 then 0 else if (u.ctl 0).pc ≤ pBigBase + 104 then 1 else 0)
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
  labs : ∀ c r, (r ≠ 9 → (u.ctl c).lab r = 0) ∧ (u.ctl c).capLab r = 0 ∧ (u.ctl c).msgLab r = 0 ∧
    ∀ e ∈ (u.ctl c).ctl, e.1 = 0
  rel : (∀ c r, r ≠ 6 → (u.ctl c).rel r = false) ∧
    (pBigBase + 84 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 86 → (u.ctl 0).rel 6 = true ∧ (u.ctl 0).reg 6 < 2 ^ 64)
  reg0 : (((u.ctl 0).pc ≤ pBigBase + 4 ∨ (u.ctl 0).pc = pBigBase + 17 ∨
  (u.ctl 0).pc = pBigBase + 18) → (u.ctl 0).reg 0 = 0) ∧
    (((pBigBase + 5 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 16) ∨
    (pBigBase + 19 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 103)) →
      (u.ctl 0).reg 0 = 512) ∧
    (pBigBase + 104 ≤ (u.ctl 0).pc → (u.ctl 0).reg 0 = 0)
  regVals : ((pBigBase + 21 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 24) ∨
  (pBigBase + 28 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 31) ∨
      (pBigBase + 38 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 40) ∨
      (pBigBase + 44 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 47) ∨
      (pBigBase + 51 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 54) ∨
      (pBigBase + 58 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 60) ∨
      (pBigBase + 64 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 66) ∨
      (pBigBase + 80 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 85) ∨
      (pBigBase + 93 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 94) → (u.ctl 0).reg 2 = 7) ∧
    (((pBigBase + 22 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 23) ∨
    (pBigBase + 29 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 30) ∨
      (u.ctl 0).pc = pBigBase + 39 ∨ (pBigBase + 45 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 46) ∨
      (pBigBase + 52 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 53) ∨ (u.ctl 0).pc = pBigBase + 59 ∨
      (u.ctl 0).pc = pBigBase + 65 ∨
      (pBigBase + 81 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 83)) → (u.ctl 0).reg 3 = 0) ∧
    ((u.ctl 0).pc = pBigBase + 68 ∨ (u.ctl 0).pc = pBigBase + 69 ∨ (u.ctl 0).pc = pBigBase + 70 ∨
      (u.ctl 0).pc = pBigBase + 72 ∨ (u.ctl 0).pc = pBigBase + 73 ∨ (u.ctl 0).pc = pBigBase + 74 →
      (u.ctl 0).reg 3 = 1) ∧
    ((u.ctl 0).pc = pBigBase + 1 ∨ (u.ctl 0).pc = pBigBase + 102 → (u.ctl 0).reg 5 = 1)
  capLive1 : ((u.ctl 0).pc = pBigBase + 15 ∨ (pBigBase + 20 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 24) ∨
      (pBigBase + 27 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 31) ∨ (u.ctl 0).pc = pBigBase + 34 ∨
      (pBigBase + 37 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 40) ∨
      (pBigBase + 43 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 47) ∨
      (pBigBase + 50 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 54) ∨
      (pBigBase + 57 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 60) ∨
      (pBigBase + 63 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 66) ∨
      (pBigBase + 69 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 70) ∨
      (pBigBase + 73 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 75) ∨
      (pBigBase + 78 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 84) → CapLive u.ref ((u.ctl 0).cap 1) .data 0) ∧
    ((pBigBase + 6 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 10) ∨
    (pBigBase + 92 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 94) →
      CapLive u.ref ((u.ctl 0).cap 1) .key 3) ∧
    (pBigBase + 79 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 85 → CapLive u.ref ((u.ctl 0).cap 4) .data 0) ∧
    (pBigBase + 7 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 11 → CapLive u.ref ((u.ctl 0).cap 2) .nonce 0) ∧
    (pBigBase + 8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 12 → CapLive u.ref ((u.ctl 0).cap 3) .data 0)
  capDistinct : ((pBigBase + 7 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 10 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 2).loc) ∧
    (pBigBase + 8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 10 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    (pBigBase + 8 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 11 →
      ((u.ctl 0).cap 2).loc ≠ ((u.ctl 0).cap 3).loc) ∧
    (pBigBase + 79 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 84 →
      ((u.ctl 0).cap 1).loc ≠ ((u.ctl 0).cap 4).loc))
  content : ((pBigBase + 82 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ pBigBase + 83) →
      u.ref.word ((u.ctl 0).cap 1).loc = 7 ∧
        ((u.ctl 0).pc = pBigBase + 83 → u.ref.word ((u.ctl 0).cap 4).loc = 7)) ∧
    (((u.ctl 0).pc = pBigBase + 7 ∨ (u.ctl 0).pc = pBigBase + 8) → u.ref.word ((u.ctl 0).cap 2).loc = 0)
  marked : pBigBase + 100 ≤ (u.ctl 0).pc → 0 ∈ u.ref.marked
  askedCount : (u.ctl 0).pc ≤ pBigBase + 105 → u.ref.askedBy.count (0, 0) = 0
  noncesWeak : ∀ x ∈ u.ref.noncesSeen, ∃ cell, u.ref.cells x.1.1 = some cell ∧
    x.1.2 ≤ cell.gen
  noncesStrict : ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
    x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = pBigBase + 9 ∨ (u.ctl 0).pc = pBigBase + 10))
  keysUsedWeak : ∀ x ∈ u.ref.keysUsed, ∃ cell, u.ref.cells x.1 = some cell ∧
    x.2 ≤ cell.gen
  keysUsedStrict : ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧
        ((u.ctl 0).pc = pBigBase + 9 ∨ (u.ctl 0).pc = pBigBase + 10 ∨ (u.ctl 0).pc = pBigBase + 94))
  keysOnceWeak : ∀ x ∈ u.ref.keysOnce, ∃ cell, u.ref.cells x.1 = some cell ∧
    x.2 ≤ cell.gen
  keysOnceStrict : ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
    x.2 < cell.gen ∨ cell.state ≠ .live ∨
      (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (u.ctl 0).pc = pBigBase + 94)
  ticketLocks : (((u.ctl 0).pc ≤ pBigBase + 95 → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc ≤ pBigBase + 95 → u.ref.nextTicket 0 = u.ref.serving 0) ∧
    (((u.ctl 0).pc = pBigBase + 96 ∨ (u.ctl 0).pc = pBigBase + 97) →
      (((u.ctl 0).pc = pBigBase + 96 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = none) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = none))) ∨
      ((u.ctl 0).pc = pBigBase + 97 ∧
        ((u.ref.ticket 0 0 = none ∧ u.ref.nextTicket 0 = u.ref.serving 0 ∧
          u.ref.locks 0 = some (0, 0)) ∨
        (u.ref.ticket 0 0 = some (u.ref.serving 0) ∧
          u.ref.nextTicket 0 = u.ref.serving 0 + 1 ∧ u.ref.locks 0 = some (0, 0)))))) ∧
    (pBigBase + 98 ≤ (u.ctl 0).pc → u.ref.ticket 0 0 = none) ∧
    ((u.ctl 0).pc = pBigBase + 98 → u.ref.locks 0 = some (0, 0)) ∧
    ((u.ctl 0).pc ≠ pBigBase + 98 ∧ (u.ctl 0).pc ≠ pBigBase + 97 → u.ref.locks 0 = none))
  received : ∀ p ∈ u.ref.received, p.1 = 0 ∧ p.2.label = 0 ∧ p.2.payload < 2 ^ 64
  msgFacts : ∀ m, (u.ctl 0).msg 1 = some m → m.label = 0 ∧ m.payload < 2 ^ 64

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
    (Step.apply s (.tick c d rd)).durRegion = s.durRegion :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      if c = 0 then (if ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl 0).pc ≤ pBigBase + 103
          then 0
        else if ((codeInit (elaborateText p_big) (domainsOfText p_big) none).ctl 0).pc ≤ pBigBase + 104 then 1
        else 0) else 0
    rw [hdomains c, hpc3]
    by_cases hc0 : c = 0
    · subst hc0
      simp only [show (pBigBase ≤ pBigBase + 103) by omega, ↓reduceIte]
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
    refine ⟨fun _ => rfl, rfl, rfl, ?_⟩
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

end Gabbro.Core.Goal.M1
