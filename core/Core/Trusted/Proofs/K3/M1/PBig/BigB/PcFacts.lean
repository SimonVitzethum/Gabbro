module

public import Core.Trusted.Proofs.K3.M1.PBig.BigB.Gen
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3

@[expose] public section

namespace Gabbro.Core.Goal.M1.BigB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The pc-indexed facts of `p_big` over machine B (assignment K3-BB1, step 2): the
  control-visible part of the A-side clauses of `PBigInv` (`PBig/Big/Inv.lean`) —
  labels off register `9`, the release flag off register `6` (set by the `ctEq` at
  `pBigBase + 118` and read until the released send), the value of register `6`
  before the released send, the values of registers `0`, `2`, `3`, `5` in the
  segment ranges that establish them, the answer in register `1`, and the owed
  correspondence: an owed instruction was fetched at or before the current address.

  The handle clauses are weaker than their A-side originals, of necessity: on machine
  B an allocation can fail (the provider may refuse any allocation, and the size-`0`
  allocation at `pBigBase + 28` always fails, leaving the empty handle with status
  `0`), and a page allocation bounds its base by the page size, not by `512`. What
  every handle register in its range holds is a handle whose base lies in the
  address word — the empty handle included. The A-side distinctness of handle
  bases is a fact of the runtime (`Disjoint`), not of a thread derivation, and is
  not claimed here. A failed allocation is never used: its status branch jumps to
  the segment's failure block, which frees only the handles allocated before it.
-/

/-- The pc-indexed control facts of `p_big` over machine B. -/
def PBigPcFacts (pc : Nat) (t : TCtl) : Prop :=
  (∀ r, t.lab r = 0) ∧ (∀ r, t.capLab r = 0) ∧ (∀ r, t.msgLab r = 0) ∧
  (∀ e ∈ t.ctl, e.1 = 0) ∧
  (∀ r, r ≠ 6 → t.rel r = false) ∧
  (((pBigBase + 119 ≤ pc ∧ pc ≤ pBigBase + 121) → t.rel 6 = true ∧ t.reg 6 < 2 ^ 64) ∧
    (pc ≤ pBigBase + 123 → t.reg 6 < 2 ^ 64)) ∧
  ((pc ≤ pBigBase + 4 ∨ pc = pBigBase + 28 ∨ pc = pBigBase + 29) → t.reg 0 = 0) ∧
  (((pBigBase + 5 ≤ pc ∧ pc ≤ pBigBase + 27) ∨
    (pBigBase + 30 ≤ pc ∧ pc ≤ pBigBase + 141)) → t.reg 0 = 512) ∧
  ((pBigBase + 142 ≤ pc) → t.reg 0 = 0) ∧
  (((pBigBase + 34 ≤ pc ∧ pc ≤ pBigBase + 37) ∨
    (pBigBase + 43 ≤ pc ∧ pc ≤ pBigBase + 46) ∨
    (pBigBase + 57 ≤ pc ∧ pc ≤ pBigBase + 59) ∨
    (pBigBase + 65 ≤ pc ∧ pc ≤ pBigBase + 68) ∨
    (pBigBase + 74 ≤ pc ∧ pc ≤ pBigBase + 77) ∨
    (pBigBase + 83 ≤ pc ∧ pc ≤ pBigBase + 85) ∨
    (pBigBase + 91 ≤ pc ∧ pc ≤ pBigBase + 93) ∨
    (pBigBase + 115 ≤ pc ∧ pc ≤ pBigBase + 120) ∨
    (pBigBase + 132 ≤ pc ∧ pc ≤ pBigBase + 133)) → t.reg 2 = 7) ∧
  (((pBigBase + 35 ≤ pc ∧ pc ≤ pBigBase + 36) ∨
    (pBigBase + 44 ≤ pc ∧ pc ≤ pBigBase + 45) ∨
    pc = pBigBase + 58 ∨ (pBigBase + 66 ≤ pc ∧ pc ≤ pBigBase + 67) ∨
    (pBigBase + 75 ≤ pc ∧ pc ≤ pBigBase + 76) ∨ pc = pBigBase + 84 ∨
    pc = pBigBase + 92 ∨ (pBigBase + 116 ≤ pc ∧ pc ≤ pBigBase + 118)) → t.reg 3 = 0) ∧
  ((pc = pBigBase + 95 ∨ pc = pBigBase + 96 ∨ pc = pBigBase + 97 ∨
    pc = pBigBase + 98 ∨ pc = pBigBase + 99 ∨ pc = pBigBase + 101 ∨
    pc = pBigBase + 102 ∨ pc = pBigBase + 103 ∨ pc = pBigBase + 104 ∨
    pc = pBigBase + 105) → t.reg 3 = 1) ∧
  ((pc = pBigBase + 1 ∨ pc = pBigBase + 2 ∨ pc = pBigBase + 3 ∨
    pc = pBigBase + 140) → t.reg 5 = 1) ∧
  (((pc = pBigBase + 26 ∨ (pBigBase + 33 ≤ pc ∧ pc ≤ pBigBase + 37) ∨
    (pBigBase + 42 ≤ pc ∧ pc ≤ pBigBase + 46) ∨ pc = pBigBase + 51 ∨
    (pBigBase + 56 ≤ pc ∧ pc ≤ pBigBase + 59) ∨
    (pBigBase + 64 ≤ pc ∧ pc ≤ pBigBase + 68) ∨
    (pBigBase + 73 ≤ pc ∧ pc ≤ pBigBase + 77) ∨
    (pBigBase + 82 ≤ pc ∧ pc ≤ pBigBase + 85) ∨
    (pBigBase + 90 ≤ pc ∧ pc ≤ pBigBase + 93) ∨
    (pBigBase + 98 ≤ pc ∧ pc ≤ pBigBase + 99) ∨
    (pBigBase + 104 ≤ pc ∧ pc ≤ pBigBase + 106) ∨
    (pBigBase + 111 ≤ pc ∧ pc ≤ pBigBase + 119) ∨
    pc = pBigBase + 122)) →
    ∃ b g w, t.cap 1 = ⟨b, g, w⟩ ∧ b < 2 ^ 64) ∧
  ((((pBigBase + 8 ≤ pc ∧ pc ≤ pBigBase + 16) ∨ pc = pBigBase + 20 ∨
    pc = pBigBase + 21 ∨ (pBigBase + 131 ≤ pc ∧ pc ≤ pBigBase + 133))) →
    ∃ b g w, t.cap 1 = ⟨b, g, w⟩ ∧ b < 2 ^ 64) ∧
  ((pBigBase + 114 ≤ pc ∧ pc ≤ pBigBase + 120) →
    ∃ b g w, t.cap 4 = ⟨b, g, w⟩ ∧ b < 2 ^ 64) ∧
  ((((pBigBase + 11 ≤ pc ∧ pc ≤ pBigBase + 17) ∨ pc = pBigBase + 20)) →
    ∃ b g w, t.cap 2 = ⟨b, g, w⟩ ∧ b < 2 ^ 64) ∧
  ((pBigBase + 14 ≤ pc ∧ pc ≤ pBigBase + 18) →
    ∃ b g w, t.cap 3 = ⟨b, g, w⟩ ∧ b < 2 ^ 64) ∧
  (∀ m, t.msg 1 = some m → m.2.label = 0 ∧ m.2.payload < 2 ^ 64) ∧
  (∀ p, t.owed = some p → p.view.pc ≤ pc) ∧
  (∀ k, (t.cap k).base < 2 ^ 64)

/-- The addresses at which handle register `K` of `p_big` is used on a success path:
    the cap-shape ranges of `PBigPcFacts` for that register. -/
abbrev GenCapRange (pc K : Nat) : Prop :=
  (K = 1 ∧ ((pc = pBigBase + 26 ∨ (pBigBase + 33 ≤ pc ∧ pc ≤ pBigBase + 37) ∨
      (pBigBase + 42 ≤ pc ∧ pc ≤ pBigBase + 46) ∨ pc = pBigBase + 51 ∨
      (pBigBase + 56 ≤ pc ∧ pc ≤ pBigBase + 59) ∨
      (pBigBase + 64 ≤ pc ∧ pc ≤ pBigBase + 68) ∨
      (pBigBase + 73 ≤ pc ∧ pc ≤ pBigBase + 77) ∨
      (pBigBase + 82 ≤ pc ∧ pc ≤ pBigBase + 85) ∨
      (pBigBase + 90 ≤ pc ∧ pc ≤ pBigBase + 93) ∨
      (pBigBase + 98 ≤ pc ∧ pc ≤ pBigBase + 99) ∨
      (pBigBase + 104 ≤ pc ∧ pc ≤ pBigBase + 106) ∨
      (pBigBase + 111 ≤ pc ∧ pc ≤ pBigBase + 119) ∨ pc = pBigBase + 122) ∨
    ((pBigBase + 8 ≤ pc ∧ pc ≤ pBigBase + 16) ∨ pc = pBigBase + 20 ∨
      pc = pBigBase + 21 ∨ (pBigBase + 131 ≤ pc ∧ pc ≤ pBigBase + 133)))) ∨
  (K = 2 ∧ ((pBigBase + 11 ≤ pc ∧ pc ≤ pBigBase + 17) ∨ pc = pBigBase + 20)) ∨
  (K = 3 ∧ (pBigBase + 14 ≤ pc ∧ pc ≤ pBigBase + 18)) ∨
  (K = 4 ∧ (pBigBase + 114 ≤ pc ∧ pc ≤ pBigBase + 120))

/-- The status-branch addresses of the allocations of `p_big`: at `pc`, an allocation
    has just written handle register `K` and reported its status in register `st`. -/
abbrev LinkPair (pc K st : Nat) : Prop :=
  (pc = pBigBase + 6 ∧ K = 1 ∧ st = 8) ∨ (pc = pBigBase + 9 ∧ K = 2 ∧ st = 8) ∨
  (pc = pBigBase + 12 ∧ K = 3 ∧ st = 8) ∨ (pc = pBigBase + 24 ∧ K = 1 ∧ st = 8) ∨
  (pc = pBigBase + 31 ∧ K = 1 ∧ st = 8) ∨ (pc = pBigBase + 40 ∧ K = 1 ∧ st = 8) ∨
  (pc = pBigBase + 49 ∧ K = 1 ∧ st = 8) ∨ (pc = pBigBase + 54 ∧ K = 1 ∧ st = 8) ∨
  (pc = pBigBase + 62 ∧ K = 1 ∧ st = 8) ∨ (pc = pBigBase + 71 ∧ K = 1 ∧ st = 8) ∨
  (pc = pBigBase + 80 ∧ K = 1 ∧ st = 8) ∨ (pc = pBigBase + 88 ∧ K = 1 ∧ st = 8) ∨
  (pc = pBigBase + 96 ∧ K = 1 ∧ st = 9) ∨ (pc = pBigBase + 102 ∧ K = 1 ∧ st = 9) ∨
  (pc = pBigBase + 109 ∧ K = 1 ∧ st = 8) ∨ (pc = pBigBase + 112 ∧ K = 4 ∧ st = 8) ∨
  (pc = pBigBase + 129 ∧ K = 1 ∧ st = 8)

/-- Every handle of `p_big` used on a success path has a creation in the execution `x`:
    at a use address of register `K`, or just after a successful allocation into `K`
    (its status register nonzero), every `CellLabel` of the handle in `K` is `0`. On a
    failure path the empty handle stands in `K` at the branch address with status `0`
    and is never used, so no fact is claimed there. -/
def GenB (x : Execution) (pc : Nat) (t : TCtl) : Prop :=
  ∀ K, (GenCapRange pc K ∨ ∃ st, LinkPair pc K st ∧ t.reg st ≠ 0) →
    ∀ lb, x.CellLabel (t.cap K) lb → lb = 0

/-- The starting control of `p_big` stands at the base address. -/
theorem pBig_init_pc {M : CodeModel} (hM : M.elaborate = elaborateText) (c : Ctx) :
    (TCtl.init (M.code p_big) c).pc = pBigBase := pBig_entry hM c

/-- The starting control of `p_big` keeps the pc-indexed B facts: at the base address
    every range clause is vacuous or reads the empty registers of the start. -/
theorem pBigPcFacts_init {M : CodeModel} (hM : M.elaborate = elaborateText) (c : Ctx) :
    PBigPcFacts pBigBase (TCtl.init (M.code p_big) c) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_,
    fun _ _ => rfl, ⟨fun h => absurd h (by omega),
      fun _ => show (0 : Nat) < 2 ^ 64 from pow_pos (by omega) 64⟩,
    fun _ => rfl, fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    fun h => absurd h (by omega), fun h => absurd h (by omega),
    ?_, ?_, fun _ => show (0 : Nat) < 2 ^ 64 from pow_pos (by omega) 64⟩
  · intro e he
    have h0 : (TCtl.init (M.code p_big) c).ctl = [] := rfl
    rw [h0] at he
    cases he
  · intro m hm
    have h0 : (TCtl.init (M.code p_big) c).msg 1 = none := rfl
    rw [h0] at hm
    cases hm
  · intro p hp
    have h0 : (TCtl.init (M.code p_big) c).owed = none := rfl
    rw [h0] at hp
    cases hp

/-- Closing the branches at join addresses keeps the pc-indexed B facts of `p_big`:
    the join changes only the branch list, and a surviving branch label was there
    before. -/
theorem pBigPcFacts_atJoin {t : TCtl} {ja : Nat → Option Nat}
    (ht : PBigPcFacts t.pc t) : PBigPcFacts (t.atJoin ja).pc (t.atJoin ja) := by
  obtain ⟨hlab1, hlab2, hlab3, hctl, hrel1, hrel2, hreg01, hreg02, hreg03, hreg2, hreg30,
    hreg31, hreg5, hcap11, hcap12, hcap4, hcap2, hcap3, hmsg, howed, hcapall⟩ := ht
  refine ⟨hlab1, hlab2, hlab3, ?_, hrel1, hrel2, hreg01, hreg02, hreg03, hreg2, hreg30,
    hreg31, hreg5, hcap11, hcap12, hcap4, hcap2, hcap3, hmsg, howed, hcapall⟩
  intro e he
  exact hctl e (List.mem_filter.mp he).1

/-- The instruction at the entry address of `p_big` stands there. -/
theorem pBig_entry_instr {M : CodeModel} (hM : M.elaborate = elaborateText) (c : Ctx) :
    ∃ ins, (M.code p_big).instr ((M.code p_big).entry c) = some ins := by
  have hs0 : pBigS[0]? = some (.const (.num 5) 1) := by
    have h := pBigS_branch (k := 0) (by omega)
    simp only [zero_add] at h
    rw [h]
    rfl
  refine ⟨elaborateStmt (namedRegs p_big) (.const (.num 5) 1), ?_⟩
  rw [pBig_entry hM c]
  have h0 : pBigBase + 0 = pBigBase := by omega
  rw [← h0]
  exact pBig_instr_at hM hs0

/-- The starting control of a context in `p_big` keeps the generic B invariant with
    the pc-indexed facts of `p_big`. -/
theorem pBigBInv_init {M : CodeModel} (hM : M.elaborate = elaborateText) (c : Ctx) :
    BInv (M.code p_big) PBigPcFacts (TCtl.init (M.code p_big) c) :=
  bInv_init (pBig_entry_instr hM c) (by
    rw [pBig_entry hM c]
    exact pBigPcFacts_init hM c)

/-- Closing the branches of an invariant `p_big` control keeps the B invariant of
    `p_big`. -/
theorem pBigBInv_atJoin {code : Code} {t : TCtl}
    (ht : BInv code PBigPcFacts t) : BInv code PBigPcFacts (t.atJoin code.joinAt) :=
  bInv_atJoin (fun h => pBigPcFacts_atJoin h) ht

/-- The address of an invariant `p_big` control stands in the body of `p_big`. -/
theorem pBigBInv_pc_range {M : CodeModel} (hM : M.elaborate = elaborateText) {t : TCtl}
    (ht : BInv (M.code p_big) PBigPcFacts t) :
    pBigBase ≤ t.pc ∧ t.pc ≤ pBigBase + 147 := by
  obtain ⟨ins, hins, -⟩ := ht
  exact pBig_instr_range hM hins

/-- An instruction stands at every body address of `p_big`. -/
theorem pBig_instr_exists {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    (hpc : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147) :
    ∃ ins, (M.code p_big).instr pc = some ins := by
  have hlen : (pc - pBigBase) < pBigS.length := by
    rw [pBigS_length]
    omega
  cases hs : pBigS[pc - pBigBase]? with
  | none =>
    have hle := List.getElem?_eq_none_iff.mp hs
    omega
  | some s =>
    exact ⟨elaborateStmt (namedRegs p_big) s, by
      have h1 : pBigBase + (pc - pBigBase) = pc := by omega
      rw [← h1]
      exact pBig_instr_at hM hs⟩

/-- A control in the body of `p_big` with the pc-indexed facts keeps the B
    invariant: an instruction stands at every body address. -/
theorem bInv_of_pc_range {M : CodeModel} (hM : M.elaborate = elaborateText) {t : TCtl}
    (htpc : pBigBase ≤ t.pc ∧ t.pc ≤ pBigBase + 147) (hf : PBigPcFacts t.pc t) :
    BInv (M.code p_big) PBigPcFacts t := by
  obtain ⟨ins, hins⟩ := pBig_instr_exists hM htpc
  exact ⟨ins, hins, hf⟩

end Gabbro.Core.Goal.M1.BigB
