module

public import Core.Trusted.Proofs.K3.M1.Inout.MemCode
public import Core.Trusted.Proofs.K3.M1.Inout.ClassA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Inout

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Machine-B invariant for `p_mem` (assignment K3-W2b): a thread of `p_mem` runs its
  eleven body instructions in order, owing the tick and touch of each. Register `0`
  holds the size `512` from the second line, register `2` the value `7` from the
  fifth, register `4` always `0`; from the `allocS` the handle register `1` holds the
  allocated 512-word handle with status register `8` at `1`, or stays empty with
  status `0` on the failure path to the send loop (its base bounded as the allocation
  requires). Register `3` is `0` up to the load and below `2 ^ 64` from the load on
  (the load result and the sum put words). Labels are `0` off register `3` (the load
  result takes the label of the cell it reads); the allocation labels are the joins of
  `0`s with the memory shape at the allocation, which is `0` at every classified event.
-/

/-- The invariant of a `p_mem` thread control over machine B. -/
def MemBInv (base : Nat) (t : TCtl) : Prop :=
  (∀ r, r ≠ 3 → t.lab r = 0) ∧ (∀ r, t.rel r = false) ∧
  (∀ r, t.capLab r = 0) ∧ (∀ r, t.msgLab r = 0) ∧ (∀ r, t.msg r = none) ∧
  (∀ e ∈ t.ctl, e.1 = 0) ∧ (∀ r, r ≠ 1 → t.cap r = noHandle) ∧
  ((t.owed = none ∧ (t.pc = base ∨ t.pc = base + 1 ∨ t.pc = base + 2 ∨
      t.pc = base + 3 ∨ t.pc = base + 4 ∨ t.pc = base + 5 ∨ t.pc = base + 6 ∨
      t.pc = base + 7 ∨ t.pc = base + 8 ∨ t.pc = base + 9 ∨ t.pc = base + 10)) ∨
   (∃ p, t.owed = some p ∧ ((p.ins = .const 0 512 ∧ t.pc = base + 1) ∨
     (p.ins = .allocS 1 8 0 0 0 0 (fun _ => some (0, 1)) false ∧ t.pc = base + 2) ∨
     (p.ins = .branch 8 (base + 4) ∧ (t.pc = base + 3 ∨ t.pc = base + 4)) ∨
     (p.ins = .jump (base + 9) ∧ t.pc = base + 9) ∨
     (p.ins = .const 2 7 ∧ t.pc = base + 5) ∨
     (p.ins = .const 4 0 ∧ t.pc = base + 6) ∨
     (p.ins = .store 1 4 2 .sc 0 1 none ∧ t.pc = base + 7) ∨
     (p.ins = .load 3 1 4 .sc 0 1 ∧ t.pc = base + 8) ∨
     (p.ins = .arith .add 3 3 2 ∧ t.pc = base + 9) ∨
     (p.ins = .send 0 0 0 0 false none ∧ t.pc = base + 10)))) ∧
  ((t.pc = base → t.reg 0 = 0 ∧ t.reg 2 = 0 ∧ t.reg 3 = 0 ∧ t.cap 1 = noHandle) ∧
  (base + 1 ≤ t.pc → t.reg 0 = 512) ∧
  ((t.pc = base ∨ t.pc = base + 1 ∨ t.pc = base + 2 ∨ t.pc = base + 3) → t.reg 2 = 0) ∧
  (base + 5 ≤ t.pc ∧ t.pc ≤ base + 8 → t.reg 2 = 7) ∧
  (t.pc ≤ base + 7 → t.reg 3 = 0) ∧
  t.reg 4 = 0 ∧
  (base + 2 ≤ t.pc → (∃ b g, t.cap 1 = ⟨b, g, true⟩ ∧ t.reg 8 = 1 ∧
      b + 512 ≤ 2 ^ 64) ∨
    (t.cap 1 = noHandle ∧ t.reg 8 = 0 ∧
      (t.pc = base + 2 ∨ t.pc = base + 3 ∨ t.pc = base + 9 ∨ t.pc = base + 10))) ∧
  ((t.pc = base + 8 ∨ t.pc = base + 9 ∨ t.pc = base + 10) → t.reg 3 < 2 ^ 64))

/-- An event of a `p_mem` thread over machine B. The allocation's shape label is `0`:
    the size register and the open control both carry label `0`. -/
def AllowedBEvMem (base : Nat) (c : Ctx) (e : Ev) : Prop :=
  (∃ b gen owner d, e = .alloc c b 512 gen owner 0 .data 0 d (fun _ => some (0, 1)) 0 ∧
    b + 512 ≤ 2 ^ 64) ∨
  (∃ d, e = .allocFail c 512 0 .data 0 d (fun _ => some (0, 1)) false) ∨
  (∃ b g d, e = .access ⟨b, g, true⟩ ⟨c, .write, b, .sc, 7, none, 1, 0, 0⟩ none d) ∨
  (∃ b g rf v d, e = .access ⟨b, g, true⟩ ⟨c, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
  (∃ d _rd, e = .tick c d _rd) ∨ (∃ cell w, e = .touch c cell w) ∨
  e = .send c ⟨512, 0, 512⟩ 0 false none ∨
  (∃ m, e = .recv c m) ∨ e = .crash ∨
  ∃ pc n cell w sc ds, e = .spec c pc n cell w sc ds ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4 ∨
      pc = base + 5 ∨ pc = base + 6 ∨ pc = base + 7 ∨ pc = base + 8 ∨
      pc = base + 9 ∨ pc = base + 10)

/-- An event of an execution of `p_mem` over machine B. -/
def BEventFormMem (base : Nat) (e : Ev) : Prop :=
  (∃ b gen owner d, e = .alloc 0 b 512 gen owner 0 .data 0 d (fun _ => some (0, 1)) 0 ∧
    b + 512 ≤ 2 ^ 64) ∨
  (∃ d, e = .allocFail 0 512 0 .data 0 d (fun _ => some (0, 1)) false) ∨
  (∃ b g d, e = .access ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d) ∨
  (∃ b g rf v d, e = .access ⟨b, g, true⟩ ⟨0, .read, b, .sc, v, rf, 1, 0, 0⟩ none d) ∨
  (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
  e = .send 0 ⟨512, 0, 512⟩ 0 false none ∨
  (∃ m, e = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨ e = .crash ∨
  (∃ pc n cell w sc ds, e = .spec 0 pc n cell w sc ds ∧
    (pc = base ∨ pc = base + 1 ∨ pc = base + 2 ∨ pc = base + 3 ∨ pc = base + 4 ∨
      pc = base + 5 ∨ pc = base + 6 ∨ pc = base + 7 ∨ pc = base + 8 ∨
      pc = base + 9 ∨ pc = base + 10)) ∨
  (∃ cell w, e = .noise cell w) ∨ (∃ l, e = .writeBack l) ∨ ∃ l, e = .drainDev l

/-- The open-control label of a thread control whose branch labels are all `0` is `0`. -/
theorem bCtlLab_eq_zero {t : TCtl} (hl : ∀ e ∈ t.ctl, e.1 = 0) : t.ctlLab = 0 := by
  have aux : ∀ (xs : List (Nat × Nat)) (a : Nat), a = 0 → (∀ e ∈ xs, e.1 = 0) →
      xs.foldl (fun acc e => acc ||| e.1) a = 0 := by
    intro xs
    induction xs with
    | nil =>
      intro a ha _
      exact ha
    | cons e xs ih =>
      intro a ha he
      subst ha
      have he0 : e.1 = 0 := he e List.mem_cons_self
      have hz : (0 : Nat) ||| 0 = 0 := joinLabel_zero_zero
      rw [List.foldl_cons, he0, hz]
      exact ih 0 rfl (fun f hf => he f (List.mem_cons_of_mem e hf))
  exact aux t.ctl 0 rfl hl

/-- The starting control of a context in `p_mem` keeps the B invariant. -/
theorem bInv_init_mem {M : CodeModel} {txt : String} {base : Nat}
    (F : MemFacts M txt base) (c : Ctx) : MemBInv base (TCtl.init (M.code txt) c) := by
  have hpcv : (TCtl.init (M.code txt) c).pc = base := F.entryEq c
  refine ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ he => (List.not_mem_nil he).elim,
    fun _ _ => rfl, Or.inl ⟨rfl, Or.inl hpcv⟩, ?_, ?_, fun _ => rfl, ?_, fun _ => rfl,
    rfl, ?_, ?_⟩
  · intro _
    exact ⟨rfl, rfl, rfl, rfl⟩
  · intro hle
    omega
  · intro hle
    obtain ⟨hle1, -⟩ := hle
    omega
  · intro hle
    exfalso
    omega
  · intro hbad
    rcases hbad with hbad | hbad | hbad <;> omega

/-- Closing the branches of an invariant `p_mem` thread control keeps the invariant. -/
theorem bInv_atJoin_mem {base : Nat} {t : TCtl} (ht : MemBInv base t)
    (joinAt : Nat → Option Nat) : MemBInv base (t.atJoin joinAt) := by
  obtain ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, hctl, hcap, howed, hregp⟩ := ht
  refine ⟨hlab, hrel, hcapLab, hmsgLab, hmsg, ?_, hcap, howed, hregp⟩
  intro e he
  exact hctl e (List.mem_filter.mp he).1

/-- The address of an invariant `p_mem` thread control. -/
theorem bInv_pc_mem {base : Nat} {t : TCtl} (ht : MemBInv base t) :
    t.pc = base ∨ t.pc = base + 1 ∨ t.pc = base + 2 ∨ t.pc = base + 3 ∨
    t.pc = base + 4 ∨ t.pc = base + 5 ∨ t.pc = base + 6 ∨ t.pc = base + 7 ∨
    t.pc = base + 8 ∨ t.pc = base + 9 ∨ t.pc = base + 10 := by
  obtain ⟨-, -, -, -, -, -, -, howed, -⟩ := ht
  rcases howed with ⟨-, hpc⟩ | ⟨p, -, hcorr⟩
  · exact hpc
  · rcases hcorr with ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ |
      ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩ | ⟨-, hpc⟩
    · exact Or.inr (Or.inl hpc)
    · exact Or.inr (Or.inr (Or.inl hpc))
    · rcases hpc with hpc | hpc
      · exact Or.inr (Or.inr (Or.inr (Or.inl hpc)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc)))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpc))))))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpc))))))))))

end Gabbro.Core.Goal.M1.Inout
