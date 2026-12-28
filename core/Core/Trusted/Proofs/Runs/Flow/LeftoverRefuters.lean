module

public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Goal.RowPins
public import Core.Trusted.Proofs.Platform.S.StartTaint

/-
  Satisfiability of the refuters of the rule on leftovers in `CodeModel.NonVacuousMid`: a text that reads a register
  before it writes it and loops, so no effect of it on A or B is out of place, and an image that jumps without
  clearing first and never calls the operating system, so no run of it shows anything.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The code: add a register nobody wrote to itself, then stay at a jump. -/
def dirtyCode : Code where
  instr
    | 0 => some (.arith .add 2 1 1)
    | 1 => some (.jump 1)
    | _ => none
  entry := fun _ => 0

/-- The model whose texts elaborate to that code, with an image that is a jump to itself. -/
def dirtyModel : CodeModel where
  elaborate := fun _ => dirtyCode
  accepts := fun _ => false
  siteOf := fun _ _ => none
  srules := ⟨fun p => [p], fun _ => [(S.SInstr.jmp 0, none)]⟩

theorem dirty_instr {pc : Nat} {i : Instr} (h : dirtyCode.instr pc = some i) :
    i = .arith .add 2 1 1 ∨ i = .jump 1 := by
  match pc, h with
  | 0, h => exact Or.inl (Option.some.inj h).symm
  | 1, h => exact Or.inr (Option.some.inj h).symm
  | _ + 2, h => cases h

theorem dirty_reads : ¬ dirtyCode.WritesFirst := fun h =>
  (h _ _ 0 _ (.entry 0) rfl).1 1 List.mem_cons_self trivial

theorem dirty_flows (step : CSys → Option CEv → CSys → Prop) (hw : Hw) (level chan : Nat → Nat) (u₀ : CSys) :
    FlowsWithin step dirtyCode hw level chan u₀ := by
  intro tr _ k c r v d cell w rd ins _ hi
  rcases dirty_instr hi with rfl | rfl <;> exact trivial

theorem dirty_flowsB (E : Execution → Prop) (hw : Hw) (outside : Ctx → Bool) (level chan : Nat → Nat) :
    FlowsWithinB E dirtyCode hw outside level chan := by
  refine ⟨?_, ?_⟩
  · intro x _ c evs t0 u sh i e rest ins w t' _ _ _ _ _ hi _
    rcases dirty_instr hi with rfl | rfl <;> exact trivial
  · intro x _ c evs t0 u sh i rest shp _ _ _ _ _ hi
    rcases dirty_instr hi with h | h <;> cases h

/-- Satisfiable: a well-formed refused text whose effects all flow well on both machines, on every hardware, and which
    only reads a register before it writes it. -/
theorem writesFirst_refuter_erfuellbar : ∃ (M : CodeModel) (p : String), ¬ M.accepts p ∧ WellFormedText p ∧ ∀ h,
    ¬ (M.code p).WritesFirst ∧
    FlowsWithin (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel (M.init p) ∧
    FlowsWithinB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level (M.decl p).channelLevel := by
  have hdev : devicesOfText (printDeclText blindDsOs) = [] := by
    show ((declLines (printDeclText blindDsOs)).filterMap (fun d => match d with
        | .device dv c ps => some (dv, c, { (paramsOf ps).normalize with
            ordered := messageOrderedText (printDeclText blindDsOs) })
        | _ => none)).foldl
      (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
    rw [blindDsOs_declLines]
    rfl
  have hcode : dirtyModel.code (printDeclText blindDsOs) = dirtyCode := by
    show Gabbro.Core.LibAB.withDevices dirtyCode (deviceBaseOfText (printDeclText blindDsOs))
      (devicesOfText (printDeclText blindDsOs)) = dirtyCode
    rw [hdev]
    rfl
  refine ⟨dirtyModel, printDeclText blindDsOs, Bool.false_ne_true, blindDsOs_wellFormed, fun h => ?_⟩
  rw [hcode]
  exact ⟨dirty_reads, dirty_flows _ _ _ _ _, dirty_flowsB _ _ _ _ _⟩

theorem jump_code {p : String} {a : Nat} {i : S.SInstr} (h : (dirtyModel.simage p).code a = some i) : i = .jmp 0 := by
  match a, h with
  | 0, h => exact (Option.some.inj h).symm
  | _ + 1, h => cases h

theorem jump_no_call {p : String} {os : S.Os} {hw : S.SHw} {s₀ s₁ : S.SState} {tr : S.STrace}
    (h : S.SRun (dirtyModel.simage p) os hw s₀ tr s₁) {i : Nat} {s : S.SState} {k n r : Nat} {args : List Nat}
    {ps : List S.Pending} (hi : tr[i]? = some (s, .call k n args r ps)) : False := by
  induction h generalizing i with
  | nil => cases hi
  | cons hs _ ih =>
    cases i with
    | succ i => exact ih hi
    | zero =>
      have h1 := (Prod.mk.inj (Option.some.inj hi)).2
      subst h1
      cases hs with
      | call _ _ hc => cases jump_code hc

theorem jump_flows {p : String} {os : S.Os} {hw : S.SHw} {s₀ s₁ : S.SState} {tr : S.STrace}
    (h : S.SRun (dirtyModel.simage p) os hw s₀ tr s₁) : S.FlowsWithin tr (dirtyModel.simage p) := by
  refine ⟨fun i k ch q v ho => ?_, fun i s k n args r ps hc _ => (jump_no_call h hc).elim,
    fun _ _ _ _ _ _ _ hc => (by cases jump_code hc)⟩
  obtain ⟨_, _, _, _, _, hc, _⟩ := ho
  exact (jump_no_call h hc).elim

/-- Satisfiable: a well-formed refused text whose image shows nothing on any run, on every hardware and under every
    operating system, and only does not clear first. -/
theorem clearedFirst_refuter_erfuellbar : ∃ (M : CodeModel) (p : String), ¬ M.accepts p ∧ WellFormedText p ∧
    ∀ os hw, (∃ tr, S.Runs (M.simage p) os hw tr ∧ ¬ S.ClearedFirst tr (M.simage p)) ∧
      ∀ tr, S.Runs (M.simage p) os hw tr → S.FlowsWithin tr (M.simage p) := by
  refine ⟨dirtyModel, printDeclText blindDsOs, Bool.false_ne_true, blindDsOs_wellFormed, fun os hw => ⟨?_, ?_⟩⟩
  · have hstep := S.SStep.exec (code := (dirtyModel.simage (printDeclText blindDsOs)).code) (os := os) (hw := hw)
      (s := S.SState.start os) (k := 0) (t := S.Thread.start os.startRegs os.startFlags) (i := .jmp 0) rfl rfl rfl rfl
      rfl (.jmp 0) (fun n _ => Nat.zero_le _) nofun nofun List.not_mem_nil
    refine ⟨[(S.SState.start os, .exec 0 0)], ⟨⟨_, .cons hstep (.nil _)⟩, ?_, ?_⟩, fun h => ?_⟩
    · intro i s party a v h
      match i, h with
      | 0, h => cases (Prod.mk.inj (Option.some.inj h)).2
      | _ + 1, h => cases h
    · intro i s party a h
      match i, h with
      | 0, h => cases (Prod.mk.inj (Option.some.inj h)).2
      | _ + 1, h => cases h
    · have h1 := (h.1 0 0 (S.Thread.start os.startRegs os.startFlags) rfl).clean_of
        (i := .jmp 0) rfl nofun nofun
      exact S.leftover_ne (h1.1 .rax)
  · exact fun tr ⟨⟨_, hr⟩, _⟩ => jump_flows hr

end Gabbro.Core.Goal
