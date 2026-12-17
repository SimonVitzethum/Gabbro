module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA16
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The race refuter over machine A (NV:228 index 10), first part: context `0`
  allocates a cell, grants it to context `1` and spawns it; both contexts then
  write the cell with non-atomic stores, the second store three emitted steps
  after the first, with no synchronisation between them. This file holds the
  text and the first half of the run (through context `0`'s grant, spawn and
  second constant), ending in the state `a7` whose fields the second half
  (`ListsA18`) continues from.
-/

/-- Appending two reaching runs reaches the end of the second. -/
theorem reachesBy_append {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop}
    {a b c : Sys} {es1 es2 : List (Option Ev)}
    (h1 : ReachesBy step a es1 b) (h2 : ReachesBy step b es2 c) :
    ReachesBy step a (es1 ++ es2) c := by
  induction h1 with
  | refl s =>
    simpa only [List.nil_append] using h2
  | cons e hstep htail ih =>
    exact ReachesBy.cons e hstep (ih h2)

/-- The header of the race refuter: context `1` enters at line `11`
    (address `11`). -/
def r10D : List DeclLine := [.entry 1 11]

/-- Its body: size `512`; allocate with the status in register `7`; branch on the
    status at line `5` to the constant there (on failure the branch falls through
    to a jump to the stop at line `15`); one in register `3`; spawn context `1`;
    one in register `4`; grant the handle to context `1`; one in register `2`;
    jump over context `1`'s segment; context `1`: pick the handle, store
    non-atomically; context `0`'s store segment; stop. -/
def r10S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 7) (.num 0) 0 0 0 false,
  .branch (.num 7) 5, .jump 15, .const (.num 3) 1, .spawn (.num 3) 0, .const (.num 4) 1,
  .grant (.num 1) (.num 4) none, .const (.num 2) 1, .jump 14,
  .pick (.num 1) (.num 5), .store (.num 1) (.num 6) (.num 2) .na 0 1 none,
  .const (.num 2) 2, .store (.num 1) (.num 6) (.num 2) .na 0 1 none, .stop]

/-- The race refuter text. -/
def r10 : String := printTextOf r10D r10S

theorem r10_ne : r10D.length + r10S.length ≠ 0 := by
  simp only [r10D, r10S, List.length_cons, List.length_nil]; omega

theorem r10_declPrintable : ∀ d ∈ r10D, DeclPrintable d := by
  intro d hd
  simp only [r10D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem stmtTextOk_pick15 : StmtTextOk (.pick (.num 1) (.num 5)) := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact wordOk_pick_word
  · exact wordOk_numWord 1
  · exact wordOk_numWord 5

theorem r10_textOk : ∀ s ∈ r10S, StmtTextOk s := by
  intro s hs
  simp only [r10S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_allocS
  · exact stmtTextOk_branch
  · exact stmtTextOk_jump
  · exact stmtTextOk_const
  · exact stmtTextOk_spawn
  · exact stmtTextOk_const
  · exact stmtTextOk_grant_none
  · exact stmtTextOk_const
  · exact stmtTextOk_jump
  · exact stmtTextOk_pick15
  · exact stmtTextOk_store
  · exact stmtTextOk_const
  · exact stmtTextOk_store
  · exact stmtTextOk_stop

theorem r10_decls : DeclsWellFormed r10 := by
  refine declsWellFormed_printTextOf r10_declPrintable r10_textOk r10_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r10_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r10D, r10S, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true, true_or,
      DeclLine.entry.injEq, List.length_cons, List.length_nil] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r10_wellFormed : WellFormedText r10 := by
  refine wellFormedText_printTextOf r10_declPrintable r10_textOk r10_ne r10_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r10S, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;>
      rcases hst with h | ⟨r, h⟩ <;>
      first
        | (cases h <;> left <;> constructor <;>
            simp only [r10D, r10S, List.length_cons, List.length_nil] <;> omega)
        | cases h
  · intro c l hl
    simp only [r10D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [r10D, r10S, List.length_cons, List.length_nil] <;> omega

/-- The event list of the first half of the race run (context `0` through its
    second constant), with duration, visibility, timing-cell and touch
    components as parameters. -/
def r10Evs1 (dC cellC wC : Nat) (visA : Bool) (dA cellA wA : Nat) (visBr : Bool)
    (dBr cellBr wBr : Nat) (dC3 cellC3 wC3 : Nat) (visSp : Bool) (dSp cellSp wSp : Nat)
    (dC4 cellC4 wC4 : Nat) (visG : Bool) (dG cellG wG dC2 cellC2 wC2 : Nat) :
    List (Option CEv) :=
  [some (.act 0 none false dC cellC wC false),
    some (.act 0 (some (.alloc 0 0 512 0 .data 0 dA (fun _ => some (0, 1)) false 0))
      visA dA cellA wA
      (Instr.allocS 1 7 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival),
    some (.act 0 none visBr dBr cellBr wBr (Instr.branch 7 5).readsArrival),
    some (.act 0 none false dC3 cellC3 wC3 (Instr.const 3 1).readsArrival),
    some (.act 0 (some (.spawn 0 1 0)) visSp dSp cellSp wSp
      (Instr.spawn 3 0).readsArrival),
    some (.act 0 none false dC4 cellC4 wC4 (Instr.const 4 1).readsArrival),
    some (.act 0 (some (.grant 0 1 ⟨0, 0, true⟩ none)) visG dG cellG wG
      (Instr.grant 1 4 none).readsArrival),
    some (.act 0 none false dC2 cellC2 wC2 (Instr.const 2 1).readsArrival)]

/-- The instruction at a body address of the race text, under a pinned model. -/
theorem r10_instr {M : CodeModel} (hE : M.elaborate = elaborateText) {i : Nat} {s : Stmt}
    (hs : r10S[i]? = some s) :
    (M.code r10).instr (r10D.length + i) =
      some (elaborateStmt (namedRegs r10) s) := by
  have hcode : M.code r10 = elaborateText r10 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r10D r10S) = []
      rw [devicesOfText_printTextOf r10_declPrintable r10_textOk r10_ne]
      rfl)
  rw [hcode]
  exact elaborateText_printTextOf_instr r10_textOk r10_ne hs

/-- The instruction at a body address of the race text. -/
theorem r10_instrE {i : Nat} {s : Stmt} (hs : r10S[i]? = some s) :
    (elaborateText r10).instr (r10D.length + i) =
      some (elaborateStmt (namedRegs r10) s) :=
  elaborateText_printTextOf_instr r10_textOk r10_ne hs

/-- The branch at address `3` of the race text joins at the stop address `15`:
    the taken body runs through the jump over context `1`'s segment to the final
    store and the stop, and the fall-through jump goes straight to the stop. -/
theorem r10_joinAt3 : (elaborateText r10).joinAt 3 = some 15 := by
  have hi3 : (elaborateText r10).instr 3 = some (.branch 7 5) := by
    have h := r10_instrE (i := 2) (s := .branch (.num 7) 5)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 2 = 3 from rfl] using h
  have hi4 : (elaborateText r10).instr 4 = some (.jump 15) := by
    have h := r10_instrE (i := 3) (s := .jump 15)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 3 = 4 from rfl] using h
  have hi5 : (elaborateText r10).instr 5 = some (.const 3 1) := by
    have h := r10_instrE (i := 4) (s := .const (.num 3) 1)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 4 = 5 from rfl] using h
  have hi6 : (elaborateText r10).instr 6 = some (.spawn 3 0) := by
    have h := r10_instrE (i := 5) (s := .spawn (.num 3) 0)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 5 = 6 from rfl] using h
  have hi7 : (elaborateText r10).instr 7 = some (.const 4 1) := by
    have h := r10_instrE (i := 6) (s := .const (.num 4) 1)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 6 = 7 from rfl] using h
  have hi8 : (elaborateText r10).instr 8 = some (.grant 1 4 none) := by
    have h := r10_instrE (i := 7) (s := .grant (.num 1) (.num 4) none)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, Option.map_none,
      show r10D.length + 7 = 8 from rfl] using h
  have hi9 : (elaborateText r10).instr 9 = some (.const 2 1) := by
    have h := r10_instrE (i := 8) (s := .const (.num 2) 1)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 8 = 9 from rfl] using h
  have hi10 : (elaborateText r10).instr 10 = some (.jump 14) := by
    have h := r10_instrE (i := 9) (s := .jump 14)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 9 = 10 from rfl] using h
  have hi14 : (elaborateText r10).instr 14 = some (.store 1 6 2 .na 0 1 none) := by
    have h := r10_instrE (i := 13) (s := .store (.num 1) (.num 6) (.num 2) .na 0 1 none)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, Option.map_none,
      show r10D.length + 13 = 14 from rfl] using h
  have hi15 : (elaborateText r10).instr 15 = some .stop := by
    have h := r10_instrE (i := 14) (s := .stop)
      (by simp only [r10S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r10, elaborateStmt, elaborateOperand, show r10D.length + 14 = 15 from rfl] using h
  have hr14 : (elaborateText r10).AllReach 15 14 :=
    Code.AllReach.step (by omega) hi14 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hr10 : (elaborateText r10).AllReach 15 10 :=
    Code.AllReach.step (by omega) hi10 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr14)
  have hr9 : (elaborateText r10).AllReach 15 9 :=
    Code.AllReach.step (by omega) hi9 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr10)
  have hr8 : (elaborateText r10).AllReach 15 8 :=
    Code.AllReach.step (by omega) hi8 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr9)
  have hr7 : (elaborateText r10).AllReach 15 7 :=
    Code.AllReach.step (by omega) hi7 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr8)
  have hr6 : (elaborateText r10).AllReach 15 6 :=
    Code.AllReach.step (by omega) hi6 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr7)
  have hr5 : (elaborateText r10).AllReach 15 5 :=
    Code.AllReach.step (by omega) hi5 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr6)
  have hr4 : (elaborateText r10).AllReach 15 4 :=
    Code.AllReach.step (by omega) hi4 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hchain : ∀ j, (elaborateText r10).AllReach j 5 →
      j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 14 ∨ j = 15 := by
    intro j hj
    rcases allReach_next hj hi5 (List.mem_singleton_self 6) with h | h
    · exact Or.inl h.symm
    · rcases allReach_next h hi6 (List.mem_singleton_self 7) with h | h
      · exact Or.inr (Or.inl h.symm)
      · rcases allReach_next h hi7 (List.mem_singleton_self 8) with h | h
        · exact Or.inr (Or.inr (Or.inl h.symm))
        · rcases allReach_next h hi8 (List.mem_singleton_self 9) with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
          · rcases allReach_next h hi9 (List.mem_singleton_self 10) with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
            · rcases allReach_next h hi10 (List.mem_singleton_self 14) with h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm)))))
              · rcases allReach_next h hi14 (List.mem_singleton_self 15) with h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))))
                · cases h with
                  | here => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
                  | step _ his hs _ =>
                    rw [hi15] at his
                    cases his
                    exact (hs rfl).elim
  refine code_joinAt_of_isJoin (b := 3) (j := 15) ⟨⟨?_, .branch 7 5, hi3, ?_⟩, ?_⟩
  · omega
  · intro q hq
    simp only [Instr.succs, List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl | hq
    · exact hr5
    · exact hr4
    · exact absurd hq List.not_mem_nil
  · intro j' hj'
    obtain ⟨-, i, hi, hall⟩ := hj'
    rw [hi3] at hi
    cases hi
    have h5 := hall 5 List.mem_cons_self
    have h4 := hall 4 (List.mem_cons_of_mem 5 (List.mem_singleton_self 4))
    have hj4 : j' = 4 ∨ j' = 15 := by
      rcases allReach_next h4 hi4 (List.mem_singleton_self 15) with h | h
      · exact Or.inl h.symm
      · cases h with
        | here => exact Or.inr rfl
        | step _ his hs _ =>
          rw [hi15] at his
          cases his
          exact (hs rfl).elim
    rcases hj4 with rfl | rfl
    · have hc := hchain 4 h5
      rcases hc with h | h | h | h | h | h | h | h <;> omega
    · exact le_refl 15


end Gabbro.Core.Goal.M1.RefAB
