module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA13
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The erasure refuter over machine A (NV:228 index 5): a labelled answer is
  stored into a fresh cell (recording a secret write of the starting domain),
  then the context switches domain without erasing it, so `erasureAt` fails at
  the switch step. The run is factored out for the refuter theorem.
-/

/-- A tick leaves the secret-write list unchanged. -/
theorem apply_tick_secretWrites (s : State) (c d : Nat) (rd : Bool) :
    (Step.apply s (.tick c d rd)).secretWrites = s.secretWrites := rfl

/-- The header of the erasure refuter: answers to question `0` carry label `1`. -/
def r5D : List DeclLine := [.label 0 1]

/-- Its body: size `512`; allocate label `1` with the status in register `5`;
    branch on the status at line `5` to the ask there (on failure the branch falls
    through to a jump to the stop at line `10`); ask `0` (register `3` holds `0`);
    take the answer; read its payload; store it through the new handle; switch
    domain `1` without erasing. -/
def r5S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 5) (.num 0) 1 0 0 false,
  .branch (.num 5) 5, .jump 10, .ask (.num 3), .take (.num 4) (.num 3),
  .msgPayload (.num 2) (.num 4), .store (.num 1) (.num 2) (.num 2) .sc 0 1 none,
  .switchDomain 1, .stop]

/-- The erasure refuter text. -/
def r5 : String := printTextOf r5D r5S

theorem r5_ne : r5D.length + r5S.length ≠ 0 := by
  simp only [r5D, r5S, List.length_cons, List.length_nil]; omega

theorem r5_declPrintable : ∀ d ∈ r5D, DeclPrintable d := by
  intro d hd
  simp only [r5D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem r5_textOk : ∀ s ∈ r5S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_allocS
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_branch
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_jump
        · have h6 := List.mem_cons.mp h
          rcases h6 with h | h
          · subst h
            exact stmtTextOk_ask
          · have h7 := List.mem_cons.mp h
            rcases h7 with h | h
            · subst h
              exact stmtTextOk_take
            · have h8 := List.mem_cons.mp h
              rcases h8 with h | h
              · subst h
                exact stmtTextOk_msgPayload
              · have h9 := List.mem_cons.mp h
                rcases h9 with h | h
                · subst h
                  exact stmtTextOk_store
                · have h10 := List.mem_cons.mp h
                  rcases h10 with h | h
                  · subst h
                    exact stmtTextOk_switchDomain
                  · have h11 := List.mem_singleton.mp h
                    subst h11
                    exact stmtTextOk_stop

theorem r5_decls : DeclsWellFormed r5 := by
  refine declsWellFormed_printTextOf r5_declPrintable r5_textOk r5_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r5_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r5D, r5S, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, false_or, exists_false, and_true, true_and,
      and_false, false_and, reduceCtorEq, eq_self_iff_true,
      DeclLine.label.injEq] <;>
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

theorem r5_wellFormed : WellFormedText r5 := by
  refine wellFormedText_printTextOf r5_declPrintable r5_textOk r5_ne r5_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_cons.mp h
        rcases h4 with h | h
        · subst h
          rcases hst with h | ⟨r, h⟩
          · cases h
          · cases h
            left
            constructor <;>
              simp only [r5D, r5S, List.length_cons, List.length_nil] <;> omega
        · have h5 := List.mem_cons.mp h
          rcases h5 with h | h
          · subst h
            rcases hst with h | ⟨r, h⟩
            · cases h
              left
              constructor <;>
                simp only [r5D, r5S, List.length_cons, List.length_nil] <;> omega
            · cases h
          · have h6 := List.mem_cons.mp h
            rcases h6 with h | h
            · subst h
              rcases hst with h | ⟨r, h⟩ <;> cases h
            · have h7 := List.mem_cons.mp h
              rcases h7 with h | h
              · subst h
                rcases hst with h | ⟨r, h⟩ <;> cases h
              · have h8 := List.mem_cons.mp h
                rcases h8 with h | h
                · subst h
                  rcases hst with h | ⟨r, h⟩ <;> cases h
                · have h9 := List.mem_cons.mp h
                  rcases h9 with h | h
                  · subst h
                    rcases hst with h | ⟨r, h⟩ <;> cases h
                  · have h10 := List.mem_cons.mp h
                    rcases h10 with h | h
                    · subst h
                      rcases hst with h | ⟨r, h⟩ <;> cases h
                    · have h11 := List.mem_singleton.mp h
                      subst h11
                      rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r5D, List.mem_singleton, List.not_mem_nil, or_false, reduceCtorEq] at hl

/-- The instruction at a body address of the erasure text. -/
theorem r5_instr {i : Nat} {s : Stmt} (hs : r5S[i]? = some s) :
    (elaborateText r5).instr (r5D.length + i) =
      some (elaborateStmt (namedRegs r5) s) :=
  elaborateText_printTextOf_instr r5_textOk r5_ne hs

/-- The branch at address `3` of the erasure text joins at the stop address `10`:
    the taken body runs through the ask to the end, and the fall-through jump goes
    straight to the stop. -/
theorem r5_joinAt3 : (elaborateText r5).joinAt 3 = some 10 := by
  have hi3 : (elaborateText r5).instr 3 = some (.branch 5 5) := by
    have h := r5_instr (i := 2) (s := .branch (.num 5) 5)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 2 = 3 from rfl] using h
  have hi4 : (elaborateText r5).instr 4 = some (.jump 10) := by
    have h := r5_instr (i := 3) (s := .jump 10)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 3 = 4 from rfl] using h
  have hi5 : (elaborateText r5).instr 5 = some (.ask 3) := by
    have h := r5_instr (i := 4) (s := .ask (.num 3))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 4 = 5 from rfl] using h
  have hi6 : (elaborateText r5).instr 6 = some (.take 4 3) := by
    have h := r5_instr (i := 5) (s := .take (.num 4) (.num 3))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 5 = 6 from rfl] using h
  have hi7 : (elaborateText r5).instr 7 = some (.msgPayload 2 4) := by
    have h := r5_instr (i := 6) (s := .msgPayload (.num 2) (.num 4))
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 6 = 7 from rfl] using h
  have hi8 : (elaborateText r5).instr 8 = some (.store 1 2 2 .sc 0 1 none) := by
    have h := r5_instr (i := 7) (s := .store (.num 1) (.num 2) (.num 2) .sc 0 1 none)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand, Option.map_none,
      show r5D.length + 7 = 8 from rfl] using h
  have hi9 : (elaborateText r5).instr 9 = some (.switchDomain 1) := by
    have h := r5_instr (i := 8) (s := .switchDomain 1)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 8 = 9 from rfl] using h
  have hi10 : (elaborateText r5).instr 10 = some .stop := by
    have h := r5_instr (i := 9) (s := .stop)
      (by simp only [r5S, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
        List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r5, elaborateStmt, elaborateOperand,
      show r5D.length + 9 = 10 from rfl] using h
  have hr9 : (elaborateText r5).AllReach 10 9 :=
    Code.AllReach.step (by omega) hi9 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hr8 : (elaborateText r5).AllReach 10 8 :=
    Code.AllReach.step (by omega) hi8 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr9)
  have hr7 : (elaborateText r5).AllReach 10 7 :=
    Code.AllReach.step (by omega) hi7 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr8)
  have hr6 : (elaborateText r5).AllReach 10 6 :=
    Code.AllReach.step (by omega) hi6 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr7)
  have hr5 : (elaborateText r5).AllReach 10 5 :=
    Code.AllReach.step (by omega) hi5 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact hr6)
  have hr4 : (elaborateText r5).AllReach 10 4 :=
    Code.AllReach.step (by omega) hi4 (by simp only [Instr.succs]; intro h; cases h)
      (fun q hq => by
        simp only [Instr.succs, List.mem_singleton] at hq
        subst hq
        exact Code.AllReach.here)
  have hchain : ∀ j, (elaborateText r5).AllReach j 5 →
      j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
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
            · cases h with
              | here => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
              | step _ his hs _ =>
                rw [hi10] at his
                cases his
                exact (hs rfl).elim
  refine code_joinAt_of_isJoin (b := 3) (j := 10) ⟨⟨?_, .branch 5 5, hi3, ?_⟩, ?_⟩
  · omega
  · intro q hq
    simp only [Instr.succs, List.mem_cons, List.mem_singleton] at hq
    rcases hq with rfl | rfl | hq
    · exact hr5
    · exact hr4
    · exact absurd hq (List.not_mem_nil q)
  · intro j' hj'
    obtain ⟨-, i, hi, hall⟩ := hj'
    rw [hi3] at hi
    cases hi
    have h5 := hall 5 List.mem_cons_self
    have h4 := hall 4 (List.mem_cons_of_mem 5 (List.mem_singleton_self 4))
    have hj4 : j' = 4 ∨ j' = 10 := by
      rcases allReach_next h4 hi4 (List.mem_singleton_self 10) with h | h
      · exact Or.inl h.symm
      · cases h with
        | here => exact Or.inr rfl
        | step _ his hs _ =>
          rw [hi10] at his
          cases his
          exact (hs rfl).elim
    rcases hj4 with rfl | rfl
    · have hc := hchain 4 h5
      rcases hc with h | h | h | h | h | h <;> omega
    · exact le_refl 10

/-- The event list of the erasure refuter run, with its duration, visibility,
    timing-cell and touch components as parameters. -/
def r5Evs (dC cell1 w1 : Nat) (visA : Bool) (dA cell2 w2 : Nat) (visBr : Bool)
    (dBr cellBr wBr : Nat) (visAsk : Bool)
    (dAsk cellAsk wAsk : Nat) (visTake : Bool) (dTake cellTake wTake : Nat)
    (visMsg : Bool) (dMsg cellMsg wMsg : Nat) (visStore : Bool)
    (dStore cellStore wStore : Nat) (visSw : Bool) (dSw cellSw wSw : Nat) :
    List (Option CEv) :=
  [some (.act 0 none false dC cell1 w1 false),
    some (.act 0 (some (.alloc 0 0 512 1 .data 0 dA (fun _ => some (0, 1)) false))
      visA dA cell2 w2
      (Instr.allocS 1 5 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival),
    some (.act 0 none visBr dBr cellBr wBr (Instr.branch 5 5).readsArrival),
    some (.act 0 (some (.ask 0 0)) visAsk dAsk cellAsk wAsk
      (Instr.ask 3).readsArrival),
    some (.env (.recv 0 ⟨0, 1, 7⟩)),
    some (.act 0 none visTake dTake cellTake wTake (Instr.take 4 3).readsArrival),
    some (.act 0 none visMsg dMsg cellMsg wMsg
      (Instr.msgPayload 2 4).readsArrival),
    some (.act 0 (some (.access 0 ⟨0, 0, true⟩
        ⟨0, .write, 7, .sc, 7, none, 1 ||| (1 <<< 64), 0, 1⟩ none dStore)) visStore dStore
      cellStore wStore (Instr.store 1 2 2 .sc 0 1 none).readsArrival),
    some (.act 0 (some (.switchDomain 0 1)) visSw dSw cellSw wSw
      (Instr.switchDomain 1).readsArrival)]

end Gabbro.Core.Goal.M1.RefAB
