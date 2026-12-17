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

/-- The header of the race refuter: context `1` enters at body line `8`
    (address `9`). -/
def r10D : List DeclLine := [.entry 1 9]

/-- Its body: size `512`; allocate; one in register `3`; spawn context `1`;
    one in register `4`; grant the handle to context `1`; one in register `2`;
    jump over context `1`'s segment; context `1`: pick the handle, store
    non-atomically; context `0`'s store segment. -/
def r10S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false,
  .const (.num 3) 1, .spawn (.num 3) 0, .const (.num 4) 1,
  .grant (.num 1) (.num 4) none, .const (.num 2) 1, .jump 12,
  .pick (.num 1) (.num 5), .store (.num 1) (.num 6) (.num 2) .na 0 1 none,
  .const (.num 2) 2, .store (.num 1) (.num 6) (.num 2) .na 0 1 none]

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
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_alloc
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_const
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_spawn
        · have h6 := List.mem_cons.mp h
          rcases h6 with h | h
          · subst h
            exact stmtTextOk_const
          · have h7 := List.mem_cons.mp h
            rcases h7 with h | h
            · subst h
              exact stmtTextOk_grant_none
            · have h8 := List.mem_cons.mp h
              rcases h8 with h | h
              · subst h
                exact stmtTextOk_const
              · have h9 := List.mem_cons.mp h
                rcases h9 with h | h
                · subst h
                  exact stmtTextOk_jump
                · have h10 := List.mem_cons.mp h
                  rcases h10 with h | h
                  · subst h
                    exact stmtTextOk_pick15
                  · have h11 := List.mem_cons.mp h
                    rcases h11 with h | h
                    · subst h
                      exact stmtTextOk_store
                    · have h12 := List.mem_cons.mp h
                      rcases h12 with h | h
                      · subst h
                        exact stmtTextOk_const
                      · have h13 := List.mem_singleton.mp h
                        subst h13
                        exact stmtTextOk_store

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
  refine wellFormedText_printTextOf r10_declPrintable r10_textOk r10_ne r10_decls rfl ?_ ?_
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
          rcases hst with h | ⟨r, h⟩ <;> cases h
        · have h5 := List.mem_cons.mp h
          rcases h5 with h | h
          · subst h
            rcases hst with h | ⟨r, h⟩ <;> cases h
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
                    rcases hst with h | ⟨r, h⟩
                    · cases h
                      left
                      constructor <;>
                        simp only [r10D, r10S, List.length_cons, List.length_nil] <;> omega
                    · cases h
                  · have h10 := List.mem_cons.mp h
                    rcases h10 with h | h
                    · subst h
                      rcases hst with h | ⟨r, h⟩ <;> cases h
                    · have h11 := List.mem_cons.mp h
                      rcases h11 with h | h
                      · subst h
                        rcases hst with h | ⟨r, h⟩ <;> cases h
                      · have h12 := List.mem_cons.mp h
                        rcases h12 with h | h
                        · subst h
                          rcases hst with h | ⟨r, h⟩ <;> cases h
                        · have h13 := List.mem_singleton.mp h
                          subst h13
                          rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r10D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [r10D, r10S, List.length_cons, List.length_nil] <;> omega

/-- The event list of the first half of the race run (context `0` through its
    second constant), with duration, visibility, timing-cell and touch
    components as parameters. -/
def r10Evs1 (dC cellC wC : Nat) (visA : Bool) (dA cellA wA : Nat)
    (dC3 cellC3 wC3 : Nat) (visSp : Bool) (dSp cellSp wSp : Nat)
    (dC4 cellC4 wC4 : Nat) (visG : Bool) (dG cellG wG dC2 cellC2 wC2 : Nat) :
    List (Option CEv) :=
  [some (.act 0 none false dC cellC wC false),
    some (.act 0 (some (.alloc 0 0 512 0 .data 0 dA (fun _ => some (0, 1)) false))
      visA dA cellA wA
      (Instr.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false).readsArrival),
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

end Gabbro.Core.Goal.M1.RefAB
