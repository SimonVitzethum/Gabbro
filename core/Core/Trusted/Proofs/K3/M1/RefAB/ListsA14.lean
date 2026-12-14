module

public import Core.Trusted.Proofs.K3.M1.RefAB.ListsA13

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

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

/-- Its body: size `512`; allocate label `1`; ask `0` (register `3` holds `0`);
    take the answer; read its payload; store it through the new handle; switch
    domain `1` without erasing. -/
def r5S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 1 0 0 false,
  .ask (.num 3), .take (.num 4) (.num 3), .msgPayload (.num 2) (.num 4),
  .store (.num 1) (.num 2) (.num 2) .sc 0 1 none, .switchDomain 1]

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
      exact stmtTextOk_alloc
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_ask
      · have h5 := List.mem_cons.mp h
        rcases h5 with h | h
        · subst h
          exact stmtTextOk_take
        · have h6 := List.mem_cons.mp h
          rcases h6 with h | h
          · subst h
            exact stmtTextOk_msgPayload
          · have h7 := List.mem_cons.mp h
            rcases h7 with h | h
            · subst h
              exact stmtTextOk_store
            · have h8 := List.mem_singleton.mp h
              subst h8
              exact stmtTextOk_switchDomain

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
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) | exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r5_wellFormed : WellFormedText r5 := by
  refine wellFormedText_printTextOf r5_declPrintable r5_textOk r5_ne r5_decls ?_ ?_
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
              · have h8 := List.mem_singleton.mp h
                subst h8
                rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r5D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [List.not_mem_nil, not_false_eq_true])

/-- The run of the erasure refuter from the start state: const, alloc, ask, the
    answer `7` at label `1`, take, payload, the labelled store (a secret write
    of domain `0` at word `0`), and the domain switch. The state before the
    switch (step `16` of the emitted run) has domain `0` and the single secret
    write `(0, 0, 0, 0)`. -/
/-- The event list of the erasure refuter run, with its duration, visibility,
    timing-cell and touch components as parameters. -/
def r5Evs (dC cell1 w1 : Nat) (visA : Bool) (dA cell2 w2 : Nat) (visAsk : Bool)
    (dAsk cellAsk wAsk : Nat) (visTake : Bool) (dTake cellTake wTake : Nat)
    (visMsg : Bool) (dMsg cellMsg wMsg : Nat) (visStore : Bool)
    (dStore cellStore wStore : Nat) (visSw : Bool) (dSw cellSw wSw : Nat) :
    List (Option CEv) :=
  [some (.act 0 none false dC cell1 w1 false),
    some (.act 0 (some (.alloc 0 0 512 1 .data 0 dA (fun _ => some (0, 1)) false))
      visA dA cell2 w2
      (Instr.alloc 1 0 1 0 0 (fun _ => some (0, 1)) false).readsArrival),
    some (.act 0 (some (.ask 0 0)) visAsk dAsk cellAsk wAsk
      (Instr.ask 3).readsArrival),
    some (.env (.recv 0 ⟨0, 1, 7⟩)),
    some (.act 0 none visTake dTake cellTake wTake (Instr.take 4 3).readsArrival),
    some (.act 0 none visMsg dMsg cellMsg wMsg
      (Instr.msgPayload 2 4).readsArrival),
    some (.act 0 (some (.access 0 ⟨0, 0, true⟩
        ⟨0, .write, 7, .sc, 7, none, 1, 0, 1⟩ none dStore)) visStore dStore
      cellStore wStore (Instr.store 1 2 2 .sc 0 1 none).readsArrival),
    some (.act 0 (some (.switchDomain 0 1)) visSw dSw cellSw wSw
      (Instr.switchDomain 1).readsArrival)]

end Gabbro.Core.Goal.M1.RefAB
