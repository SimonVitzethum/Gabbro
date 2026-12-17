module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB3.Lists2.ListsB25
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB3

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefAB

/-!
  The crash-scoped refuter text and execution over machine B: context
  `0` allocates a cell, a crash intervenes, and context `1` (whose
  entry is the free at line `3`) frees the empty handle of its fresh
  start, whose base and generation are those of the cell created
  before the crash.
-/

/-- The header of the crash-scoped refuter: context `1` enters at
    line `5`. -/
def rB11D : List DeclLine := [.entry 1 5]

/-- The body of the crash-scoped refuter: size `512`; allocate; one
    into register `2`; spawn the context in register `2`; free
    through register `1`. -/
def rB11S : List Stmt := [.const (.num 0) 512, .alloc (.num 1) (.num 0) 0 0 0 false,
  .const (.num 2) 1, .spawn (.num 2) 0, .free (.num 1)]

/-- The crash-scoped refuter text. -/
def rB11 : String := printTextOf rB11D rB11S

theorem rB11_ne : rB11D.length + rB11S.length ≠ 0 := by
  simp only [rB11D, rB11S, List.length_cons, List.length_nil]; omega

theorem rB11_declPrintable : ∀ d ∈ rB11D, DeclPrintable d := by
  intro d hd
  simp only [rB11D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem rB11_textOk : ∀ s ∈ rB11S, StmtTextOk s := by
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
        · have h6 := List.mem_singleton.mp h
          subst h6
          exact stmtTextOk_free

theorem rB11_decls : DeclsWellFormed rB11 := by
  refine Gabbro.Core.Goal.M1.RefNamed.declsWellFormed_printTextOf
    rB11_declPrintable rB11_textOk rB11_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (rB11_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [rB11D, rB11S, List.mem_cons, List.mem_singleton,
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

theorem rB11_wellFormed : WellFormedText rB11 := by
  refine Gabbro.Core.Goal.M1.RefNamed.wellFormedText_printTextOf
    rB11_declPrintable rB11_textOk rB11_ne rB11_decls rfl ?_ ?_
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
          · have h6 := List.mem_singleton.mp h
            subst h6
            rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [rB11D, List.mem_singleton, DeclLine.entry.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    constructor <;>
      simp only [rB11D, rB11S, List.length_cons, List.length_nil] <;> omega

/-- The free event of the crash-scoped refuter: context `1` frees the
    empty handle after the crash. -/
def freeEvB11 : Ev := .free 1 noHandle 1

/-- The tick event of context `1` after its free. -/
def tickEvB11 : Ev := .tick 1 1 false

/-- The touch event of context `1` after its free. -/
def touchEvB11 : Ev := .touch 1 0 0

/-- The post-crash allocation event: base `0`, generation `1`. -/
def allocEvB11 : Ev := .alloc 0 0 512 1 0 0 .data 0 1 (fun _ => some (0, 1))

/-- The spawn event of the crash-scoped refuter: context `0` spawns
    context `1` in domain `0`. -/
def spawnEvB11 : Ev := .spawn 0 1 0

/-- The events of the crash-scoped refuter: context `0`'s constant,
    allocation, second constant and spawn, the crash, context `0`'s
    constant, allocation, second constant and spawn again, then
    context `1`'s free, each with tick and touch. -/
def evsCrashB11 : List Ev :=
  [tickEvN, touchEvN, allocEv16, tickEvN, touchEvN, tickEvN, touchEvN, spawnEvB11,
    tickEvN, touchEvN, Ev.crash, tickEvN, touchEvN, allocEvB11, tickEvN, touchEvN,
    tickEvN, touchEvN, spawnEvB11, tickEvN, touchEvN, freeEvB11, tickEvB11, touchEvB11]

/-- The execution of `rB11`. -/
def xCrashB11 : Execution := Execution.ofList evsCrashB11 (fun _ => 0) none

/-- Every event of the crash-scoped list, with its index. -/
theorem evsCrashB11_cases {i : Nat} {e : Ev} (h : evsCrashB11[i]? = some e) :
    (i = 0 ∧ e = tickEvN) ∨ (i = 1 ∧ e = touchEvN) ∨ (i = 2 ∧ e = allocEv16) ∨
      (i = 3 ∧ e = tickEvN) ∨ (i = 4 ∧ e = touchEvN) ∨ (i = 5 ∧ e = tickEvN) ∨
      (i = 6 ∧ e = touchEvN) ∨ (i = 7 ∧ e = spawnEvB11) ∨ (i = 8 ∧ e = tickEvN) ∨
      (i = 9 ∧ e = touchEvN) ∨ (i = 10 ∧ e = Ev.crash) ∨ (i = 11 ∧ e = tickEvN) ∨
      (i = 12 ∧ e = touchEvN) ∨ (i = 13 ∧ e = allocEvB11) ∨ (i = 14 ∧ e = tickEvN) ∨
      (i = 15 ∧ e = touchEvN) ∨ (i = 16 ∧ e = tickEvN) ∨ (i = 17 ∧ e = touchEvN) ∨
      (i = 18 ∧ e = spawnEvB11) ∨ (i = 19 ∧ e = tickEvN) ∨ (i = 20 ∧ e = touchEvN) ∨
      (i = 21 ∧ e = freeEvB11) ∨ (i = 22 ∧ e = tickEvB11) ∨
      (i = 23 ∧ e = touchEvB11) := by
  have hi : i < 24 := (List.getElem_of_getElem? h).1
  interval_cases i <;>
    simp only [evsCrashB11, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at h <;>
    first
      | exact Or.inl ⟨rfl, h.symm⟩
      | exact Or.inr (Or.inl ⟨rfl, h.symm⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, h.symm⟩)))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩))))))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h.symm⟩)))))))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, h.symm⟩))))))))))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨rfl, h.symm⟩))))))))))))))))))))))

end Gabbro.Core.Goal.M1.RefAB3
