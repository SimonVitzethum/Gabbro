module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA5
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  Header refuters over machine A (NV:228): crash consistency and crash images
  (indices 13 and 14, a crash before any write, against a recovery invariant
  `word 0 = 7` the durable contents, all zero, violate) and declared budgets
  (index 11, a budget of `1` against three instructions of duration `1` each).
-/

/-- Rows hold of a printed header/body text whose own selected rows hold, whose
    host selection is the default contract, on platform-true hardware. -/
theorem rowsHold_printHeader {M : CodeModel} (hE : M.elaborate = elaborateText)
    {ds : List DeclLine} {ss : List Stmt}
    (hds : ∀ d ∈ ds, DeclPrintable d) (hss : ∀ s ∈ ss, StmtTextOk s)
    (hne : ds.length + ss.length ≠ 0)
    {h : Hw} (hplat : h.PlatformOk) (hblind : h.blindHost = false)
    (hholds : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 32, 18] : List Nat), (catalogue i).holds h)
    (hrow : ∀ i ∈ rowsOfText (printTextOf ds ss), (catalogue i).holds h)
    (hos : osOfText (printTextOf ds ss) = 0) :
    M.rowsHold (printTextOf ds ss) h := by
  refine rowsHold_of ?_ hplat ?_
  · intro i hi
    exact rowsOf_mem_cases hE hds hss hne hholds hrow hi
  · rw [hos, blind_osZero, hblind]

/-- The header of the crash refuters: a durable region of `512` words at `0`, and
    the recovery invariant that word `0` is `7`. -/
def r13D : List DeclLine := [.durable 0 512, .recover [.eq 0 7]]

/-- Its body: one `const` (the crash comes before it runs). -/
def r13S : List Stmt := [.const (.num 0) 0, .stop]

/-- The crash refuter text. -/
def r13 : String := printTextOf r13D r13S

theorem r13_ne : r13D.length + r13S.length ≠ 0 := by
  simp only [r13D, r13S, List.length_cons, List.length_nil]; omega

theorem r13_declPrintable : ∀ d ∈ r13D, DeclPrintable d := by
  intro d hd
  simp only [r13D, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact True.intro
  · intro hcon
    cases hcon

theorem r13_textOk : ∀ s ∈ r13S, StmtTextOk s := by
  intro s hs
  simp only [r13S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_const
  · exact stmtTextOk_stop

theorem r13_decls : DeclsWellFormed r13 := by
  refine declsWellFormed_printTextOf r13_declPrintable r13_textOk r13_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (fun as has => by
      simp only [r13D, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at has
      rcases has with h | h
      · cases h
      · injection h with h'
        subst h'
        exact ⟨0, 512,
          by show DeclLine.durable 0 512 ∈ [DeclLine.durable 0 512,
              DeclLine.recover [.eq 0 7]]; exact List.mem_cons_self, by omega,
          fun a ha => by
            simp only [List.mem_singleton] at ha
            subst ha
            show (0 : Nat) ≤ 0 ∧ (0 : Nat) < 0 + 512
            exact ⟨Nat.le_refl 0, by omega⟩⟩)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r13_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r13D, r13S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.durable.injEq, DeclLine.recover.injEq] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact (by omega : (0 : Nat) < 2 ^ 64 ∧ 7 < 2 ^ 64) |
      exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r13_wellFormed : WellFormedText r13 := by
  refine wellFormedText_printTextOf r13_declPrintable r13_textOk r13_ne r13_decls rfl ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r13S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r13D, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> cases h

/-- The recovery invariant of the crash refuter text at the all-zero contents. -/
theorem r13_recover_zero {M : CodeModel} : (M.decl r13).recover (fun _ => 0) = false := by
  show (Decl.ofText (printTextOf r13D r13S)).recover (fun _ => 0) = false
  rw [decl_recover_printTextOf r13_declPrintable r13_textOk r13_ne]
  rfl

/-- NV:228 index `13` (`CrashConsistent`): at the crash, the durable contents (all
    zero) violate the declared recovery invariant. -/
theorem k3m1_nv228_j13 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r13 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 13 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  set h' : Hw := { h with crashes := true } with hh'def
  have hplat' : h'.PlatformOk :=
    platformOk_with hplat false false true false false (fun _ => true)
  have hblind' : h'.blindHost = false := hblind
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 32, 18] : List Nat), (catalogue i).holds h' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 32 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hrow : ∀ i ∈ rowsOfText r13, (catalogue i).holds h' := by
    intro i hi
    have h1 : rowsOfText r13 = [] := by
      show rowsOfText (printTextOf r13D r13S) = []
      rw [rowsOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
      simp only [r13D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r13 = 0 := by
    show osOfText (printTextOf r13D r13S) = 0
    rw [osOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
    rfl
  have hrowsH : M.rowsHold r13 h' :=
    rowsHold_printHeader hE r13_declPrintable r13_textOk r13_ne hplat' hblind'
      hholds' hrow hos
  obtain ⟨v, hstep, -, -, -⟩ := env_from (M := M) (p := r13) (h := h')
    (u := M.init r13) (r := .crash) (Or.inr (Or.inl rfl)) (show h'.crashes = true from rfl)
  refine ⟨r13, h', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r13_wellFormed, hrowsH, (hholds' 3 List.mem_cons_self),
    (hholds' 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), [some (.env .crash)], v,
    ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h13 : CrashConsistent (M.decl r13) (M.start r13) (emitted CEv.emit _) := hg
  have h0 : (M.decl r13).recover (fun _ => 0) = true :=
    h13 0 .crash (by rfl) (fun _ => 0) (fun l => Or.inl rfl)
  have hrec : (M.decl r13).recover (fun _ => 0) = false := r13_recover_zero
  rw [hrec] at h0
  cases h0

/-- NV:228 index `14` (`CrashImages`): the all-zero durable image at the first crash
    violates the declared recovery invariant. -/
theorem k3m1_nv228_j14 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r13 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 14 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  set h' : Hw := { h with crashes := true } with hh'def
  have hplat' : h'.PlatformOk :=
    platformOk_with hplat false false true false false (fun _ => true)
  have hblind' : h'.blindHost = false := hblind
  have hholds' : ∀ i ∈ ([3, 5, 7, 10, 12, 15, 32, 18] : List Nat), (catalogue i).holds h' := by
    intro i hi
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hholds 3 List.mem_cons_self
    · exact hholds 5 (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact hholds 10 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact hholds 12 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact hholds 15 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))
    · exact hholds 32 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
    · exact hholds 18 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  have hrow : ∀ i ∈ rowsOfText r13, (catalogue i).holds h' := by
    intro i hi
    have h1 : rowsOfText r13 = [] := by
      show rowsOfText (printTextOf r13D r13S) = []
      rw [rowsOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
      simp only [r13D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r13 = 0 := by
    show osOfText (printTextOf r13D r13S) = 0
    rw [osOfText_printTextOf r13_declPrintable r13_textOk r13_ne]
    rfl
  have hrowsH : M.rowsHold r13 h' :=
    rowsHold_printHeader hE r13_declPrintable r13_textOk r13_ne hplat' hblind'
      hholds' hrow hos
  obtain ⟨v, hstep, -, -, -⟩ := env_from (M := M) (p := r13) (h := h')
    (u := M.init r13) (r := .crash) (Or.inr (Or.inl rfl)) (show h'.crashes = true from rfl)
  refine ⟨r13, h', by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r13_wellFormed, hrowsH, (hholds' 3 List.mem_cons_self),
    (hholds' 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), [some (.env .crash)], v,
    ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h14 : CrashImages (M.decl r13) (M.start r13) (emitted CEv.emit _) := hg
  have himg : DurableImageStep (M.start r13) [Step.crash] 0 (fun _ => 0) :=
    fun l => Or.inr (Or.inl ⟨rfl, fun u _ hu => by omega⟩)
  have h0 : (M.decl r13).recover (fun _ => 0) = true :=
    h14 0 (by rfl) (fun _ => 0) himg
  have hrec : (M.decl r13).recover (fun _ => 0) = false := r13_recover_zero
  rw [hrec] at h0
  cases h0

end Gabbro.Core.Goal.M1.RefAB
