module

public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The first named refuters over printed texts: the ill-formed declarations refuter
  (NV:264), the unknown host contract refuter (NV:265), the empty durable region
  refuter (NV:344) and the unstrippable text (NV:345).
-/

/-- The header of the declarations refuter: the `os` item is declared twice. -/
def r264D : List DeclLine := [.os 0, .os 0]

/-- Its body: the sending loop, its head at absolute line `2`. -/
def r264S : List Stmt := [p0Send, .jump 2]

/-- The ill-formed declarations refuter text. -/
def r264 : String := printTextOf r264D r264S

theorem r264_ne : r264D.length + r264S.length ≠ 0 := by
  simp only [r264D, r264S, List.length_cons, List.length_nil]; omega

theorem r264_declPrintable : ∀ d ∈ r264D, DeclPrintable d := by
  intro d hd
  simp only [r264D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

theorem r264_textOk : ∀ s ∈ r264S, StmtTextOk s := by
  intro s hs
  simp only [r264S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

/-- NV:264: a refused text whose declarations are ill formed (the `os` item twice). -/
theorem k3m1_nv264 {M : CodeModel} (_hE : M.elaborate = elaborateText)
    (hacc : M.accepts r264 = false) :
    ∃ p, ¬ M.accepts p ∧ ¬ DeclsWellFormed p := by
  refine ⟨r264, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], ?_⟩
  intro hwf
  have hof : declsOf r264 = r264D.map some :=
    declsOf_printTextOf r264_declPrintable r264_textOk r264_ne
  have hdl : declLines r264 = r264D :=
    declLines_printTextOf r264_declPrintable r264_textOk r264_ne
  simp only [DeclsWellFormed, hof, hdl, r264D, List.filterMap_cons, List.filterMap_nil,
    DeclLine.key, Option.toList_some, List.append_nil, List.map_cons, List.map_nil,
    Option.some.injEq] at hwf
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    or_false, not_false_eq_true, not_true_eq_false, and_true, and_false, false_and,
    true_and] at hwf

/-- The header of the host refuter: host contract `99`, which the catalogue does not hold. -/
def r265D : List DeclLine := [.os 99]

/-- Its body: the sending loop, its head at absolute line `1`. -/
def r265S : List Stmt := [p0Send, .jump 1]

/-- The unknown-host refuter text. -/
def r265 : String := printTextOf r265D r265S

theorem r265_ne : r265D.length + r265S.length ≠ 0 := by
  simp only [r265D, r265S, List.length_cons, List.length_nil]; omega

theorem r265_declPrintable : ∀ d ∈ r265D, DeclPrintable d := by
  intro d hd
  simp only [r265D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r265_textOk : ∀ s ∈ r265S, StmtTextOk s := by
  intro s hs
  simp only [r265S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem r265_h54 : ∀ s ∈ r265S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r265S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r265` are well formed. -/
theorem r265_decls : DeclsWellFormed r265 := by
  refine declsWellFormed_printTextOf r265_declPrintable r265_textOk r265_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r265_h54 <;>
    ((repeat intro) <;> simp_all only [r265D, r265S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r265D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r265` is a well-formed text. -/
theorem r265_wellFormed : WellFormedText r265 := by
  refine wellFormedText_printTextOf r265_declPrintable r265_textOk r265_ne r265_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r265S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r265D, List.length_cons, List.length_nil]; omega, by simp only [r265D, r265S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r265D, List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl

/-- NV:265: a refused well-formed text selecting no catalogue host contract. -/
theorem k3m1_nv265 {M : CodeModel} (_hE : M.elaborate = elaborateText)
    (hacc : M.accepts r265 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (S.osCatalogue (osOfText p)).isNone := by
  refine ⟨r265, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r265_wellFormed, ?_⟩
  have hos : osOfText r265 = 99 := by
    show osOfText (printTextOf r265D r265S) = 99
    rw [osOfText_printTextOf r265_declPrintable r265_textOk r265_ne]
    simp only [r265D]
    rfl
  rw [hos]
  rfl

/-- The header of the durable refuter: an empty durable region at word `0`. -/
def r344D : List DeclLine := [.durable 0 0]

/-- Its body: the sending loop, its head at absolute line `1`. -/
def r344S : List Stmt := [p0Send, .jump 1]

/-- The empty durable region refuter text. -/
def r344 : String := printTextOf r344D r344S

theorem r344_ne : r344D.length + r344S.length ≠ 0 := by
  simp only [r344D, r344S, List.length_cons, List.length_nil]; omega

theorem r344_declPrintable : ∀ d ∈ r344D, DeclPrintable d := by
  intro d hd
  simp only [r344D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl
  exact True.intro

theorem r344_textOk : ∀ s ∈ r344S, StmtTextOk s := by
  intro s hs
  simp only [r344S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_jump

theorem r344_h54 : ∀ s ∈ r344S, declareLine (joinWords (printStmt s)) = false := by
  intro s hs
  simp only [r344S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_p0Send, p0Send, printStmt]; rfl
  · simp only [declareLine, wordsOf_printStmt stmtTextOk_jump, printStmt]; rfl

/-- The declarations of `r344` are well formed. -/
theorem r344_decls : DeclsWellFormed r344 := by
  refine declsWellFormed_printTextOf r344_declPrintable r344_textOk r344_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r344_h54 <;>
    ((repeat intro) <;> simp_all only [r344D, r344S, List.mem_cons, List.not_mem_nil, or_false,
      false_or, reduceCtorEq, DeclLine.os.injEq, DeclLine.durable.injEq, DeclLine.deviceBase.injEq,
      DeclLine.entry.injEq, DeclLine.share.injEq, List.length_cons, List.length_nil, exists_false, false_and,
      and_false, not_false_eq_true, List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
      List.append_nil, List.nodup_cons, List.nodup_nil, and_true] <;>
      (try simp only [Domain, Ctx, Lock]) <;> try omega) <;>
    (simp only [r344D, List.filterMap_cons, List.filterMap_nil, DeclLine.key,
      Option.toList_some, List.append_nil, List.nodup_cons, List.nodup_nil,
      List.not_mem_nil, not_false_eq_true, and_true])

/-- `r344` is a well-formed text. -/
theorem r344_wellFormed : WellFormedText r344 := by
  refine wellFormedText_printTextOf r344_declPrintable r344_textOk r344_ne r344_decls rfl
    ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r344S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> simp only [p0Send, Stmt.send.injEq, reduceCtorEq, or_false] at h
    · rcases hst with h | ⟨r, h⟩
      · simp only [Stmt.jump.injEq] at h
        subst h
        exact Or.inl ⟨by simp only [r344D, List.length_cons, List.length_nil]; omega, by simp only [r344D, r344S, List.length_cons, List.length_nil]; omega⟩
      · simp only [Stmt.branch.injEq, reduceCtorEq, or_false] at h
  · intro c l hl
    simp only [r344D, List.mem_cons, List.not_mem_nil, or_false] at hl
    cases hl

/-- NV:344: a refused well-formed text whose durable region is not mappable on S. -/
theorem k3m1_nv344 {M : CodeModel} (_hE : M.elaborate = elaborateText)
    (hacc : M.accepts r344 = false) :
    ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ durableMappableS p := by
  refine ⟨r344, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r344_wellFormed, ?_⟩
  intro hmap
  have hmem : some (DeclLine.durable 0 0) ∈ declsOf r344 := by
    show some (DeclLine.durable 0 0) ∈ declsOf (printTextOf r344D r344S)
    rw [declsOf_printTextOf r344_declPrintable r344_textOk r344_ne]
    simp only [r344D, List.map_cons, List.map_nil]
    exact List.mem_cons_self
  have hpos := hmap 0 0 hmem
  omega

/-- The unstrippable text: a lone literal starter. -/
def r345 : String := "'"

/-- NV:345: a refused text that does not strip. -/
theorem k3m1_nv345 {M : CodeModel} (_hE : M.elaborate = elaborateText)
    (hacc : M.accepts r345 = false) :
    ∃ p, ¬ M.accepts p ∧ (stripText? 0 p.toList) = none := by
  refine ⟨r345, by simp only [hacc, Bool.false_eq_true, not_false_eq_true], ?_⟩
  rfl

end Gabbro.Core.Goal.M1.RefNamed
