module

public import Core.Lang.M0a.Proofs.Refuted.Line
public import Core.Trusted.Decl.Elaborate
import Core.Trusted.Proofs.Decl.PrintDeclText
import Core.Trusted.Proofs.Decl.PrintDeclTheorems

/-
  A text of declarations and instructions that writes its registers as numbers, read back: its header, its forms and its
  code are the lists it was made of, so nothing about such a text is found by looking at its characters.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The lines of the declarations `ds` and the instructions `ss`. -/
def refLines (ds : List DeclLine) (ss : List Stmt) : List (List Char) := ds.map declLine ++ ss.map stmtLine

/-- The text of the declarations `ds` and the instructions `ss`; a jump names its line, counted from the first line of
    the text. -/
@[irreducible] def refText (ds : List DeclLine) (ss : List Stmt) : String := String.ofList (joinLines (refLines ds ss))

/-- What `refText` needs to be read back: a header, declarations that can be printed, registers written as numbers. -/
structure Readable (ds : List DeclLine) (ss : List Stmt) : Prop where
  head : ds ≠ []
  decls : ∀ d ∈ ds, DeclPrintable d
  code : ∀ s ∈ ss, Numbered s

variable {ds : List DeclLine} {ss : List Stmt}

theorem refText_toList : (refText ds ss).toList = joinLines (refLines ds ss) := by
  unfold refText
  exact String.toList_ofList

namespace Readable

theorem wordy (R : Readable ds ss) : ∀ l ∈ refLines ds ss, Wordy l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hl
    exact .join (alnum_decl d)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    exact .join (alnum_stmt (R.code s hs))

theorem plain (R : Readable ds ss) : Plain (joinLines (refLines ds ss)) :=
  (Seg.joinLines fun l hl => Seg.wordy (R.wordy l hl)).plain

theorem strip (R : Readable ds ss) : stripText 0 (refText ds ss).toList = joinLines (refLines ds ss) := by
  rw [refText_toList, stripText_plain R.plain]

theorem strips (R : Readable ds ss) : (stripText? 0 (refText ds ss).toList).isSome = true := by
  rw [refText_toList, stripText?_plain R.plain]
  rfl

theorem rawLines (R : Readable ds ss) : rawLines (refText ds ss) = refLines ds ss := by
  rw [Ref.rawLines, R.strip]
  refine splitCharsAll_joinLines (fun he => ?_) fun l hl hn => (R.wordy l hl).ne rfl (cne rfl) _ hn rfl
  exact R.head (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1)

theorem no_empty (R : Readable ds ss) : ∀ l ∈ refLines ds ss, l ≠ [] := by
  intro l hl he
  subst he
  rcases List.mem_append.mp hl with hl | hl
  · obtain ⟨d, _, h⟩ := List.mem_map.mp hl
    have := wordsOf_decl d
    rw [h] at this
    cases this
  · obtain ⟨s, hs, h⟩ := List.mem_map.mp hl
    have := (headerLine_stmt (R.code s hs)).1
    rw [h] at this
    exact Bool.noConfusion this

theorem pieces (R : Readable ds ss) : splitChars (· == '\n') (stripText 0 (refText ds ss).toList) = refLines ds ss := by
  show (Ref.rawLines (refText ds ss)).filter (fun w => !w.isEmpty) = _
  rw [R.rawLines]
  refine List.filter_eq_self.mpr fun l hl => ?_
  cases l with
  | nil => exact absurd rfl (R.no_empty [] hl)
  | cons _ _ => rfl

theorem take_drop (R : Readable ds ss) : (refLines ds ss).takeWhile headerLine = ds.map declLine ∧
    (refLines ds ss).dropWhile headerLine = ss.map stmtLine := by
  have code := R.code
  clear R
  unfold refLines
  induction ds with
  | nil =>
    cases ss with
    | nil => exact ⟨rfl, rfl⟩
    | cons s ss =>
      have h := (headerLine_stmt (code s (.head _))).1
      simp only [List.map_nil, List.nil_append, List.map_cons, List.takeWhile_cons, List.dropWhile_cons, h,
        Bool.false_eq_true, ↓reduceIte, and_self]
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, List.takeWhile_cons, List.dropWhile_cons, headerLine_decl,
      ↓reduceIte, ih, and_self]

theorem headerLen (R : Readable ds ss) : headerLen (refText ds ss) = ds.length := by
  rw [Ref.headerLen, R.rawLines, R.take_drop.1, List.length_map]

theorem lineForms (R : Readable ds ss) :
    lineForms (refText ds ss) = ds.map (fun _ => LineForm.bad) ++ ss.map LineForm.atom := by
  rw [Ref.lineForms, R.rawLines, refLines, List.map_append, List.map_map, List.map_map]
  exact congrArg₂ (· ++ ·) (List.map_congr_left fun d _ => classifyLine_decl d)
    (List.map_congr_left fun s hs => classifyLine_stmt (R.code s hs))

theorem declsOf (R : Readable ds ss) : declsOf (refText ds ss) = ds.map some := by
  rw [Ref.declsOf, headerOf, R.pieces, R.take_drop.1]
  exact filterMap_printDeclWords R.decls

theorem declLines (R : Readable ds ss) : declLines (refText ds ss) = ds := by
  rw [Ref.declLines, R.declsOf]
  exact filterMap_some_map ds

theorem ascii (R : Readable ds ss) :
    ∀ c ∈ (refText ds ss).toList, c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat ≤ 126) := by
  intro c hc
  rw [refText_toList] at hc
  rcases mem_joinLines hc with rfl | ⟨l, hl, hc⟩
  · exact .inl rfl
  · exact .inr (.inr (toNat_inLine (inLine_wordy (R.wordy l hl) c hc)))

theorem sizes (R : Readable ds ss) (ns : List (List Char)) (tb : Reg) :
    ∀ n ∈ (Ref.lineForms (refText ds ss)).map (LineForm.size ns tb), n = 1 := by
  intro n hn
  rw [R.lineForms] at hn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hn
  rcases List.mem_append.mp hf with hf | hf
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
    rfl

/-- Every line is its own address. -/
theorem addr (R : Readable ds ss) (l : Nat) : addrOfText (refText ds ss) l = l := addrIn_ones (R.sizes _ _) l

end Readable

/-- The instruction at address `pc`, `n` the number of lines of the header. -/
def refInstr (n : Nat) (ss : List Stmt) (pc : Nat) : Option Instr :=
  if pc < n then none else ss[pc - n]?.map (elaborateStmt [])

/-- What stands at address `pc`. -/
def refPlaced (n : Nat) (ss : List Stmt) (pc : Nat) : Option Instr × Option Nat :=
  (refInstr n ss pc, if pc < n then none else some pc)

namespace Readable

theorem placed (R : Readable ds ss) :
    placed (refText ds ss) = (List.range (ds.length + ss.length)).map (refPlaced ds.length ss) := by
  have hl : (Ref.lineForms (refText ds ss)).length = ds.length + ss.length := by
    rw [R.lineForms, List.length_append, List.length_map, List.length_map]
  unfold Ref.placed
  dsimp only
  rw [hl]
  refine flatMap_eq_map_of_singleton _ fun i hi => ?_
  have hi := List.mem_range.mp hi
  have ha := addrIn_ones (R.sizes (namedRegs (refText ds ss)) (tempBase (refText ds ss)))
  rw [R.lineForms] at ha ⊢
  by_cases h : i < ds.length
  · rw [List.getElem?_append_left (by rw [List.length_map]; exact h), List.getElem?_map, List.getElem?_eq_getElem h]
    simp only [Option.map_some, Option.getD_some, lineFragment, refPlaced, refInstr, h, ↓reduceIte]
  · have h' : i - ds.length < ss.length := by omega
    rw [List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_of_not_lt h), List.length_map,
      List.getElem?_map, List.getElem?_eq_getElem h']
    simp only [Option.map_some, Option.getD_some, lineFragment, refPlaced, refInstr, h, ↓reduceIte,
      List.getElem?_eq_getElem h', Stmt.relocate_id ha]
    rw [elaborate_names (R.code _ (List.getElem_mem h')) _ []]

theorem refInstr_none {n pc : Nat} (h : n + ss.length ≤ pc) : refInstr n ss pc = none := by
  rw [refInstr, if_neg (by omega), List.getElem?_eq_none (by omega)]
  rfl

/-- The code of the text is its list of instructions, behind the header. -/
theorem instr (R : Readable ds ss) (pc : Nat) :
    (elaborateText (refText ds ss)).instr pc = refInstr ds.length ss pc := by
  show ((Ref.placed (refText ds ss))[pc]?).bind Prod.fst = _
  rw [R.placed, List.getElem?_map]
  by_cases h : pc < ds.length + ss.length
  · rw [List.getElem?_range h]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h),
      refInstr_none (Nat.le_of_not_lt h)]
    rfl

end Readable

end Gabbro.Core.Lang.M0a
