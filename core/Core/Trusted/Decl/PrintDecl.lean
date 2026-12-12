module

public import Core.Trusted.Decl.DeviceNames
public import Core.Trusted.Decl.PrintText
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
@[expose] public section
namespace Gabbro.Core.Ref
/-
  Printing declarations: `declWordsOf` writes each declaration as the word list `declOfWords`
  reads (after the `declare` head word, which `printDeclWords` supplies). A declaration is
  printable when its list-shaped parts fit the reader's conditions (`DeclPrintable`): a recovery
  has at least one atom, a random declaration has at least one weight, and a device carries at
  most twelve parameters.
-/
/-- The words of a recovery atom, as `atomOf` reads them. -/
def atomWords : RecoverAtom → List (List Char)
  | .eq l n => ["eq".toList, numWord l, numWord n]
  | .ne l n => ["ne".toList, numWord l, numWord n]
  | .le l l' => ["le".toList, numWord l, numWord l']

/-- The words of a recovery condition: its atoms' words joined by `or`. -/
def printAtoms : List RecoverAtom → List (List Char)
  | [] => []
  | a :: rest => atomWords a ++ (match rest with
    | [] => []
    | _ :: _ => "or".toList :: printAtoms rest)

/-- The words of a list of triples, each number as its decimal word. -/
def flatten3Word : List (Nat × Nat × Nat) → List (List Char)
  | [] => []
  | (a, b, c) :: ts => numWord a :: numWord b :: numWord c :: flatten3Word ts

/-- A list of triples flattened to its numbers. -/
def flatten3N : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (a, b, c) :: ts => a :: b :: c :: flatten3N ts

/-- The words of a list of session transitions, direction as `0` or `1`. -/
def flatten4Word : List (Nat × Bool × Nat × Nat) → List (List Char)
  | [] => []
  | (a, d, b, c) :: ts => numWord a :: boolWord d :: numWord b :: numWord c :: flatten4Word ts

/-- A list of session transitions flattened to its numbers, direction as `0` or `1`. -/
def flatten4N : List (Nat × Bool × Nat × Nat) → List Nat
  | [] => []
  | (a, d, b, c) :: ts => a :: (if d then 1 else 0) :: b :: c :: flatten4N ts

/-- A declaration the printer writes and the reader reads back: list-shaped parts within the
    reader's conditions. -/
def DeclPrintable : DeclLine → Prop
  | .recover atoms => atoms ≠ []
  | .random _ ws => ws ≠ []
  | .device _ _ ps => ps.length ≤ 12
  | _ => True

/-- The words of a declaration after the `declare` head word, as `declOfWords` reads them. -/
def declWordsOf : DeclLine → List (List Char)
  | .constTime n => ["consttime".toList, numWord n]
  | .budget d n => ["budget".toList, numWord d, numWord n]
  | .memLimit d n => ["memlimit".toList, numWord d, numWord n]
  | .holdLimit l n => ["holdlimit".toList, numWord l, numWord n]
  | .outside c k => ["outside".toList, numWord c, numWord k]
  | .domain c d => ["domain".toList, numWord c, numWord d]
  | .row i => ["row".toList, numWord i]
  | .recover atoms => "recover".toList :: printAtoms atoms
  | .release c ch => ["release".toList, numWord c, numWord ch]
  | .level d n => ["level".toList, numWord d, numWord n]
  | .deterministic => ["deterministic".toList]
  | .random q ws => "random".toList :: numWord q :: ws.map numWord
  | .ends c n p r => ["ends".toList, numWord c, numWord n, numWord p, numWord r]
  | .terminates c => ["terminates".toList, numWord c]
  | .expected c b => ["expected".toList, numWord c, numWord b]
  | .privacy q p r => ["privacy".toList, numWord q, numWord p, numWord r]
  | .guess q p r k => ["guess".toList, numWord q, numWord p, numWord r, numWord k]
  | .protocol ch ts => "protocol".toList :: numWord ch :: flatten3Word ts
  | .share d n => ["share".toList, numWord d, numWord n]
  | .device d c ps => "device".toList :: nameOfDevice d :: numWord c :: ps.map numWord
  | .deviceBase b => ["devicebase".toList, numWord b]
  | .session ch q side ts =>
    "session".toList :: numWord ch :: numWord q :: numWord (if side then 1 else 0) ::
      flatten4Word ts
  | .sends c chs => "sends".toList :: numWord c :: chs.map numWord
  | .asks c qs => "asks".toList :: numWord c :: qs.map numWord
  | .faults k none => ["faults".toList, numWord k]
  | .faults k (some p) => ["faults".toList, numWord k, numWord p]
  | .os n => ["os".toList, numWord n]
  | .label q n => ["label".toList, numWord q, numWord n]
  | .durable b n => ["durable".toList, numWord b, numWord n]
  | .switch d e => ["switch".toList, numWord d, numWord e]
  | .entry c line => ["entry".toList, numWord c, numWord line]

/-- The words of a declaration's printed line, with its `declare` head word. -/
def printDeclWords (d : DeclLine) : List (List Char) :=
  "declare".toList :: declWordsOf d


/-- The printed text of a list of declarations. -/
def printDeclText (ds : List DeclLine) : String :=
  String.ofList (joinLines (ds.map fun d => joinWords (printDeclWords d)))



theorem not_sep_of_not_wordSep {c : Char} (h : ¬ wordSep c) :
    ¬ (c == ' ' || c == '\t' || c == '\r') := by
  intro hs
  rw [Bool.or_eq_true, Bool.or_eq_true] at hs
  rcases hs with (h1 | h1) | h1
  · exact h ((beq_iff_eq.mp h1) ▸ (show wordSep ' ' = true from rfl))
  · exact h ((beq_iff_eq.mp h1) ▸ (show wordSep '\t' = true from rfl))
  · exact h ((beq_iff_eq.mp h1) ▸ (show wordSep '\r' = true from rfl))

theorem wordsOf_printDeclWords (d : DeclLine) :
    wordsOf (joinWords (printDeclWords d)) = printDeclWords d :=
  splitChars_joinWords_gen (show (fun ch => ch == ' ' || ch == '\t' || ch == '\r') ' ' = true from rfl)
    (fun w hw => ⟨(wordOk_printDeclWords d hw).1,
      fun c hc => not_sep_of_not_wordSep ((wordOk_printDeclWords d hw).2 c hc)⟩)

theorem headerLine_joinWords_printDeclWords (d : DeclLine) :
    headerLine (joinWords (printDeclWords d)) = true := by
  show (match wordsOf (joinWords (printDeclWords d)) with
    | w :: tail => w == "declare".toList
    | [] => true) = true
  rw [wordsOf_printDeclWords, printDeclWords]
  rfl

theorem takeWhile_all_true {p : List Char → Bool} {ls : List (List Char)}
    (h : ∀ l ∈ ls, p l = true) : ls.takeWhile p = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have hl : p l = true := h l List.mem_cons_self
    have hls : ∀ x ∈ ls, p x = true := fun x hx => h x (List.mem_cons_of_mem l hx)
    simp only [List.takeWhile_cons, hl, if_true, ih hls]

theorem isEmpty_joinWords_printDeclWords (d : DeclLine) :
    (joinWords (printDeclWords d)).isEmpty = false := by
  have hmem : 'd' ∈ joinWords (printDeclWords d) := by
    cases hd : declWordsOf d with
    | nil =>
      have hj : joinWords (printDeclWords d) = "declare".toList := by
        simp only [printDeclWords, hd, joinWords, List.isEmpty_nil, ite_true, List.append_nil]
      rw [hj]
      exact List.mem_cons_self
    | cons w ws =>
      have hj : joinWords (printDeclWords d) =
          "declare".toList ++ (' ' :: joinWords (declWordsOf d)) := by
        simp only [printDeclWords, hd, joinWords, List.isEmpty_cons, Bool.false_eq_true,
          ite_false]
      rw [hj]
      exact List.mem_append_left _ List.mem_cons_self
  cases h2 : joinWords (printDeclWords d) with
  | nil =>
    rw [h2] at hmem
    simp only [List.not_mem_nil] at hmem
  | cons c t => rfl

theorem filterMap_printDeclWords {ds : List DeclLine}
    (hds : ∀ d ∈ ds, DeclPrintable d) :
    (ds.map fun d => joinWords (printDeclWords d)).filterMap
      (fun line => match wordsOf line with
        | w :: rest => if w == "declare".toList then some (declOfWords rest) else none
        | [] => none) = ds.map some := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have hd : DeclPrintable d := hds d List.mem_cons_self
    have hds' : ∀ x ∈ ds, DeclPrintable x := fun x hx => hds x (List.mem_cons_of_mem d hx)
    simp only [List.map_cons, List.filterMap_cons, wordsOf_printDeclWords, ih hds']
    simp only [printDeclWords, beq_iff_eq, eq_self_iff_true, ite_true,
      declOfWords_printDecl hd, List.map_cons]

theorem filter_isEmpty_map_printDeclWords (ds : List DeclLine) :
    (ds.map fun d => joinWords (printDeclWords d)).filter (fun w => !w.isEmpty) =
      ds.map fun d => joinWords (printDeclWords d) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.filter_cons, isEmpty_joinWords_printDeclWords, Bool.not_false,
      ite_true, ih]

/-- A printed declaration text reads back to its declarations. -/
theorem declsOf_printDeclText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) :
    declsOf (printDeclText ds) = ds.map some := by
  have hstrip : ∀ ds : List DeclLine, stripText 0 (printDeclText ds).toList =
      joinLines (ds.map fun d => joinWords (printDeclWords d)) := by
    intro ds
    rw [show (printDeclText ds).toList =
        joinLines (ds.map fun d => joinWords (printDeclWords d)) from String.toList_ofList]
    apply stripText_zero_id
    intro c hc
    rcases mem_joinLines hc with rfl | ⟨l, hl, hc'⟩
    · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
        char_ne_of_toNat_ne (by decide)⟩
    · simp only [List.mem_map] at hl
      obtain ⟨d, _, rfl⟩ := hl
      rcases mem_joinWords hc' with rfl | ⟨w, hw, hc''⟩
      · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
          char_ne_of_toNat_ne (by decide)⟩
      · have hwok := wordOk_printDeclWords d hw
        refine ⟨?_, ?_, ?_⟩ <;> intro heq
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '/' = true from rfl))
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '"' = true from rfl))
        · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '\'' = true from rfl))
  have hsplit : ∀ ds : List DeclLine, ds ≠ [] →
      splitChars (· == '\n') (stripText 0 (printDeclText ds).toList) =
        ds.map fun d => joinWords (printDeclWords d) := by
    intro ds hne
    rw [hstrip ds]
    have hfilter : splitChars (· == '\n')
          (joinLines (ds.map fun d => joinWords (printDeclWords d))) =
        (splitCharsAll (· == '\n')
          (joinLines (ds.map fun d => joinWords (printDeclWords d)))).filter
          (fun w => !w.isEmpty) := rfl
    rw [hfilter]
    have hmapne : ds.map (fun d => joinWords (printDeclWords d)) ≠ [] := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds => exact List.cons_ne_nil _ _
    rw [splitCharsAll_joinLines hmapne (by
      intro l hl hnl
      simp only [List.mem_map] at hl
      obtain ⟨d, _, rfl⟩ := hl
      rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
      · exact char_ne_of_toNat_ne (by decide) hsp
      · have hwok := wordOk_printDeclWords d hw
        exact (hwok.2 _ hc') (show wordSep '\n' = true from rfl))]
    exact filter_isEmpty_map_printDeclWords ds
  cases ds with
  | nil => rfl
  | cons d ds =>
    simp only [declsOf, headerOf, hsplit (d :: ds) (List.cons_ne_nil _ _)]
    rw [takeWhile_all_true (p := headerLine) (by
      intro l hl
      simp only [List.mem_map] at hl
      obtain ⟨d', _, rfl⟩ := hl
      exact headerLine_joinWords_printDeclWords d')]
    exact filterMap_printDeclWords hds

/-- The declarations a printed declaration text reads are the printed ones. -/
theorem declLines_printDeclText {ds : List DeclLine} (hds : ∀ d ∈ ds, DeclPrintable d) :
    declLines (printDeclText ds) = ds := by
  simp only [declLines, declsOf_printDeclText hds]
  exact filterMap_some_map ds

end Gabbro.Core.Ref
