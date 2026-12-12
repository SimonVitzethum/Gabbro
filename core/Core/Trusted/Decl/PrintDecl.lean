module

public import Core.Trusted.Decl.DeviceNames
public import Core.Trusted.Decl.DeclWords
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

theorem foldl_digitsValue {ws : List Char} (hws : ∀ c ∈ ws, c.isDigit) {init : Nat} :
    ws.foldl (fun acc ch => 10 * acc + (ch.toNat - '0'.toNat)) init =
      init * 10 ^ ws.length + digitsValue ws := by
  induction ws generalizing init with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, digitsValue, pow_zero, Nat.mul_one, Nat.add_zero]
  | cons c rest ih =>
    have hc : c.isDigit := hws c List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.isDigit := fun x hx => hws x (List.mem_cons_of_mem _ hx)
    have hpow : ∀ k : Nat, 10 ^ (k + 1) = 10 ^ k * 10 := fun k => rfl
    simp only [List.foldl_cons, digitsValue, List.length_cons, hpow, ih hrest, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]
    ring

theorem natOfChars_numWord (n : Nat) : natOfChars (numWord n) = some n := by
  obtain ⟨hval, hdig⟩ := numWord_digitsValue n
  have hne : (numWord n).isEmpty = false := by
    cases h : numWord n with
    | nil => exact absurd h (numWord_ne_nil n)
    | cons c t => rfl
  have hall : (numWord n).all
      (fun ch => decide ('0'.toNat ≤ ch.toNat ∧ ch.toNat ≤ '9'.toNat)) = true := by
    rw [List.all_eq_true]
    intro c hc
    simp only [decide_eq_true_eq]
    exact Char.isDigit_iff_toNat.mp (hdig c hc)
  simp only [natOfChars, hne, Bool.not_false, hall, Bool.true_and, foldl_digitsValue hdig, hval,
    Nat.zero_mul, Nat.zero_add, ite_true]

theorem map_numWord_natOfChars (l : List Nat) :
    (l.map numWord).map natOfChars = l.map some := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, natOfChars_numWord, ih]

theorem filterMap_natOfChars_map_numWord (l : List Nat) :
    (l.map numWord).filterMap natOfChars = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.filterMap_cons, natOfChars_numWord, ih]

theorem all_isSome_map_some (l : List Nat) : (l.map some).all Option.isSome = true := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.all_cons, Option.isSome_some, ih,
      Bool.true_and]

theorem filterMap_some_map {α : Type} (l : List α) : (l.map some).filterMap id = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.filterMap_cons, id_eq, ih]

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

theorem atomOf_eq (l n : Nat) :
    atomOf "eq".toList (numWord l) (numWord n) = some (.eq l n) := by
  simp only [atomOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq,
    Char.reduceEq, false_and, and_false, ite_true, ite_false]

theorem atomOf_ne (l n : Nat) :
    atomOf "ne".toList (numWord l) (numWord n) = some (.ne l n) := by
  simp only [atomOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq,
    Char.reduceEq, false_and, and_false, ite_true, ite_false]

theorem atomOf_le (l l' : Nat) :
    atomOf "le".toList (numWord l) (numWord l') = some (.le l l') := by
  simp only [atomOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq,
    Char.reduceEq, false_and, and_false, ite_true, ite_false]

theorem atomsOf_printAtoms {atoms : List RecoverAtom} (h : atoms ≠ []) :
    atomsOf (printAtoms atoms) = some atoms := by
  induction atoms with
  | nil => exact absurd rfl h
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases a with
      | eq l n => simp only [printAtoms, atomWords, List.append_nil, atomsOf, atomOf_eq,
          Option.map_some]
      | ne l n => simp only [printAtoms, atomWords, List.append_nil, atomsOf, atomOf_ne,
          Option.map_some]
      | le l l' => simp only [printAtoms, atomWords, List.append_nil, atomsOf, atomOf_le,
          Option.map_some]
    | cons b rest =>
      have hj : printAtoms (a :: b :: rest) =
          atomWords a ++ "or".toList :: printAtoms (b :: rest) := by
        simp only [printAtoms, List.append_nil]
      have ih' := ih (List.cons_ne_nil _ _)
      cases a with
      | eq l n => simp only [hj, atomWords, List.cons_append, List.nil_append, atomsOf, atomOf_eq, Option.map_some, ih',
          beq_iff_eq, eq_self_iff_true, ite_true, ite_false]
      | ne l n => simp only [hj, atomWords, List.cons_append, List.nil_append, atomsOf, atomOf_ne, Option.map_some, ih',
          beq_iff_eq, eq_self_iff_true, ite_true, ite_false]
      | le l l' => simp only [hj, atomWords, List.cons_append, List.nil_append, atomsOf, atomOf_le, Option.map_some, ih',
          beq_iff_eq, eq_self_iff_true, ite_true, ite_false]

/-- The words of a list of triples, each number as its decimal word. -/
def flatten3Word : List (Nat × Nat × Nat) → List (List Char)
  | [] => []
  | (a, b, c) :: ts => numWord a :: numWord b :: numWord c :: flatten3Word ts

/-- A list of triples flattened to its numbers. -/
def flatten3N : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | (a, b, c) :: ts => a :: b :: c :: flatten3N ts

theorem flatten3Word_map_natOfChars (ts : List (Nat × Nat × Nat)) :
    (flatten3Word ts).map natOfChars = (flatten3N ts).map some := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [flatten3Word, flatten3N, List.map_cons, natOfChars_numWord, ih]

theorem flatten3N_length_mod (ts : List (Nat × Nat × Nat)) :
    (flatten3N ts).length % 3 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [flatten3N, List.length_cons]
    rw [show (flatten3N ts).length + 1 + 1 + 1 = (flatten3N ts).length + 3 from rfl,
      Nat.add_mod_right, ih]

theorem triplesOf_flatten3N (ts : List (Nat × Nat × Nat)) :
    triplesOf (flatten3N ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [flatten3N, triplesOf, ih]

/-- The words of a list of session transitions, direction as `0` or `1`. -/
def flatten4Word : List (Nat × Bool × Nat × Nat) → List (List Char)
  | [] => []
  | (a, d, b, c) :: ts => numWord a :: boolWord d :: numWord b :: numWord c :: flatten4Word ts

/-- A list of session transitions flattened to its numbers, direction as `0` or `1`. -/
def flatten4N : List (Nat × Bool × Nat × Nat) → List Nat
  | [] => []
  | (a, d, b, c) :: ts => a :: (if d then 1 else 0) :: b :: c :: flatten4N ts

theorem flatten4Word_map_natOfChars (ts : List (Nat × Bool × Nat × Nat)) :
    (flatten4Word ts).map natOfChars = (flatten4N ts).map some := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, d, b, c⟩ := t
    simp only [flatten4Word, flatten4N, List.map_cons, natOfChars_numWord, ih, boolWord]

theorem flatten4N_length_mod (ts : List (Nat × Bool × Nat × Nat)) :
    (flatten4N ts).length % 4 = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, d, b, c⟩ := t
    simp only [flatten4N, List.length_cons]
    rw [show (flatten4N ts).length + 1 + 1 + 1 + 1 = (flatten4N ts).length + 4 from rfl,
      Nat.add_mod_right, ih]

theorem quadsOf_flatten4N (ts : List (Nat × Bool × Nat × Nat)) :
    quadsOf (flatten4N ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, d, b, c⟩ := t
    cases d <;> simp only [flatten4N, quadsOf, ih, Bool.false_eq_true, eq_self_iff_true, ite_false,
      ite_true, show ((1 : Nat) == 1) = true from rfl, show ((0 : Nat) == 1) = false from rfl]

theorem dirsOk_flatten4N (ts : List (Nat × Bool × Nat × Nat)) :
    dirsOk (flatten4N ts) = true := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, d, b, c⟩ := t
    cases d <;> simp only [flatten4N, dirsOk, ih, Bool.false_eq_true, eq_self_iff_true, ite_false,
      ite_true, show decide ((1 : Nat) ≤ 1) = true from rfl,
      show decide ((0 : Nat) ≤ 1) = true from rfl, Bool.true_and]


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


theorem wordOk_map_numWord {l : List Nat} {w : List Char} (hw : w ∈ l.map numWord) :
    WordOk w := by
  simp only [List.mem_map] at hw
  obtain ⟨n, _, rfl⟩ := hw
  exact wordOk_numWord n

theorem wordOk_boolWord (b : Bool) : WordOk (boolWord b) :=
  wordOk_numWord _

theorem wordOk_atomWords (a : RecoverAtom) {w : List Char} (hw : w ∈ atomWords a) :
    WordOk w := by
  cases a <;> simp only [atomWords, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
    rcases hw with rfl | rfl | rfl
  · exact wordOk_eq_word
  · exact wordOk_numWord _
  · exact wordOk_numWord _
  · exact wordOk_ne_word
  · exact wordOk_numWord _
  · exact wordOk_numWord _
  · exact wordOk_le_word
  · exact wordOk_numWord _
  · exact wordOk_numWord _

theorem wordOk_printAtoms {atoms : List RecoverAtom} {w : List Char}
    (hw : w ∈ printAtoms atoms) : WordOk w := by
  induction atoms generalizing w with
  | nil => simp only [printAtoms, List.not_mem_nil] at hw
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [printAtoms, List.append_nil] at hw
      exact wordOk_atomWords a hw
    | cons b rest =>
      have hj : printAtoms (a :: b :: rest) =
          atomWords a ++ "or".toList :: printAtoms (b :: rest) := by
        simp only [printAtoms, List.append_nil]
      rw [hj] at hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | hw
      · exact wordOk_atomWords a hw
      · exact wordOk_or_word
      · exact ih hw

theorem wordOk_flatten3Word {ts : List (Nat × Nat × Nat)} {w : List Char}
    (hw : w ∈ flatten3Word ts) : WordOk w := by
  induction ts generalizing w with
  | nil => simp only [flatten3Word, List.not_mem_nil] at hw
  | cons t ts ih =>
    obtain ⟨a, b, c⟩ := t
    simp only [flatten3Word, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact ih hw

theorem wordOk_flatten4Word {ts : List (Nat × Bool × Nat × Nat)} {w : List Char}
    (hw : w ∈ flatten4Word ts) : WordOk w := by
  induction ts generalizing w with
  | nil => simp only [flatten4Word, List.not_mem_nil] at hw
  | cons t ts ih =>
    obtain ⟨a, d, b, c⟩ := t
    simp only [flatten4Word, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | hw
    · exact wordOk_numWord _
    · exact wordOk_boolWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact ih hw

end Gabbro.Core.Ref
