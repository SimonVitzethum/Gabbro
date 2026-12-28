module

public import Core.Staged.Decl.DeviceNames
public import Core.Staged.Decl.PrintText
@[expose] public section
namespace Gabbro.Core.Ref
/-
  Printing declarations: `declWordsOf` writes each declaration as the word list `declOfWords`
  reads (after the `declare` head word, which `printDeclWords` supplies). A declaration is
  printable when its list-shaped parts fit the reader's conditions (`DeclPrintable`): a recovery
  has at least one atom, a random declaration has at least one weight, and a device carries at
  most twelve parameters.
  Staged: this module enters the trusted base with the round trip leg, when a goal leg reads it.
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
  | .opens timing => [if timing then "opentiming".toList else "openfrequency".toList]
  | .random q ws => "random".toList :: numWord q :: ws.map numWord
  | .ends c n p r => ["ends".toList, numWord c, numWord n, numWord p, numWord r]
  | .terminates c => ["terminates".toList, numWord c]
  | .endless c => ["endless".toList, numWord c]
  | .items q => ["items".toList, numWord q]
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
  | .entry c line n => "entry".toList :: numWord c :: numWord line :: if n = 1 then [] else [numWord n]
  | .isolated n => ["isolated".toList, numWord n]
  | .reveal c n => ["reveal".toList, numWord c, numWord n]
  | .channel n p l => ["channel".toList, numWord n, numWord p, numWord l]

/-- The words of a declaration's printed line, with its `declare` head word. -/
def printDeclWords (d : DeclLine) : List (List Char) :=
  "declare".toList :: declWordsOf d

/-- The printed text of a list of declarations. -/
def printDeclText (ds : List DeclLine) : String :=
  String.ofList (joinLines (ds.map fun d => joinWords (printDeclWords d)))

end Gabbro.Core.Ref
