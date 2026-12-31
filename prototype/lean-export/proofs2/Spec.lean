import Base
/-!
# Trees, how they lie in the words, and which text they stand for

The specification of `proofs/Spec.lean` for the old translator, unchanged
but over the `Base` of the new one: a reader of the text-equals-tree
theorem (`Node.lean`) needs this file and nothing of the program.
-/
namespace Spec

/-- A row of the table of patterns, a value, and the children. -/
inductive Tree where
  | node (row value : Int) (kids : List Tree)

mutual
/-- A tree in the words: its row, its value, how many words its children take, and these. -/
def Tree.words : Tree → List Int
  | .node row value kids => row :: value :: (forest kids).len :: forest kids
/-- Trees one behind the other. -/
def forest : List Tree → List Int
  | [] => []
  | t :: ts => t.words ++ forest ts
end

/-- A new line and `n` blanks. -/
def newline (n : Int) : List Int := 10 :: List.replicate n.toNat 32

/-- What stands between two children: `;` a new line, `_` a blank, `.` nothing, `x` ` × `, `a` ` → `, `,` a comma and
a blank. -/
def between (code n : Int) : List Int :=
  if code = 59 then newline n else if code = 95 then [32] else if code = 46 then []
  else if code = 120 then [32, 195, 151, 32] else if code = 97 then [32, 226, 134, 146, 32] else [44, 32]

/-- Texts that depend on how far in their lines stand; `none` where there is no text. -/
abbrev Text := Int → Option (List Int)

/-- All of them, with `sep` between two. -/
def all (sep : List Int) (n : Int) : List Text → Option (List Int)
  | [] => some []
  | [t] => t n
  | t :: ts => do some ((← t n) ++ sep ++ (← all sep n ts))

/-- The names: name `k` is `bytes[start[k] ..< stop[k]]`. -/
structure Names where
  start : List Int
  stop : List Int
  bytes : List Int

def Names.name (N : Names) (k : Int) : Option (List Int) :=
  if k < N.start.len ∧ k < N.stop.len ∧ N.stop[k]! ≤ N.bytes.len then some N.bytes[(N.start[k]!, N.stop[k]!)]! else none

/-- `».«` for each dot: the parts of a name, each between its own signs. -/
def parted (s : List Int) : List Int := s.flatMap fun c => if c = 46 then [194, 187, 46, 194, 171] else [c]

/-- A number in decimal digits, with at most `d` of them. -/
def decimal : Nat → Int → Option (List Int)
  | 0, _ => none
  | d + 1, n => if n < 10 then some [48 + n % 10] else do some ((← decimal d (n / 10)) ++ [48 + n % 10])

/-- A pattern with the children and the value put in. The letters are bytes: 10 is the end of a line, 36 is `$`. -/
def fill (N : Names) (value : Int) (kids : List Text) : List Int → Text
  | [], _ => some []
  | c :: p, n =>
    if c = 10 then do some (newline n ++ (← fill N value kids p n))
    else if c ≠ 36 then do some (c :: (← fill N value kids p n))
    else match p with
      | [] => none
      | d :: p =>
        if d = 62 then fill N value kids p (n + 2)                                               -- `$>`
        else if d = 60 then fill N value kids p (max 0 (n - 2))                                  -- `$<`
        else if d = 91 then do some (123 :: (← fill N value kids p n))                           -- `$[`
        else if d = 93 then do some (125 :: (← fill N value kids p n))                           -- `$]`
        else if d = 118 then do some ((← N.name value) ++ (← fill N value kids p n))             -- `$v`
        else if d = 113 then do some (parted (← N.name value) ++ (← fill N value kids p n))      -- `$q`
        else if d = 110 then do some ((← decimal 10 value) ++ (← fill N value kids p n))         -- `$n`
        else if 49 ≤ d ∧ d ≤ 56 then do                                                         -- `$1` to `$8`
          some ((← (← kids[(d - 49).toNat]?) n) ++ (← fill N value kids p n))
        else if d = 44 ∨ d = 95 ∨ d = 59 ∨ d = 46 ∨ d = 120 ∨ d = 97 then do                     -- `$,` and so on
          some ((← all (between d n) n kids) ++ (← fill N value kids p n))
        else none

mutual
/-- The text of a tree: the pattern of its row, filled. -/
def Tree.text (rows : List (List Int)) (N : Names) : Tree → Text
  | .node row value kids, n => if row < rows.len then fill N value (texts rows N kids) rows[row]! n else none
def texts (rows : List (List Int)) (N : Names) : List Tree → List Text
  | [] => []
  | t :: ts => t.text rows N :: texts rows N ts
end

end Spec
