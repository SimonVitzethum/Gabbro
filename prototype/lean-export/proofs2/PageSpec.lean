import Spec
import self
/-! # The page crate's patterns, in the words of a description

`page` writes a tree with more codes than `print` (`$u $k $i $m $g $o $h
$q`), and its names come from the program tables. This file says what
each code leaves on the page, over the generated program functions
(`text_of`, `bound_name`, `whose`, `head`, `given_face`, `syntax.at`)
taken as they stand: the theorems in `Page.lean`/`PageNode.lean` are
that the page crate writes exactly these texts. Where the program
refuses (a name out of range), the text is `none`.
-/
namespace PageSpec

open Spec

abbrev PNames := Prog.«.scratch-syntax/lean-export/crates/page.page».«Names»
abbrev ProgT := Prog.«.scratch-syntax/lean-export/crates/program.tables».«Program»

/-- The last `many` digits of `x` in base 16. -/
def hexs : Nat → Int → List Int
  | 0, _ => []
  | n + 1, x => hexs n (x / 16) ++ [if x % 16 < 10 then 48 + x % 16 else 87 + x % 16]

/-- What stands between two children for page: as `between`, with `o` for ` | `. -/
def betweenP (code n : Int) : List Int :=
  if code = 59 then newline n else if code = 95 then [32] else if code = 46 then []
  else if code = 120 then [32, 195, 151, 32] else if code = 97 then [32, 226, 134, 146, 32]
  else if code = 111 then [32, 124, 32] else [44, 32]

/-- The letters of a name, with `'` after `below`, `rec`, `mk`. -/
def lettersText (N : PNames) (which : Int) : List Int :=
  let t := Prog.«.scratch-syntax/lean-export/crates/program.program».«text_of» N.«p» which
  t ++ (if ((t = [98, 101, 108, 111, 119]) ∨ (t = [114, 101, 99])) ∨ (t = [109, 107]) then [39] else [])

/-- `«name»`, or `«name'2»` where there were two of this name before; one without a name is `t2'`. -/
def variableText (N : PNames) (k : Int) : Option (List Int) :=
  if k ≥ N.«name».len ∨ k ≥ N.«serial».len then none
  else if N.«name»[k]! = 0 then
    do some (116 :: (← Spec.decimal 10 N.«serial»[k]!) ++ [39])
  else do
    let rest ← (if N.«serial»[k]! ≠ 0 then do some ([39] ++ (← Spec.decimal 10 N.«serial»[k]!)) else some [])
    some ([194, 171] ++ lettersText N N.«name»[k]! ++ rest ++ [194, 187])

/-- `Prog.«crate.module».«` -/
def moduleText (N : PNames) (file : Int) : Option (List Int) :=
  if file ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«FILES» then none
  else some ([80, 114, 111, 103, 46, 194, 171] ++ lettersText N N.«p».«crate_of»[file]! ++ [46] ++
    lettersText N N.«p».«module_of»[file]! ++ [194, 187, 46, 194, 171])

/-- The name of a type that has methods, as `program` names it. -/
def ownerText (N : PNames) (whose : Int) : Option (List Int) :=
  if whose < Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES» then
    some (lettersText N whose)
  else if whose - Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES» ≥
      Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS» then none
  else some (lettersText N N.«p».«name»[(whose - Prog.«.scratch-syntax/lean-export/crates/program.tables».«NAMES»)]!)

/-- One of the names in a bound, with `_` before it, where there is one. -/
def boundSep (N : PNames) (k n : Int) : List Int :=
  let one := Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k n
  if one = 0 then [] else 95 :: lettersText N one

/-- The first `m` separators of a bound, after its first name. -/
def boundUpTo (N : PNames) (k : Int) : Nat → List Int
  | 0 => lettersText N (Prog.«.scratch-syntax/lean-export/crates/program.program».«bound_name» N.«p» k 0)
  | m + 1 => boundUpTo N k m ++ boundSep N k (m + 1 : Int)

/-- The names in the bound of an `implement` for all types of a bound. -/
def boundText (N : PNames) (k : Int) : List Int := boundUpTo N k 7

/-- The token at `k`, its bytes in the program. -/
def tokenText (N : PNames) (k : Int) : Option (List Int) :=
  if k ≥ Prog.«.scratch-syntax/lean-export/crates/syntax.syntax».«TOKENS» then none
  else if N.«p».«part».«start»[k]! > N.«p».«part».«stop»[k]! ∨ N.«p».«part».«stop»[k]! > N.«p».«bytes».len then none
  else some N.«p».«bytes»[(N.«p».«part».«start»[k]!, N.«p».«part».«stop»[k]!)]!

/-- What the `implement` of this number gives. -/
def givenText (N : PNames) (g : Int) : Option (List Int) :=
  if g ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS» then none
  else do
    let m ← moduleText N N.«p».«given_file»[g]!
    some (m ++ [105, 109, 112, 108, 101, 109, 101, 110, 116, 39] ++ (← Spec.decimal 10 g) ++ [194, 187])

/-- A declaration with its module; `writes` for the one of two functions that writes. -/
def itemText (N : PNames) (i : Int) (writes : Bool) : Option (List Int) :=
  if i ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS» then none
  else do
    let m ← moduleText N N.«p».«file»[i]!
    let own ← (if N.«p».«owner»[i]! ≠ 0 ∨ N.«p».«inside»[i]! ≠ 0 then
      do
        let k := N.«p».«inside»[i]!
        let whose := Prog.«.scratch-syntax/lean-export/crates/program.program».«whose» N.«p» i
        let w1 ← (if whose = Prog.«.scratch-syntax/lean-export/crates/words.words».«N_VALUE» ∧ k ≠ 0 then
          some (boundText N k) else ownerText N whose)
        let w2 ← (if k ≠ 0 ∧ Prog.«.scratch-syntax/lean-export/crates/syntax.syntax».«at» N.«p».«part» k =
            Prog.«.scratch-syntax/lean-export/crates/grammar.grammar».«RULE_IMPLEMENT_ITEM» then
          do
            let h ← ownerText N (Prog.«.scratch-syntax/lean-export/crates/program.program».«head» N.«p»
              N.«p».«file»[i]! (Prog.«.scratch-syntax/lean-export/crates/program.program».«given_face» N.«p» k))
            some (w1 ++ [46] ++ h ++ [46])
          else some (w1 ++ [46]))
        some w2
      else some [])
    some (m ++ own ++ lettersText N N.«p».«name»[i]! ++ (if writes then [95, 109, 117, 116] else []) ++ [194, 187])

/-- What the value of a node says, by its code. -/
def valueText (N : PNames) (code x : Int) : Option (List Int) :=
  if code = 118 then some (lettersText N x)                       -- `$v`
  else if code = 117 then variableText N x                        -- `$u`
  else if code = 104 then some (hexs 2 x)                         -- `$h`
  else if code = 113 then some (hexs 8 x)                         -- `$q`
  else if code = 110 then Spec.decimal 10 x                       -- `$n`
  else if code = 107 then tokenText N x                           -- `$k`
  else if code = 103 then givenText N x                           -- `$g`
  else itemText N x (code = 109)                                  -- `$i`, `$m`

abbrev Text := Int → Option (List Int)

/-- A page pattern with the children and the value put in. -/
def fill (N : PNames) (value : Int) (kids : List Text) : List Int → Text
  | [], _ => some []
  | c :: pat, n =>
    if c = 10 then do some (newline n ++ (← fill N value kids pat n))
    else if c ≠ 36 then do some (c :: (← fill N value kids pat n))
    else match pat with
      | [] => none
      | d :: pat =>
        if d = 62 then fill N value kids pat (n + 2)                                               -- `$>`
        else if d = 60 then fill N value kids pat (max 0 (n - 2))                                  -- `$<`
        else if d = 91 then do some (123 :: (← fill N value kids pat n))                           -- `$[`
        else if d = 93 then do some (125 :: (← fill N value kids pat n))                           -- `$]`
        else if ((((((((d = 118 ∨ d = 117) ∨ d = 110) ∨ d = 107) ∨ d = 104) ∨ d = 113) ∨ d = 105) ∨ d = 109) ∨ d = 103) then
          do some ((← valueText N d value) ++ (← fill N value kids pat n))                         -- `$v` and f.
        else if 49 ≤ d ∧ d ≤ 56 then do                                                         -- `$1` to `$8`
          some ((← (← kids[(d - 49).toNat]?) n) ++ (← fill N value kids pat n))
        else if d = 44 ∨ d = 95 ∨ d = 59 ∨ d = 46 ∨ d = 120 ∨ d = 97 ∨ d = 111 then do           -- `$,` and so on
          some ((← all (betweenP d n) n kids) ++ (← fill N value kids pat n))
        else none

mutual
/-- The text of a tree for page: the pattern of its row, filled. -/
def ptext (rows : List (List Int)) (N : PNames) : Tree → Text
  | .node row value kids, n =>
    if row < rows.len then fill N value (ptexts rows N kids) rows[row]! n else none
def ptexts (rows : List (List Int)) (N : PNames) : List Tree → List Text
  | [] => []
  | t :: ts => ptext rows N t :: ptexts rows N ts
end

end PageSpec
