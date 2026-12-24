module

public import Core.Lang.M0a.Parse.Program

/-
  The tokens a program is written with, and what a program needs to be written: its names are names of the language,
  its numbers are words, and its expressions carry the parentheses their operators ask for.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

/-- The word of a type. -/
def Ty.word : Ty → Name
  | .u64 => "u64".toList
  | .usize => "usize".toList

/-- The mark of an operator. -/
def Op.sign : Op → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .addW => "+%" | .subW => "-%" | .mulW => "*%"

/-- The operator is one of the class `times`. -/
def Op.times : Op → Bool
  | .mul | .div | .mod | .mulW => true
  | .add | .sub | .addW | .subW => false

/-- The mark of a comparison. -/
def CmpOp.sign : CmpOp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- The tokens of a number. -/
def Num.toks : Num → List Tok
  | .lit n => [.int n]
  | .var x => [.ident x]
  | .len a => [.ident a, .mark ".", .ident "len".toList]
  | .paren e => .mark "(" :: (e.toks ++ [.mark ")"])
  | .cast e t => e.toks ++ [.key "as", .ident t.word]
  | .bin o a b => a.toks ++ .mark o.sign :: b.toks

/-- The number as written. -/
def Num.raw : Num → Raw
  | .lit n => .int n
  | .var x => .name x
  | .len a => .field (.name a) "len".toList
  | .paren e => .paren e.raw
  | .cast e t => .cast e.raw (.mk t.word [])
  | .bin o a b => .bin o a.raw b.raw

/-- How weakly the parts of a number hold together. -/
def Num.level : Num → Nat
  | .lit _ | .var _ | .len _ | .paren _ => 0
  | .cast _ _ => 1
  | .bin o _ _ => if o.times then 2 else 3

/-- A name of the language: a letter, then letters, digits and `_`, and no reserved word. -/
def NameOk (x : Name) : Prop :=
  ∃ c r, x = c :: r ∧ isLetter c = true ∧ r.all isNamePart = true ∧ reserved.contains (String.ofList x) = false

/-- The number can be written without further parentheses. -/
def Num.Fits : Num → Prop
  | .lit n => n < wordBound
  | .var x | .len x => NameOk x
  | .paren e => e.Fits
  | .cast e _ => e.Fits ∧ e.level = 0
  | .bin o a b => a.Fits ∧ b.Fits ∧ (if o.times then a.level ≤ 2 ∧ b.level ≤ 1 else b.level ≤ 2)

/-- The tokens of a comparison. -/
def Cmp.toks (c : Cmp) : List Tok := c.a.toks ++ .mark c.op.sign :: c.b.toks

/-- The comparison as written. -/
def Cmp.raw (c : Cmp) : Raw := .cmp c.op c.a.raw c.b.raw

/-- The comparison can be written. -/
def Cmp.Fits (c : Cmp) : Prop := c.a.Fits ∧ c.b.Fits

/-- The tokens of the comparisons after the first. -/
def moreToks (cs : List Cmp) : List Tok := cs.flatMap fun c => .mark "&&" :: c.toks

/-- The tokens of a condition. -/
def Cond.toks (c : Cond) : List Tok := c.first.toks ++ moreToks c.more

/-- The condition as written. -/
def Cond.raw (c : Cond) : Raw := c.more.foldl (fun r d => .conj r d.raw) c.first.raw

/-- The condition can be written. -/
def Cond.Fits (c : Cond) : Prop := c.first.Fits ∧ ∀ d ∈ c.more, d.Fits

/-- The tokens of the start of a `let` up to `=`. -/
def letToks (x : Name) (mu : Bool) (t : Option Ty) : List Tok :=
  .key "let" :: ((if mu then [.key "mut"] else []) ++ .ident x ::
    ((match t with | some t => [.mark ":", .ident t.word] | none => []) ++ [.mark "="]))

/-- The tokens of the call `x.f(e)`. -/
def callToks (x f : Name) (e : List Tok) : List Tok := .ident x :: .mark "." :: .ident f :: .mark
    "(" :: (e ++ [.mark ")"])

/-- The tokens of the invariants of a loop. -/
def invToks (is : List Cond) : List Tok := is.flatMap fun i => .key "invariant" :: i.toks

/-- The tokens of the statements of a block with the `}` after them. A statement of a thin form is not written yet
    (`Body.Fits`). -/
def Body.toks : Body → List Tok
  | .done => [.mark "}"]
  | .ret => [.key "return", .mark ";", .mark "}"]
  | .letNum x mu t e k => letToks x mu t ++ (e.toks ++ .mark ";" :: k.toks)
  | .setNum x e k => .ident x :: .mark "=" :: (e.toks ++ .mark ";" :: k.toks)
  | .letLoad x mu a e k => letToks x mu none ++ .ident a :: .mark "[" :: (e.toks ++ .mark "]" :: .mark ";" :: k.toks)
  | .setLoad x a e k => .ident x :: .mark "=" :: .ident a :: .mark "[" :: (e.toks ++ .mark "]" :: .mark ";" :: k.toks)
  | .store a e v k => .ident a :: .mark "[" :: (e.toks ++ .mark "]" :: .mark "=" :: (v.toks ++ .mark ";" :: k.toks))
  | .alloc a mu e h k => letToks a mu none ++ .ident memoryWord :: .mark "." :: .ident "allocate_slice".toList ::
      .mark "::" :: .mark "[" :: .ident "u64".toList :: .mark "]" :: .mark "(" :: (e.toks ++ .mark ")" ::
      .key "else" :: .mark "{" :: (h.toks ++ k.toks))
  | .free a k => .ident a :: .mark "." :: .ident "free".toList :: .mark "(" :: .mark ")" :: .mark ";" :: k.toks
  | .send c e k => callToks c "send".toList e.toks ++ .mark ";" :: k.toks
  | .ask x q e k => letToks x false none ++ (callToks q "ask".toList e.toks ++ .mark ";" :: k.toks)
  | .poll x mu p n h k => letToks x mu none ++ (callToks p "poll".toList [.int n] ++ .key "else" :: .mark "{" ::
      (h.toks ++ k.toks))
  | .ite c t k => .key "if" :: (c.toks ++ .mark "{" :: (t.toks ++ k.toks))
  | .alt c t e k => .key "if" :: (c.toks ++ .mark "{" :: (t.toks ++ .key "else" :: .mark "{" :: (e.toks ++ k.toks)))
  | .loop c is m b k => .key "while" :: (c.toks ++ (invToks is ++ .key "decreases" :: (m.toks ++ .mark "{" ::
      (b.toks ++ k.toks))))
  | .assert c k => .key "assert" :: (c.toks ++ .mark ";" :: k.toks)
  | .more .. => [.mark "}"]

/-- The statements can be written. -/
def Body.Fits : Body → Prop
  | .done | .ret => True
  | .letNum x _ _ e k | .setNum x e k => NameOk x ∧ e.Fits ∧ k.Fits
  | .letLoad x _ a e k | .setLoad x a e k | .ask x a e k => NameOk x ∧ NameOk a ∧ e.Fits ∧ k.Fits
  | .store a e v k => NameOk a ∧ e.Fits ∧ v.Fits ∧ k.Fits
  | .alloc a _ e h k => NameOk a ∧ e.Fits ∧ h.Fits ∧ k.Fits
  | .free a k => NameOk a ∧ k.Fits
  | .send c e k => NameOk c ∧ e.Fits ∧ k.Fits
  | .poll x _ p n h k => NameOk x ∧ NameOk p ∧ n < wordBound ∧ h.Fits ∧ k.Fits
  | .ite c t k => c.Fits ∧ t.Fits ∧ k.Fits
  | .alt c t e k => c.Fits ∧ t.Fits ∧ e.Fits ∧ k.Fits
  | .loop c is m b k => c.Fits ∧ (∀ i ∈ is, i.Fits) ∧ m.Fits ∧ b.Fits ∧ k.Fits
  | .assert c k => c.Fits ∧ k.Fits
  | .more .. => False

/-- `(level: .public` -/
def publicToks : List Tok := [.mark "(", .ident "level".toList, .mark ":", .mark ".", .ident "public".toList]

def domainToks (d : Name × Nat) : List Tok := .key "declare" :: .ident d.1 :: .mark ":" :: .ident "domain".toList ::
  (publicToks ++ [.mark ",", .ident memoryWord, .mark ":", .int d.2, .mark ")", .mark ";"])

def partyToks (p : Name) : List Tok := .key "declare" :: .ident p :: .mark ":" :: .ident "party".toList ::
  (publicToks ++ [.mark ")", .mark ";"])

def linkToks (l : Link) : List Tok := .key "declare" :: .ident l.name :: .mark ":" ::
  ((if l.isQuestion then [.ident "question".toList, .mark "[", .ident "u64".toList, .mark ",", .ident "u64".toList]
    else [.ident "channel".toList, .mark "[", .ident "u64".toList]) ++
    [.mark "]", .key "to", .ident l.party, .mark ";"])

/-- The tokens of a program. -/
def Prog.toks (p : Prog) : List Tok :=
  (if p.usesMemory then [.key "use", .ident "std".toList, .mark ".", .ident memoryWord, .mark ";"] else []) ++
  (p.domains.flatMap domainToks ++ (p.parties.flatMap partyToks ++ (p.links.flatMap linkToks ++
  (.key "fn" :: .ident p.entry :: .mark "(" :: .mark ")" :: .key "on" :: .ident "start".toList :: .mark "(" ::
    .ident "domain".toList :: .mark ":" :: .ident p.home :: .mark ")" :: .mark "{" :: p.body.toks))))

/-- The program can be written. -/
structure Prog.Fits (p : Prog) : Prop where
  domains : ∀ d ∈ p.domains, NameOk d.1 ∧ d.2 < wordBound
  parties : ∀ x ∈ p.parties, NameOk x
  links : ∀ l ∈ p.links, NameOk l.name ∧ NameOk l.party
  entry : NameOk p.entry
  home : NameOk p.home
  body : p.body.Fits
  items : p.items = []

end Gabbro.Core.Lang.M0a
