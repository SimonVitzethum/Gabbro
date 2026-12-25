module

public import Core.Lang.M0a.Proofs.Image.Cast.Alike

/-
  A program of several contexts as the images of its contexts (`Cast`): where each begins, where its private memory
  lies, and what context 0 knows of the others. And what holds of the thread of a context at every place of a run
  (`Cast.On`): it is on the way to a line of its tree, it owns its private memory and its rooms, and the thread of
  context 0 also owns, untouched, the private memory of each context it has not started yet. With the locks: the words
  each has (`Latch`), what the lines need of them (`Cast.Latched`), and how a thread stands at each lock (`Cast.KeyAt`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Safe Sites Sight InWord mask)

/-- The words the locks of a program use: the tail of lock `l` and the node that is free when it is opened; and for each
    context `c` whose lines take it the two words of the templates, and the node it begins with; and the place of what
    the lock guards. -/
inductive Latch where
  | tail (l : Nat)
  | free (l : Nat)
  | node (c l : Nat)
  | before (c l : Nat)
  | first (c l : Nat)
  | cell (l : Nat)

/-- The context that has the word when it begins. -/
def Latch.whose : Latch → Option Nat
  | .tail _ | .free _ | .cell _ => none
  | .node c _ | .before c _ | .first c _ => some c

/-- The images of the contexts `mem`: the plan of the registers and the memory of each, its tree, where it begins, the
    word of context 0 for the number of its thread, what its lines know of the others, and the first word behind all
    private memory; the locks context 0 opens, those the lines of each context take, where their words lie, and the
    locks whose places each context is given. -/
structure Cast where
  img : Nat → Img
  plan : ∀ c, Plan (img c)
  memory : Nat → Nat
  tree : Nat → KCode
  mem : Nat → Prop
  entry : Nat → Nat
  kid : Nat → Nat
  yard : Nat → Yard
  top : Nat
  locks : List Nat
  takes : Nat → List Nat
  latch : Latch → Nat
  gifts : Nat → List Nat

/-- The registers context `c` begins with: it was given the places of the locks `gifts c`. -/
abbrev Cast.regs (Z : Cast) (c : Nat) : Regs := .begin (Z.gifts c)

/-- The private memory of context `d`. -/
def Cast.Lands (Z : Cast) (d b : Nat) : Prop :=
  8 * (Z.img d).base ≤ b ∧ b < 8 * ((Z.img d).base + (Z.img d).own)

/-- The program has the word `x` of its locks. -/
def Cast.Has (Z : Cast) : Latch → Prop
  | .tail l | .free l | .cell l => l ∈ Z.locks
  | .node c l | .before c l | .first c l => Z.mem c ∧ l ∈ Z.takes c

/-- What context `d` has when it begins: its private memory, and the words of its locks. -/
def Cast.Grants (Z : Cast) (d b : Nat) : Prop :=
  Z.Lands d b ∨ ∃ x, x.whose = some d ∧ Z.Has x ∧ InWord (Z.latch x) b

/-- What context 0 keeps for context `d`: the word for the number of its thread, and what it has when it begins. -/
def Cast.Sheds (Z : Cast) (d b : Nat) : Prop := InWord (Z.kid d) b ∨ Z.Grants d b

/-- Register `x` of the text names the context `e`, and the lines of context 0 know where it is. -/
structure Cast.Named (Z : Cast) (e x : Nat) : Prop where
  mem : Z.mem e
  other : e ≠ 0
  ctx : (Z.yard 0).ctx x = e
  entry : (Z.yard 0).entry x = Z.entry e
  stack : (Z.yard 0).stack x = 8 * (Z.img e).base
  kid : (Z.yard 0).base + (Z.yard 0).kid x = Z.kid e
  few : (Z.yard 0).kid x < 2 ^ 28

/-- The way of the lines of context `c`. -/
abbrev Cast.Way (Z : Cast) (c : Nat) (u : Mid) (d : Due) (p : Pt) : Prop :=
  Leads (Z.img c) (Late (Z.img c) (Rel (Z.plan c) (Z.memory c))) u d p

/-- What the thread of context `c` does before its first instructions: that of context 0 opens the locks, and each keeps
    the addresses of the nodes it begins with, which it finds from its private memory. -/
def Cast.opens (Z : Cast) (c : Nat) : SCode :=
  if c = 0 then opensI (Z.yard 0) (fun l => Z.latch (.free l)) Z.locks else []
def Cast.finds (Z : Cast) (c : Nat) : S.SInstr :=
  if c = 0 then .movRI .rbp (8 * (Z.yard 0).base) else .movRR .rbp .rsp
def Cast.homes (Z : Cast) (c : Nat) : SCode := homesI (Z.finds c) (Z.yard c) (Z.takes c)

/-- What the locks of a program need: their words lie apart from everything else, the sites are the tails, the nodes and
    the places, the templates know them, and the lines take each lock in the order of the ranks, give back only what
    they hold, and hold none at their end. Lock 0, the gate, has no place the lines name. -/
structure Cast.Latched (Z : Cast) (W : Sites) : Prop where
  once : Z.locks.Nodup
  opens : ∀ c, Z.mem c → ∀ l ∈ Z.takes c, l ∈ Z.locks
  under : ∀ x, Z.Has x → ownWord ≤ Z.latch x ∧ Z.latch x < Z.top ∧ 8 * Z.latch x < 2 ^ 64
  lands : ∀ x, Z.Has x → ∀ c, Z.mem c → Z.latch x < (Z.img c).base ∨ (Z.img c).base + (Z.img c).own ≤ Z.latch x
  kid : ∀ x, Z.Has x → ∀ d, Z.mem d → d ≠ 0 → Z.latch x ≠ Z.kid d
  single : ∀ x y, Z.Has x → Z.Has y → Z.latch x = Z.latch y → x = y
  tail : ∀ l ∈ Z.locks, W.tail l = Z.latch (.tail l) ∧ (Z.yard 0).tail l = W.tail l
  nodes : ∀ l ∈ Z.locks, ∀ m, W.node l m ↔
    m = Z.latch (.free l) ∨ ∃ c, Z.Has (.first c l) ∧ m = Z.latch (.first c l)
  base : ∀ c, Z.mem c → ∀ l ∈ Z.takes c, (Z.yard c).base = (Z.img c).base ∧ (Z.yard c).tail l = W.tail l
  node : ∀ c, Z.mem c → ∀ l ∈ Z.takes c, (Z.yard c).node l < 2 ^ 28 ∧ (Z.yard c).word ((Z.yard c).node l) =
    Z.latch (.node c l)
  before : ∀ c, Z.mem c → ∀ l ∈ Z.takes c, (Z.yard c).before l < 2 ^ 28 ∧ (Z.yard c).word ((Z.yard c).before l) =
    Z.latch (.before c l)
  first : ∀ c, Z.mem c → ∀ l ∈ Z.takes c, (Z.yard c).word ((Z.yard c).first l) = Z.latch (.first c l)
  keeps : ∀ l b, W.keeps l b ↔ l ∈ Z.locks ∧ InWord (Z.latch (.cell l)) b
  cells : ∀ c, Z.mem c → ∀ a x, (Z.img c).cell a = some x → a ∈ Z.locks ∧ x = Z.latch (.cell a)
  named : ∀ c, Z.mem c → ∀ l ∈ Z.takes c, l ≠ 0 → (Z.img c).cell l ≠ none
  locks : ∀ c, Z.mem c → ∀ {t l r on S}, Spot (Z.regs c) (Z.tree c) t (.more (.lock l r) on) S →
    l ∈ Z.takes c ∧ r = W.rank l ∧ S.mine l = none ∧ (∀ k n, S.mine k = some n → n < r) ∧ (l = 0 → S.key l = false)
  unlocks : ∀ c, Z.mem c → ∀ {t l on S}, Spot (Z.regs c) (Z.tree c) t (.more (.unlock l) on) S →
    S.mine l ≠ none ∧ (∃ w, S.Leaves l w) ∧ (l = 0 → S.key l = false)
  stops : ∀ c, Z.mem c → ∀ {t S}, Spot (Z.regs c) (Z.tree c) t .stop S → ∀ l ∈ Z.locks, S.mine l = none

/-- What the images need of each other, of the image of the whole, and of the host. -/
structure Cast.Ok (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (W : Sites) : Prop where
  host : Hosted img os hw
  main : Z.mem 0
  code : ∀ c, Z.mem c → ∀ l x, (Z.img c).code l = some x → img.code l = some x.1 ∧ img.ann l = x.2
  top : ∀ c, Z.mem c → (Z.img c).top = Z.top
  yard : ∀ c, Z.mem c → (Z.img c).yard = some (Z.yard c)
  base : (Z.yard 0).base = (Z.img 0).base
  low : ∀ c, Z.mem c → (Z.img c).base + 2 ^ 28 ≤ 2 ^ 61 ∧ (Z.img c).own ≤ 2 ^ 28
  under : ∀ c, Z.mem c → ownWord ≤ (Z.img c).base ∧ (Z.img c).base + (Z.img c).own ≤ Z.top
  some_ : ownWord < Z.top
  loaded : ∃ n, 8 * Z.top ≤ 8 * ownWord + n ∧ (8 * ownWord, n) ∈ os.loaded
  apart : ∀ c d, Z.mem c → Z.mem d → c ≠ d → (Z.img c).base + (Z.img c).own ≤ (Z.img d).base ∨
    (Z.img d).base + (Z.img d).own ≤ (Z.img c).base
  behind : ∀ d, Z.mem d → d ≠ 0 → (Z.img 0).base + (Z.img 0).own ≤ Z.kid d ∧ Z.kid d < Z.top ∧
    (Z.img 0).base + (Z.img 0).own ≤ (Z.img d).base
  kid : ∀ d e, Z.mem d → d ≠ 0 → Z.mem e → e ≠ 0 → Z.kid d < (Z.img e).base ∧ (Z.kid d = Z.kid e → d = e)
  context : ∀ d, Z.mem d → d ≠ 0 → img.decl.ctxOf (Z.entry d, 0) = some d
  short : ∀ d, Z.mem d → Z.entry d < 2 ^ 64
  spawns : ∀ c, Z.mem c → ∀ {t s x d on S}, Spot (Z.regs c) (Z.tree c) t (.more (.spawn s x d) on) S →
    c = 0 ∧ S.num x ∉ startsOf t ∧ Z.Named (S.num x) x
  joins : ∀ c, Z.mem c → ∀ {t x on S}, Spot (Z.regs c) (Z.tree c) t (.more (.join x) on) S →
    c = 0 ∧ S.num x ∈ startsOf t ∧ Z.Named (S.num x) x
  latched : Z.Latched W
  opens : S.Ledger.Holds img (Z.entry 0) (Z.opens 0)
  homes : ∀ c, Z.mem c → S.Ledger.Holds img (Z.entry c + (Z.opens c).length) (Z.homes c)
  begins : ∀ c, Z.mem c → ∀ p : Pt, p.rip = Z.entry c + (Z.opens c).length + (Z.homes c).length →
    (c ≠ 0 → p.reg .rsp = 8 * (Z.img c).base) →
    (∀ b, Z.Lands c b → p.view b = 0) → p.mapped = os.loaded → ∃ d, (∀ b n, d ≠ .gone b n) ∧
      Z.Way c (Mid.first (Z.tree c) (Z.regs c)) d p

/-- The rooms whose bytes the program still has. -/
def Due.rooms : Due → List (Nat × Nat) → List (Nat × Nat)
  | .gone b n, L => (b, n) :: L
  | _, L => L

/-- The ranges `r` the thread got from the host, and the rooms `L` among them. -/
structure Rooms (top : Nat) (loaded : List (Nat × Nat)) (own : Nat → Prop) (L r : List (Nat × Nat)) : Prop where
  high : ∀ q ∈ r, 8 * top ≤ q.1
  some_ : ∀ q ∈ r, 0 < q.2
  own : ∀ q ∈ r, ∀ b, q.1 ≤ b → b < q.1 + q.2 → own b
  apart : r.Pairwise Off
  fresh : ∀ q ∈ r, q ∉ loaded
  mem : ∀ c ∈ L, (8 * c.1, 8 * c.2) ∈ r
  off : L.Pairwise Off

/-- The thread that sees `σ` is `p` for the lines of context `c`, and has the rooms `L`. -/
structure Cast.Tends (Z : Cast) (os : S.Os) (c : Nat) (L : List (Nat × Nat)) (p : Pt) (σ : Sight) : Prop where
  buf : σ.t.buf = []
  rip : σ.t.rip = p.rip
  reg : σ.t.reg = p.reg
  flags : σ.t.flags = p.flags
  small : ∀ g, p.reg g < 2 ^ 64
  val : ∀ b, σ.own b → σ.val b = p.view b
  own : ∀ b, Z.Lands c b → σ.own b
  rooms : ∃ r, p.mapped = r ++ os.loaded ∧ Rooms Z.top os.loaded σ.own L r
  due : ∀ own val, σ.deal.due own val

/-- What the thread of context 0, which started the contexts `J`, keeps of the others. -/
structure Cast.Kids (Z : Cast) (J : List Nat) (σ : Sight) : Prop where
  own : ∀ d, Z.mem d → d ≠ 0 → ∀ b, InWord (Z.kid d) b → σ.own b
  fresh : ∀ d, Z.mem d → d ≠ 0 → d ∉ J → ∀ b, Z.Grants d b → σ.own b ∧ σ.val b = 0
  runs : ∀ d ∈ J, Z.mem d ∧ d ≠ 0 ∧ S.wordOf σ.val (Z.kid d) < 2 ^ 64 - 1 ∧
    ∃ K, σ.deal.kids (S.wordOf σ.val (Z.kid d)) = some K ∧ K.entry = (Z.entry d, 0)

/-- How the thread of context `c` stands at lock `l`, which its lines hold with the rank `h` or do not hold:
    it is out of the queue with a node of its own, or it holds the lock, owns the place, and its words name its node
    and the one before. -/
structure Cast.KeyAt (Z : Cast) (W : Sites) (c l : Nat) (h : Option Nat) (σ : Sight) : Prop where
  own : l ∈ Z.takes c → ∀ b, InWord (Z.latch (.node c l)) b ∨ InWord (Z.latch (.before c l)) b → σ.own b
  free : l ∈ Z.takes c → h = none → ∃ m, W.node l m ∧ (∀ b, InWord m b → σ.own b) ∧
    S.wordOf σ.val (Z.latch (.node c l)) = 8 * m
  held : ∀ r, h = some r → l ∈ Z.takes c ∧ r = W.rank l ∧ ∃ m n, σ.stand l = .holds m n ∧ W.node l m ∧ W.node l n ∧
    S.wordOf σ.val (Z.latch (.node c l)) = 8 * m ∧ S.wordOf σ.val (Z.latch (.before c l)) = 8 * n
  place : h ≠ none → ∀ b, W.keeps l b → σ.own b
  out : h = none → σ.stand l = .out ∨ l ∉ Z.locks ∧ ∃ f, σ.stand l = .fresh f

/-- What the thread of context `c`, whose lines hold the locks `H`, has beside what its lines use. No node of context 0
    is one that it keeps for a context it has not started. -/
structure Cast.Keeps (Z : Cast) (W : Sites) (c : Nat) (J : List Nat) (H : Nat → Option Nat) (σ : Sight) : Prop where
  kids : c = 0 → Z.Kids J σ
  keys : ∀ l, Z.KeyAt W c l (H l) σ
  apart : c = 0 → ∀ l ∈ Z.takes 0, H l = none → ∀ d, Z.Has (.first d l) → d ≠ 0 → d ∉ J →
    S.wordOf σ.val (Z.latch (.node 0 l)) ≠ 8 * Z.latch (.first d l)

/-- The lines before `u` started the contexts `J`, and those from `u` on are lines of the tree of context `c`. -/
def Cast.Knows (Z : Cast) (c : Nat) (J : List Nat) (u : Mid) : Prop :=
  u.over = false → ∃ t, startsOf t = J ∧ Obeys (Spot (Z.regs c) (Z.tree c)) u.rest t u.regs u.now

/-- The thread that sees `σ` is that of context `c`, on the way of its lines. -/
structure Cast.On (Z : Cast) (W : Sites) (os : S.Os) (c : Nat) (J : List Nat) (u : Mid) (d : Due) (p : Pt)
    (σ : Sight) : Prop where
  mem : Z.mem c
  tends : Z.Tends os c (d.rooms u.rooms) p σ
  keeps : Z.Keeps W c J u.regs.mine σ
  knows : Z.Knows c J u
  way : Z.Way c u d p

/-- A place of the program. -/
def Cast.At (Z : Cast) (W : Sites) (os : S.Os) (_ : Nat) (σ : Sight) : Prop := ∃ c J u d p, Z.On W os c J u d p σ

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c d e b : Nat} {J : List Nat}
  {L L' r : List (Nat × Nat)} {p q : Pt} {σ σ' : Sight} {u v : Mid} {own own' : Nat → Prop}
  {I : Img}

/-- A word that is not one of the private memory of a context has none of its bytes. -/
theorem word_lands {w : Nat} (h : w < (Z.img c).base ∨ (Z.img c).base + (Z.img c).own ≤ w) (hb : InWord w b) :
    ¬ Z.Lands c b := fun h1 => h.elim
  (fun h => Nat.not_lt_of_le h1.1 (Nat.lt_of_lt_of_le hb.2 (Nat.mul_le_mul_left 8 h : 8 * (w + 1) ≤ _)))
  fun h => Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h) hb.1) h1.2

theorem word_range {w m n : Nat} (h : m ≤ w ∧ w < n) (hb : InWord w b) : 8 * m ≤ b ∧ b < 8 * n :=
  ⟨Nat.le_trans (Nat.mul_le_mul_left 8 h.1) hb.1, Nat.lt_of_lt_of_le hb.2 (Nat.mul_le_mul_left 8 h.2 : 8 * (w + 1) ≤ _)⟩

/-- A byte that is the program's from its start on, and that no line of context `c` touches. -/
def Cast.Still (Z : Cast) (c b : Nat) : Prop := 8 * ownWord ≤ b ∧ b < 8 * Z.top ∧ ¬ Z.Lands c b

/-- A byte no line of context `c` touches: it is no place of a lock either. -/
def Cast.Rests (Z : Cast) (W : Sites) (c b : Nat) : Prop := Z.Still c b ∧ ∀ l, ¬ W.keeps l b

/-- No line touches the words of the locks but their places. -/
theorem Cast.Latched.still (O : Z.Latched W) {x : Latch} (hx : Z.Has x) (hc : Z.mem c) (h : InWord (Z.latch x) b) :
    Z.Still c b :=
  let h1 := O.under x hx
  let h2 := word_range ⟨h1.1, h1.2.1⟩ h
  ⟨h2.1, h2.2, word_lands (O.lands x hx c hc) h⟩

/-- A node of a lock is one of its words. -/
theorem Cast.Latched.node_is (O : Z.Latched W) {l m : Nat} (hl : l ∈ Z.locks) (h : W.node l m) :
    ∃ x, Z.Has x ∧ m = Z.latch x ∧ (x = .free l ∨ ∃ c, x = .first c l) := by
  rcases (O.nodes l hl m).mp h with h | ⟨c, h1, h2⟩
  · exact ⟨.free l, hl, h, .inl rfl⟩
  · exact ⟨.first c l, h1, h2, .inr ⟨c, rfl⟩⟩

/-- A byte of another word of the locks is none of a place. -/
theorem Cast.Latched.kept (O : Z.Latched W) {x : Latch} (hx : Z.Has x) (hn : ∀ l, x ≠ .cell l)
    (h : InWord (Z.latch x) b)
    (l : Nat) : ¬ W.keeps l b := fun h1 =>
  let ⟨h2, h3⟩ := (O.keeps l b).mp h1
  hn l (O.single x (.cell l) hx h2 (S.Ledger.word_same h h3))

/-- The bytes of a place are the program's, and no private memory has one. -/
theorem Cast.Latched.keeps_still (O : Z.Latched W) (hc : Z.mem c) {l : Nat} (h : W.keeps l b) : Z.Still c b :=
  let ⟨h1, h2⟩ := (O.keeps l b).mp h
  O.still (x := .cell l) h1 hc h2

/-- What context 0 keeps for the others is not what its lines use. -/
theorem Cast.Ok.sheds (O : Z.Ok img os hw W) (hd : Z.mem d) (h0 : d ≠ 0) (h : Z.Sheds d b) : Z.Still 0 b := by
  obtain ⟨h1, h2, h3⟩ := O.behind d hd h0
  have h4 := (O.under 0 O.main).1
  rcases h with h | h | ⟨x, _, hx, h⟩
  · obtain ⟨h5, h6⟩ := word_range ⟨h1, h2⟩ h
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans h4 (Nat.le_add_right _ _))) h5, h6,
      fun h7 => Nat.not_lt_of_le h5 h7.2⟩
  · exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 (O.under d hd).1) h.1,
      Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 8 (O.under d hd).2),
      fun h7 => Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h3) h.1) h7.2⟩
  · exact O.latched.still hx O.main h

theorem Cast.Ok.sheds_rests (O : Z.Ok img os hw W) (hd : Z.mem d) (h0 : d ≠ 0) (h : Z.Sheds d b) : Z.Rests W 0 b :=
  ⟨O.sheds hd h0 h, fun l h1 => by
    obtain ⟨h2, h3⟩ := (O.latched.keeps l b).mp h1
    rcases h with h | h | ⟨x, h4, hx, h⟩
    · exact O.latched.kid (.cell l) h2 d hd h0 (S.Ledger.word_same h3 h)
    · exact word_lands (O.latched.lands (.cell l) h2 d hd) h3 h
    · exact O.latched.kept hx (fun k he => by rw [he] at h4; cases h4) h l h1⟩

theorem Cast.Ok.lands (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Lands c b) : b < 8 * Z.top :=
  Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 8 (O.under c hc).2)

/-- The bytes that context 0, which started the contexts `J`, keeps for the others. -/
def Cast.Stores (Z : Cast) (J : List Nat) (b : Nat) : Prop :=
  ∃ d, Z.mem d ∧ d ≠ 0 ∧ (InWord (Z.kid d) b ∨ d ∉ J ∧ Z.Grants d b)

/-- The bytes that the templates for lock `l` use of the thread of context `c` between two lines. -/
def Cast.Uses (Z : Cast) (W : Sites) (c l : Nat) (h : Option Nat) (σ : Sight) (b : Nat) : Prop :=
  l ∈ Z.takes c ∧ (InWord (Z.latch (.node c l)) b ∨ InWord (Z.latch (.before c l)) b ∨
    h = none ∧ ∃ m, W.node l m ∧ S.wordOf σ.val (Z.latch (.node c l)) = 8 * m ∧ InWord m b)

theorem Cast.Ok.stores (O : Z.Ok img os hw W) (h : Z.Stores J b) : Z.Rests W 0 b :=
  let ⟨_, h1, h2, h3⟩ := h
  O.sheds_rests h1 h2 (h3.imp_right And.right)

theorem Cast.Latched.uses (O : Z.Latched W) (hc : Z.mem c) {l : Nat} {h : Option Nat} (hu : Z.Uses W c l h σ b) :
    Z.Still c b := by
  obtain ⟨hl, h1 | h1 | ⟨_, m, h1, _, h2⟩⟩ := hu
  · exact O.still (x := .node c l) ⟨hc, hl⟩ hc h1
  · exact O.still (x := .before c l) ⟨hc, hl⟩ hc h1
  · obtain ⟨x, hx, rfl, _⟩ := O.node_is (O.opens c hc l hl) h1
    exact O.still hx hc h2

theorem Cast.Latched.uses_rests (O : Z.Latched W) (hc : Z.mem c) {l : Nat} {h : Option Nat} (hu : Z.Uses W c l h σ b) :
    Z.Rests W c b := by
  refine ⟨O.uses hc hu, ?_⟩
  obtain ⟨hl, h1 | h1 | ⟨_, m, h1, _, h2⟩⟩ := hu
  · exact O.kept (x := .node c l) ⟨hc, hl⟩ nofun h1
  · exact O.kept (x := .before c l) ⟨hc, hl⟩ nofun h1
  · obtain ⟨x, hx, rfl, h3⟩ := O.node_is (O.opens c hc l hl) h1
    refine O.kept hx (fun k he => ?_) h2
    subst he
    rcases h3 with h3 | ⟨_, h3⟩ <;> cases h3

theorem word_kept {w : Nat} (h : ∀ b, InWord w b → σ'.val b = σ.val b) : S.wordOf σ'.val w = S.wordOf σ.val w :=
  S.read64_congr fun b h3 h4 => h b ⟨h3, h4⟩

/-- What context 0 keeps for the others stays where its bytes do. -/
theorem Cast.Kids.same (h : Z.Kids J σ) (hs : ∀ b, Z.Stores J b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b)
    (hk : σ'.deal.kids = σ.deal.kids) : Z.Kids J σ' := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨fun d h1 h2 b h3 => (hs b ⟨d, h1, h2, .inl h3⟩ (a1 d h1 h2 b h3)).1, fun d h1 h2 h3 b h4 => ?_,
    fun d h1 => ?_⟩
  · obtain ⟨h5, h6⟩ := a2 d h1 h2 h3 b h4
    obtain ⟨h7, h8⟩ := hs b ⟨d, h1, h2, .inr ⟨h3, h4⟩⟩ h5
    exact ⟨h7, h8.trans h6⟩
  · obtain ⟨h2, h3, h4⟩ := a3 d h1
    rw [word_kept fun b h5 => (hs b ⟨d, h2, h3, .inl h5⟩ (a1 d h2 h3 b h5)).2, hk]
    exact ⟨h2, h3, h4⟩

/-- How a thread stands at a lock stays where the bytes for it do. -/
theorem Cast.KeyAt.same {l : Nat} {h : Option Nat} (K : Z.KeyAt W c l h σ)
    (hs : ∀ b, Z.Uses W c l h σ b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b)
    (ho : h ≠ none → ∀ b, W.keeps l b → σ.own b → σ'.own b) (ht : σ'.stand l = σ.stand l) :
    Z.KeyAt W c l h σ' := by
  have n1 : ∀ hl : l ∈ Z.takes c, S.wordOf σ'.val (Z.latch (.node c l)) = S.wordOf σ.val (Z.latch (.node c l)) :=
    fun hl => word_kept fun b hb => (hs b ⟨hl, .inl hb⟩ (K.own hl b (.inl hb))).2
  have n2 : ∀ hl : l ∈ Z.takes c, S.wordOf σ'.val (Z.latch (.before c l)) = S.wordOf σ.val (Z.latch (.before c l)) :=
    fun hl => word_kept fun b hb => (hs b ⟨hl, .inr (.inl hb)⟩ (K.own hl b (.inr hb))).2
  refine ⟨fun hl b hb => (hs b ⟨hl, hb.imp_right .inl⟩ (K.own hl b hb)).1, fun hl h1 => ?_, fun r h1 => ?_,
    fun h1 b hb => ho h1 b hb (K.place h1 b hb), fun h1 => by rw [ht]; exact K.out h1⟩
  · obtain ⟨m, h2, h3, h4⟩ := K.free hl h1
    exact ⟨m, h2, fun b hb => (hs b ⟨hl, .inr (.inr ⟨h1, m, h2, h4, hb⟩)⟩ (h3 b hb)).1, (n1 hl).trans h4⟩
  · obtain ⟨hl, h2, m, n, h3, h4, h5, h6, h7⟩ := K.held r h1
    exact ⟨hl, h2, m, n, ht.trans h3, h4, h5, (n1 hl).trans h6, (n2 hl).trans h7⟩

/-- The lock a word is for. -/
def Latch.lock : Latch → Nat
  | .tail l | .free l | .node _ l | .before _ l | .first _ l | .cell l => l

theorem Cast.Latched.uses_is (O : Z.Latched W) (hc : Z.mem c) {l : Nat} {h : Option Nat} (hu : Z.Uses W c l h σ b) :
    ∃ x, Z.Has x ∧ x.lock = l ∧ InWord (Z.latch x) b := by
  obtain ⟨hl, h1 | h1 | ⟨_, m, h1, _, h2⟩⟩ := hu
  · exact ⟨.node c l, ⟨hc, hl⟩, rfl, h1⟩
  · exact ⟨.before c l, ⟨hc, hl⟩, rfl, h1⟩
  · obtain ⟨x, hx, rfl, h3⟩ := O.node_is (O.opens c hc l hl) h1
    exact ⟨x, hx, by rcases h3 with rfl | ⟨_, rfl⟩ <;> rfl, h2⟩

/-- What a thread uses for two locks is apart. -/
theorem Cast.Latched.uses_apart (O : Z.Latched W) (hc : Z.mem c) {l l' : Nat} {h h' : Option Nat} (hn : l ≠ l')
    (h1 : Z.Uses W c l h σ b) (h2 : Z.Uses W c l' h' σ b) : False := by
  obtain ⟨x, hx, rfl, h3⟩ := O.uses_is hc h1
  obtain ⟨y, hy, rfl, h4⟩ := O.uses_is hc h2
  exact hn (congrArg Latch.lock (O.single x y hx hy (S.Ledger.word_same h3 h4)))

/-- What the thread of a context keeps stays where the bytes its lines do not touch do. -/
theorem Cast.Keeps.same {H : Nat → Option Nat} (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Keeps W c J H σ)
    (hs : ∀ b, Z.Rests W c b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b)
    (ho : ∀ l b, W.keeps l b → σ.own b → σ'.own b) (hk : σ'.deal.kids = σ.deal.kids)
    (ht : σ'.stand = σ.stand) : Z.Keeps W c J H σ' := by
  refine ⟨fun h0 => ?_, fun l => (h.keys l).same (fun b hb => hs b (O.latched.uses_rests hc hb)) (fun _ => ho l)
    (congrFun ht l),
    fun h0 l hl h1 => ?_⟩ <;> subst h0
  · exact (h.kids rfl).same (fun b hb => hs b (O.stores hb)) hk
  · rw [word_kept fun b hb => (hs b (O.latched.uses_rests hc ⟨hl, .inl hb⟩ (h := none) (σ := σ))
      ((h.keys l).own hl b (.inl hb))).2]
    exact h.apart rfl l hl h1

/-- A step of the thread that changes no byte. -/
theorem Cast.Keeps.turned {H : Nat → Option Nat} (h : Z.Keeps W c J H σ) (t : S.Thread) :
    Z.Keeps W c J H { σ with t := t } :=
  ⟨fun h0 => ⟨(h.kids h0).own, (h.kids h0).fresh, (h.kids h0).runs⟩,
    fun l => ⟨(h.keys l).own, (h.keys l).free, (h.keys l).held, (h.keys l).place, (h.keys l).out⟩, h.apart⟩

theorem Rooms.some_room {top : Nat} {loaded : List (Nat × Nat)} (h : Rooms top loaded own L r) {c : Nat × Nat}
    (hc : c ∈ L) : top ≤ c.1 ∧ 0 < c.2 ∧ ∀ b, 8 * c.1 ≤ b → b < 8 * (c.1 + c.2) → own b := by
  have h1 := h.mem c hc
  have h2 := h.high _ h1
  have h3 := h.some_ _ h1
  exact ⟨Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos 7),
    Nat.pos_of_ne_zero fun h4 => Nat.lt_irrefl 0 (by dsimp only at h3; rwa [h4] at h3),
    fun b h4 h5 => h.own _ h1 b h4 (by rw [Nat.mul_add] at h5; exact h5)⟩

/-- Fewer rooms. -/
theorem Rooms.fewer {top : Nat} {loaded : List (Nat × Nat)} (h : Rooms top loaded own L r) (h1 : ∀ c ∈ L', c ∈ L)
    (h2 : L'.Pairwise Off) : Rooms top loaded own L' r :=
  ⟨h.high, h.some_, h.own, h.apart, h.fresh, fun c hc => h.mem c (h1 c hc), h2⟩

/-- The thread owns the same ranges where it owns more bytes, or only others less. -/
theorem Rooms.owned {top : Nat} {loaded : List (Nat × Nat)} (h : Rooms top loaded own L r)
    (h1 : ∀ b, 8 * top ≤ b → own b → own' b) : Rooms top loaded own' L r :=
  ⟨h.high, h.some_, fun q hq b h2 h3 => h1 b (Nat.le_trans (h.high q hq) h2) (h.own q hq b h2 h3), h.apart, h.fresh,
      h.mem,
    h.off⟩

theorem Cast.Tends.fewer (h : Z.Tends os c L p σ) (h1 : ∀ c ∈ L', c ∈ L) (h2 : L'.Pairwise Off) :
    Z.Tends os c L' p σ :=
  { h with rooms := let ⟨r, h3, h4⟩ := h.rooms; ⟨r, h3, h4.fewer h1 h2⟩ }

/-- No move of the lines but a take or a release changes what they hold. -/
theorem _root_.Gabbro.Core.Lang.M0a.OnS.Mid.Step.mine {e : Option Deed} (h : u.Step e v) : v.regs.mine = u.regs.mine :=
    by
  cases h <;> rfl

/-- Steps of the lines no instruction shows. -/
theorem Hush.source (h : Hush I u v) : u.over = false := by
  cases h with
  | quiet h _ => exact h.source
  | order | left => rfl

theorem Hush.rooms (h : Hush I u v) : v.rooms = u.rooms := by
  cases h with
  | quiet h h' => exact Quiet.rooms h h'
  | order | left => rfl

theorem hushes_mine (h : Relation.ReflTransGen (Hush I) u v) : v.regs.mine = u.regs.mine := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    refine Eq.trans ?_ ih
    cases h with
    | quiet h _ => exact h.mine
    | order hx hd => exact quiet_mine hx hd
    | left => rfl

theorem hushes_rooms (h : Relation.ReflTransGen (Hush I) u v) : v.rooms = u.rooms := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.rooms.trans ih

theorem Cast.Knows.step {e : Option Deed} (h : Z.Knows c J u) (hs : u.Step e v) : Z.Knows c J v := fun hv => by
  obtain ⟨t, h1, h2⟩ := h hs.source
  obtain ⟨t', h3, h4⟩ := hs.obeys h2 hv
  exact ⟨t', h3.trans h1, h4⟩

theorem Cast.Knows.hush (h : Z.Knows c J u) (hs : Relation.ReflTransGen (Hush I) u v) : Z.Knows c J v := by
  induction hs with
  | refl => exact h
  | tail _ hs ih =>
    intro hv
    obtain ⟨t, h1, h2⟩ := ih hs.source
    obtain ⟨t', h3, h4⟩ := hs.obeys h2 hv
    exact ⟨t', h3.trans h1, h4⟩

end Gabbro.Core.Lang.M0a.OnS
