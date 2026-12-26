module

public import Core.Lang.M0a.Proofs.Image.Cast.Alike
public import Core.Lang.M0a.Proofs.Image.Several.Crew.Far
public import Core.Lang.M0a.Proofs.Image.Several.Text.Safe
public import Core.Lang.M0a.Proofs.Image.Sim.Start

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
open Gabbro.Core.S.Ledger (Sites Sight InWord mask)

/-- The words the locks of a program use: the two of lock `l`, and the place of what it guards. -/
inductive Latch where
  | next (l : Nat)
  | turn (l : Nat)
  | cell (l : Nat)

/-- The lock a word is for. -/
def Latch.lock : Latch → Nat
  | .next l | .turn l | .cell l => l

/-- The images of the contexts `mem`: the plan of the registers and the memory of each, its tree, where it begins, the
    word of context 0 for the number of its thread, what its lines know of the others, and the first word behind all
    private memory; the locks, where their words lie, and the locks whose places each context is given. -/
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
  latch : Latch → Nat
  gifts : Nat → List Nat

/-- The registers context `c` begins with: it was given the places of the locks `gifts c`. -/
abbrev Cast.regs (Z : Cast) (c : Nat) : Regs := .begin (Z.gifts c)

/-- The private memory of context `d`. -/
def Cast.Lands (Z : Cast) (d b : Nat) : Prop :=
  8 * (Z.img d).base ≤ b ∧ b < 8 * ((Z.img d).base + (Z.img d).own)

/-- The program has the word `x` of its locks. -/
def Cast.Has (Z : Cast) (x : Latch) : Prop := x.lock ∈ Z.locks

/-- What context 0 keeps for context `d`: the word for the number of its thread, and its private memory. -/
def Cast.Sheds (Z : Cast) (d b : Nat) : Prop := InWord (Z.kid d) b ∨ Z.Lands d b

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
  Leads (Z.img c) (Rel (Z.plan c) (Z.memory c)) u d p

/-- What the locks of a program need: their words lie apart from everything else, the sites are these words and the
    places, the templates know them, and the lines take each lock in the order of the ranks, give back only what they
    hold, and hold none where they wait for a context and at their end. Lock 0, the gate, has no place the lines name.
    No address reaches the words of a number the program has no lock for. -/
structure Cast.Latched (Z : Cast) (W : Sites) : Prop where
  under : ∀ x, Z.Has x → ownWord ≤ Z.latch x ∧ Z.latch x < Z.top ∧ 8 * Z.latch x < 2 ^ 64
  lands : ∀ x, Z.Has x → ∀ c, Z.mem c → Z.latch x < (Z.img c).base ∨ (Z.img c).base + (Z.img c).own ≤ Z.latch x
  kid : ∀ x, Z.Has x → ∀ d, Z.mem d → d ≠ 0 → Z.latch x ≠ Z.kid d
  single : ∀ x y, Z.Has x → Z.Has y → Z.latch x = Z.latch y → x = y
  sites : ∀ l ∈ Z.locks, W.next l = Z.latch (.next l) ∧ W.turn l = Z.latch (.turn l)
  seats : ∀ c, Z.mem c → ∀ l ∈ Z.locks, (Z.yard c).next l = W.next l ∧ (Z.yard c).turn l = W.turn l
  far : ∀ l, l ∉ Z.locks → ∀ w, W.Word l w → Z.top ≤ w ∧ 2 ^ 61 ≤ w
  keeps : ∀ l b, W.keeps l b ↔ l ∈ Z.locks ∧ InWord (Z.latch (.cell l)) b
  cells : ∀ c, Z.mem c → ∀ a x, (Z.img c).cell a = some x → a ∈ Z.locks ∧ x = Z.latch (.cell a)
  locks : ∀ c, Z.mem c → ∀ {t l r on S}, Spot (Z.regs c) (Z.tree c) t (.more (.lock l r) on) S →
    l ∈ Z.locks ∧ r = W.rank l ∧ S.mine l = none ∧ (∀ k n, S.mine k = some n → n < r) ∧ (l = 0 → S.key l = false) ∧
      (l ≠ 0 → (Z.img c).cell l ≠ none)
  unlocks : ∀ c, Z.mem c → ∀ {t l on S}, Spot (Z.regs c) (Z.tree c) t (.more (.unlock l) on) S →
    S.mine l ≠ none ∧ (∃ w, S.Leaves l w) ∧ (l = 0 → S.key l = false) ∧ (l ≠ 0 → (Z.img c).cell l ≠ none)
  joins : ∀ c, Z.mem c → ∀ {t x on S}, Spot (Z.regs c) (Z.tree c) t (.more (.join x) on) S → ∀ l, S.mine l = none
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
  begins : ∀ c, Z.mem c → ∀ p : Pt, p.rip = Z.entry c →
    (c ≠ 0 → p.reg .rsp = 8 * (Z.img c).base) →
    (∀ b, Z.Lands c b → p.view b = 0) → p.mapped = os.loaded →
      Z.Way c (Mid.first (Z.tree c) (Z.regs c)) (.first (Z.img c).marked) p

/-- The rooms whose bytes the program still has. -/
def Due.rooms : Due → List (Nat × Nat) → List (Nat × Nat)
  | .gone b n, L => (b, n) :: L
  | _, L => L

theorem dueAt_rooms (o : S.SOp) (L : List (Nat × Nat)) : (dueAt o).rooms L = L := by cases o <;> rfl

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
  fresh : ∀ d, Z.mem d → d ≠ 0 → d ∉ J → ∀ b, Z.Lands d b → σ.own b ∧ σ.val b = 0
  runs : ∀ d ∈ J, Z.mem d ∧ d ≠ 0 ∧ S.wordOf σ.val (Z.kid d) < 2 ^ 64 - 1 ∧
    ∃ K, σ.deal.kids (S.wordOf σ.val (Z.kid d)) = some K ∧ K.entry = (Z.entry d, 0)

/-- How a thread stands at lock `l`, which its lines hold with the rank `h` or do not hold: it is out of the queue, or
    it holds the lock and owns the place. -/
structure Cast.KeyAt (Z : Cast) (W : Sites) (l : Nat) (h : Option Nat) (σ : Sight) : Prop where
  held : ∀ r, h = some r → l ∈ Z.locks ∧ r = W.rank l ∧ σ.stand l = .holds
  place : h ≠ none → ∀ b, W.keeps l b → σ.own b
  out : h = none → σ.stand l = .out

/-- What the thread of context `c`, whose lines hold the locks `H`, has beside what its lines use. -/
structure Cast.Keeps (Z : Cast) (W : Sites) (c : Nat) (J : List Nat) (H : Nat → Option Nat) (σ : Sight) : Prop where
  kids : c = 0 → Z.Kids J σ
  keys : ∀ l, Z.KeyAt W l (H l) σ

/-- The lines before `u` started the contexts `J`, and those from `u` on are lines of the tree of context `c`. -/
def Cast.Knows (Z : Cast) (c : Nat) (J : List Nat) (u : Mid) : Prop :=
  u.over = false → ∃ t, startsOf t = J ∧ Obeys (Spot (Z.regs c) (Z.tree c)) u.rest t u.regs u.now

/-- The thread that sees `σ` is that of context `c`, at the lines `u`. -/
structure Cast.At (Z : Cast) (W : Sites) (os : S.Os) (c : Nat) (J : List Nat) (u : Mid) (d : Due) (p : Pt)
    (σ : Sight) : Prop where
  mem : Z.mem c
  tends : Z.Tends os c (d.rooms u.rooms) p σ
  keeps : Z.Keeps W c J u.regs.mine σ
  knows : Z.Knows c J u

/-- And on the way of these lines. -/
structure Cast.On (Z : Cast) (W : Sites) (os : S.Os) (c : Nat) (J : List Nat) (u : Mid) (d : Due) (p : Pt)
    (σ : Sight) : Prop extends Z.At W os c J u d p σ where
  way : Z.Way c u d p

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

/-- A byte of a lock is one of the program's words, or one no address reaches. -/
theorem Cast.Latched.of (O : Z.Latched W) {l : Nat} (h : W.Of l b) :
    (∃ x, Z.Has x ∧ InWord (Z.latch x) b) ∨ 8 * Z.top ≤ b ∧ 2 ^ 64 ≤ b := by
  rcases h with ⟨w, h, hb⟩ | h
  · by_cases hl : l ∈ Z.locks
    · obtain ⟨h1, h2⟩ := O.sites l hl
      rcases h with rfl | rfl
      · exact .inl ⟨.next l, hl, h1 ▸ hb⟩
      · exact .inl ⟨.turn l, hl, h2 ▸ hb⟩
    · obtain ⟨h1, h2⟩ := O.far l hl w h
      exact .inr ⟨Nat.le_trans (Nat.mul_le_mul_left 8 h1) hb.1, S.Ledger.byte_far h2 hb⟩
  · obtain ⟨h1, h2⟩ := (O.keeps l b).mp h
    exact .inl ⟨.cell l, h1, h2⟩

/-- The bytes of a place are the program's, and no private memory has one. -/
theorem Cast.Latched.keeps_still (O : Z.Latched W) (hc : Z.mem c) {l : Nat} (h : W.keeps l b) : Z.Still c b :=
  let ⟨h1, h2⟩ := (O.keeps l b).mp h
  O.still (x := .cell l) h1 hc h2

/-- What context 0 keeps for the others is not what its lines use. -/
theorem Cast.Ok.sheds (O : Z.Ok img os hw W) (hd : Z.mem d) (h0 : d ≠ 0) (h : Z.Sheds d b) : Z.Still 0 b := by
  obtain ⟨h1, h2, h3⟩ := O.behind d hd h0
  have h4 := (O.under 0 O.main).1
  rcases h with h | h
  · obtain ⟨h5, h6⟩ := word_range ⟨h1, h2⟩ h
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.le_trans h4 (Nat.le_add_right _ _))) h5, h6,
      fun h7 => Nat.not_lt_of_le h5 h7.2⟩
  · exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 (O.under d hd).1) h.1,
      Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 8 (O.under d hd).2),
      fun h7 => Nat.not_lt_of_le (Nat.le_trans (Nat.mul_le_mul_left 8 h3) h.1) h7.2⟩

theorem Cast.Ok.sheds_rests (O : Z.Ok img os hw W) (hd : Z.mem d) (h0 : d ≠ 0) (h : Z.Sheds d b) : Z.Rests W 0 b :=
  ⟨O.sheds hd h0 h, fun l h1 => by
    obtain ⟨h2, h3⟩ := (O.latched.keeps l b).mp h1
    rcases h with h | h
    · exact O.latched.kid (.cell l) h2 d hd h0 (S.Ledger.word_same h3 h)
    · exact word_lands (O.latched.lands (.cell l) h2 d hd) h3 h⟩

theorem Cast.Ok.lands (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Lands c b) : b < 8 * Z.top :=
  Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 8 (O.under c hc).2)

/-- The bytes that context 0, which started the contexts `J`, keeps for the others. -/
def Cast.Stores (Z : Cast) (J : List Nat) (b : Nat) : Prop :=
  ∃ d, Z.mem d ∧ d ≠ 0 ∧ (InWord (Z.kid d) b ∨ d ∉ J ∧ Z.Lands d b)

theorem Cast.Ok.stores (O : Z.Ok img os hw W) (h : Z.Stores J b) : Z.Rests W 0 b :=
  let ⟨_, h1, h2, h3⟩ := h
  O.sheds_rests h1 h2 (h3.imp_right And.right)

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

/-- How a thread stands at a lock stays where its place does. -/
theorem Cast.KeyAt.same {l : Nat} {h : Option Nat} (K : Z.KeyAt W l h σ)
    (ho : h ≠ none → ∀ b, W.keeps l b → σ.own b → σ'.own b) (ht : σ'.stand l = σ.stand l) : Z.KeyAt W l h σ' :=
  ⟨fun r h1 => let ⟨h2, h3, h4⟩ := K.held r h1; ⟨h2, h3, ht.trans h4⟩, fun h1 b hb => ho h1 b hb (K.place h1 b hb),
    fun h1 => ht.trans (K.out h1)⟩

/-- What the thread of a context keeps stays where the bytes its lines do not touch do. -/
theorem Cast.Keeps.same {H : Nat → Option Nat} (O : Z.Ok img os hw W) (h : Z.Keeps W c J H σ)
    (hs : ∀ b, Z.Rests W c b → σ.own b → σ'.own b ∧ σ'.val b = σ.val b)
    (ho : ∀ l b, W.keeps l b → σ.own b → σ'.own b) (hk : σ'.deal.kids = σ.deal.kids)
    (ht : σ'.stand = σ.stand) : Z.Keeps W c J H σ' := by
  refine ⟨fun h0 => ?_, fun l => (h.keys l).same (fun _ => ho l) (congrFun ht l)⟩
  subst h0
  exact (h.kids rfl).same (fun b hb => hs b (O.stores hb)) hk

/-- A step of the thread that changes no byte. -/
theorem Cast.Keeps.turned {H : Nat → Option Nat} (h : Z.Keeps W c J H σ) (t : S.Thread) :
    Z.Keeps W c J H { σ with t := t } :=
  ⟨fun h0 => ⟨(h.kids h0).own, (h.kids h0).fresh, (h.kids h0).runs⟩,
    fun l => ⟨(h.keys l).held, (h.keys l).place, (h.keys l).out⟩⟩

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
theorem Hush.source (h : Hush u v) : u.over = false := by
  cases h with
  | quiet h _ => exact h.source
  | pick => rfl

theorem Hush.rooms (h : Hush u v) : v.rooms = u.rooms := by
  cases h with
  | quiet h h' => exact Quiet.rooms h h'
  | pick => rfl

/-- A mark changes neither the locks the lines hold nor the rooms the program got from the host. -/
theorem Notes.keeps {o : S.SOp} (h : Notes I p u o v) :
    u.over = false ∧ v.regs.mine = u.regs.mine ∧ v.rooms = u.rooms := by
  cases h with
  | more hd hs => cases hs <;> cases hd <;> exact ⟨rfl, rfl, rfl⟩
  | free => exact ⟨rfl, rfl, rfl⟩

/-- A refused room changes neither, and the lines go on. -/
theorem Refuses.keeps (h : Refuses I u v) :
    u.over = false ∧ v.over = false ∧ v.regs.mine = u.regs.mine ∧ v.rooms = u.rooms := by
  cases h with
  | place _ hd => cases hd; exact ⟨rfl, rfl, rfl, rfl⟩

theorem hushes_mine (h : Relation.ReflTransGen Hush u v) : v.regs.mine = u.regs.mine := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    refine Eq.trans ?_ ih
    cases h with
    | quiet h _ => exact h.mine
    | pick hd => exact (pick_same hd).2.2.2.2.1

theorem hushes_rooms (h : Relation.ReflTransGen Hush u v) : v.rooms = u.rooms := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.rooms.trans ih

theorem Cast.Knows.step {e : Option Deed} (h : Z.Knows c J u) (hs : u.Step e v) : Z.Knows c J v := fun hv => by
  obtain ⟨t, h1, h2⟩ := h hs.source
  obtain ⟨t', h3, h4⟩ := hs.obeys h2 hv
  exact ⟨t', h3.trans h1, h4⟩

theorem Cast.Knows.noted {o : S.SOp} (h : Z.Knows c J u) (hs : Notes I p u o v) : Z.Knows c J v := fun _ => by
  obtain ⟨t, h1, h2⟩ := h hs.keeps.1
  obtain ⟨t', h3, h4⟩ := hs.obeys h2
  exact ⟨t', h3.trans h1, h4⟩

theorem Cast.Knows.denied (h : Z.Knows c J u) (hs : Refuses I u v) : Z.Knows c J v := fun _ => by
  obtain ⟨t, h1, h2⟩ := h hs.keeps.1
  obtain ⟨t', h3, h4⟩ := hs.obeys h2
  exact ⟨t', h3.trans h1, h4⟩

theorem Cast.Knows.hush (h : Z.Knows c J u) (hs : Relation.ReflTransGen Hush u v) : Z.Knows c J v := by
  induction hs with
  | refl => exact h
  | tail _ hs ih =>
    intro hv
    obtain ⟨t, h1, h2⟩ := ih hs.source
    obtain ⟨t', h3, h4⟩ := hs.obeys h2 hv
    exact ⟨t', h3.trans h1, h4⟩

end Gabbro.Core.Lang.M0a.OnS
