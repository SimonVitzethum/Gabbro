module

public import Core.Lang.M0a.Proofs.Image.Cast.Alike

/-
  A program of several contexts as the images of its contexts (`Cast`): where each begins, where its private memory
  lies, and what context 0 knows of the others. And what holds of the thread of a context at every place of a run
  (`Cast.On`): it is on the way to a line of its tree, it owns its private memory and its rooms, and the thread of
  context 0 also owns, untouched, the private memory of each context it has not started yet.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (Case Safe Sites Sight InWord mask)

/-- The images of the contexts `mem`: the plan of the registers and the memory of each, its tree, where it begins, the
    word of context 0 for the number of its thread, what its lines know of the others, and the first word behind all
    private memory. -/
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

/-- The private memory of context `d`. -/
def Cast.Lands (Z : Cast) (d b : Nat) : Prop :=
  8 * (Z.img d).base ≤ b ∧ b < 8 * ((Z.img d).base + (Z.img d).own)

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

/-- What the images need of each other, of the image of the whole, and of the host. -/
structure Cast.Ok (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (W : Sites) : Prop where
  host : Hosted img os hw
  main : Z.mem 0
  code : ∀ c, Z.mem c → ∀ l x, (Z.img c).code l = some x → img.code l = some x.1 ∧ img.ann l = x.2
  free : ∀ l b, ¬ W.keeps l b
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
  context : ∀ d, Z.mem d → d ≠ 0 → img.decl.ctxOf (Z.entry d) = some d
  short : ∀ d, Z.mem d → Z.entry d < 2 ^ 64
  spawns : ∀ c, Z.mem c → ∀ {t s x d on S}, Spot Regs.zero (Z.tree c) t (.more (.spawn s x d) on) S →
    c = 0 ∧ S.num x ∉ startsOf t ∧ Z.Named (S.num x) x
  joins : ∀ c, Z.mem c → ∀ {t x on S}, Spot Regs.zero (Z.tree c) t (.more (.join x) on) S →
    c = 0 ∧ S.num x ∈ startsOf t ∧ Z.Named (S.num x) x
  begins : ∀ c, Z.mem c → ∀ p : Pt, p.rip = Z.entry c → (c ≠ 0 → p.reg .rsp = 8 * (Z.img c).base) →
    (∀ b, p.view b = 0) → p.mapped = os.loaded → ∃ d, (∀ b n, d ≠ .gone b n) ∧ Z.Way c (Mid.first (Z.tree c)) d p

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
  stand : ∀ l, σ.stand l = .out ∨ ∃ f, σ.stand l = .fresh f
  due : ∀ own val, σ.deal.due own val

/-- What the thread of context 0, which started the contexts `J`, keeps of the others. -/
structure Cast.Kids (Z : Cast) (J : List Nat) (σ : Sight) : Prop where
  own : ∀ d, Z.mem d → d ≠ 0 → ∀ b, InWord (Z.kid d) b → σ.own b
  fresh : ∀ d, Z.mem d → d ≠ 0 → d ∉ J → ∀ b, Z.Lands d b → σ.own b ∧ σ.val b = 0
  runs : ∀ d ∈ J, Z.mem d ∧ d ≠ 0 ∧ S.wordOf σ.val (Z.kid d) < 2 ^ 64 - 1 ∧
    ∃ K, σ.deal.kids (S.wordOf σ.val (Z.kid d)) = some K ∧ K.entry = Z.entry d

/-- The lines before `u` started the contexts `J`, and those from `u` on are lines of the tree of context `c`. -/
def Cast.Knows (Z : Cast) (c : Nat) (J : List Nat) (u : Mid) : Prop :=
  u.over = false → ∃ t, startsOf t = J ∧ Obeys (Spot Regs.zero (Z.tree c)) u.rest t u.regs u.now

/-- The thread that sees `σ` is that of context `c`, on the way of its lines. -/
structure Cast.On (Z : Cast) (os : S.Os) (c : Nat) (J : List Nat) (u : Mid) (d : Due) (p : Pt) (σ : Sight) : Prop where
  mem : Z.mem c
  tends : Z.Tends os c (d.rooms u.rooms) p σ
  kids : c = 0 → Z.Kids J σ
  knows : Z.Knows c J u
  way : Z.Way c u d p

/-- A place of the program. -/
def Cast.At (Z : Cast) (os : S.Os) (_ : Nat) (σ : Sight) : Prop := ∃ c J u d p, Z.On os c J u d p σ

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c d e b : Nat} {J : List Nat}
  {L L' r : List (Nat × Nat)} {p q : Pt} {σ σ' : Sight} {u v : Mid} {own own' : Nat → Prop}

/-- What context 0 keeps for the others lies between its own words and the rooms. -/
theorem Cast.Ok.sheds (O : Z.Ok img os hw W) (hd : Z.mem d) (h0 : d ≠ 0) (h : Z.Sheds d b) :
    8 * ((Z.img 0).base + (Z.img 0).own) ≤ b ∧ b < 8 * Z.top := by
  obtain ⟨h1, h2, h3⟩ := O.behind d hd h0
  rcases h with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 h1) h5,
      Nat.lt_of_lt_of_le h6 (Nat.mul_le_mul_left 8 h2 : 8 * (Z.kid d + 1) ≤ 8 * Z.top)⟩
  · exact ⟨Nat.le_trans (Nat.mul_le_mul_left 8 h3) h5, Nat.lt_of_lt_of_le h6 (Nat.mul_le_mul_left 8 (O.under d hd).2)⟩

theorem Cast.Ok.lands (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Lands c b) : b < 8 * Z.top :=
  Nat.lt_of_lt_of_le h.2 (Nat.mul_le_mul_left 8 (O.under c hc).2)

/-- What the thread of context 0 keeps stays where its bytes do. -/
theorem Cast.Kids.same (h : Z.Kids J σ) (hs : ∀ d, Z.mem d → d ≠ 0 → ∀ b, Z.Sheds d b → σ.own b →
    σ'.own b ∧ σ'.val b = σ.val b) (hk : σ'.deal.kids = σ.deal.kids) : Z.Kids J σ' := by
  refine ⟨fun d h1 h2 b h3 => (hs d h1 h2 b (.inl h3) (h.own d h1 h2 b h3)).1, fun d h1 h2 h3 b h4 => ?_, fun d h1 =>
      ?_⟩
  · obtain ⟨h5, h6⟩ := h.fresh d h1 h2 h3 b h4
    obtain ⟨h7, h8⟩ := hs d h1 h2 b (.inr h4) h5
    exact ⟨h7, h8.trans h6⟩
  · obtain ⟨h2, h3, h4⟩ := h.runs d h1
    have h5 : S.wordOf σ'.val (Z.kid d) = S.wordOf σ.val (Z.kid d) := S.read64_congr fun b h6 h7 =>
      (hs d h2 h3 b (.inl ⟨h6, h7⟩) (h.own d h2 h3 b ⟨h6, h7⟩)).2
    rw [h5, hk]
    exact ⟨h2, h3, h4⟩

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

/-- Steps of the lines no instruction shows. -/
theorem Hush.source (h : Hush u v) : u.over = false := by
  cases h with
  | quiet h _ => exact h.source
  | order => rfl

theorem Hush.rooms (h : Hush u v) : v.rooms = u.rooms := by
  cases h with
  | quiet h h' => exact Quiet.rooms h h'
  | order => rfl

theorem hushes_rooms (h : Relation.ReflTransGen Hush u v) : v.rooms = u.rooms := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact h.rooms.trans ih

theorem Cast.Knows.step {e : Option Deed} (h : Z.Knows c J u) (hs : u.Step e v) : Z.Knows c J v := fun hv => by
  obtain ⟨t, h1, h2⟩ := h hs.source
  obtain ⟨t', h3, h4⟩ := hs.obeys h2 hv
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
