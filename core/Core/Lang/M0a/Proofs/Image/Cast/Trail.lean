module

public import Core.Lang.M0a.Proofs.Image.Cast.Parts

/-
  What a thread of a program tells (`Tale`): the context it runs, the contexts it started, the line it has come to, and
  the mark that is due. An instruction that shows something, a mark or a call, is a step of the lines (`Cast.Acts`), and
  one that shows nothing leaves the tale (`Cast.trail`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S.Ledger (How Sites Sight Trail reach)

/-- What a thread has told: it runs context `ctx`, which started the contexts `kids`, and its lines have come to `line`,
    where the mark `due` is still to come. -/
structure Tale where
  ctx : Nat
  kids : List Nat
  line : Mid
  due : Due

/-- What context `c` tells when it begins. -/
def Cast.start (Z : Cast) (c : Nat) : Tale := ⟨c, [], Mid.first (Z.tree c) (Z.regs c), .first (Z.img c).marked⟩

/-- The thread that sees `σ` is at the call `n` with the first argument `a`, and shows the mark `o`. -/
structure Asks (img : S.SImage) (σ : Sight) (o : Option S.SOp) (n a : Nat) : Prop where
  code : img.code σ.t.rip = some .syscall
  ann : img.ann σ.t.rip = o
  num : σ.t.reg .rax = n
  arg : σ.t.reg .rdi = a

/-- The thread that sees `σ` is at an instruction with the mark `o`, which is no call. -/
structure Bears (img : S.SImage) (σ : Sight) (o : S.SOp) : Prop where
  ann : img.ann σ.t.rip = some o
  code : img.code σ.t.rip ≠ some .syscall

/-- What an instruction without a mark may read or write: what the lines, or those behind them that show nothing, reach
    of their own memory where no mark is due, and the words of context 0 for the numbers of the threads it started. -/
def Cast.May (Z : Cast) (g : Tale) (a : Nat) : Prop :=
  (∃ v, Relation.ReflTransGen Hush g.line v ∧ Reaches (Z.img g.ctx) v g.due a) ∨ g.ctx = 0 ∧ g.due = .no ∧ ∃ e,
      Z.mem e ∧ e ≠ 0 ∧ a = 8 * Z.kid e

/-- An instruction with a mark, or a call, takes a thread that sees `σ` to one that sees `τ`, and is a step of what the
    thread tells. -/
inductive Cast.Acts (Z : Cast) (img : S.SImage) (W : Sites) (σ τ : Sight) : How → Tale → Tale → Prop where
  | held {c : Nat} {J : List Nat} {u v : Mid} {r : S.GReg} : Bears img σ (.clause r) → σ.t.reg r ≠ 0 →
      u.Step (some .held) v → Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | drop {c : Nat} {J : List Nat} {u v : Mid} {r : S.GReg} {b s : Nat} :
      Bears img σ (.finishRegion r true) → σ.t.reg r = 8 * b → (b, s) ∈ u.rooms →
      u.Step (some (.drop b s)) v → (∀ a k, u.now = .atom (.free a) k → (Z.img c).cell a = none) →
      Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .gone b s⟩
  | given {c : Nat} {J : List Nat} {u : Mid} {r l : S.GReg} {b s : Nat} : Bears img σ (.alloc r l 0 0 0) →
      σ.t.reg r = 8 * b → σ.t.reg l = 8 * s → Acts Z img W σ τ .on ⟨c, J, u, .room b s⟩ ⟨c, J, u, .no⟩
  | enter {c : Nat} {J : List Nat} {u : Mid} {r l : S.GReg} : Bears img σ (.alloc r l 0 S.privateKind 0) →
      σ.t.reg r = 8 * (Z.img c).base → σ.t.reg l = 8 * (Z.img c).marked → (Z.img c).marked ≠ 0 →
      Acts Z img W σ τ .on ⟨c, J, u, .before⟩ ⟨c, J, u, .no⟩
  | leave {c : Nat} {J : List Nat} {u : Mid} {r : S.GReg} : Bears img σ (.finishPrivate r) →
      σ.t.reg r = 8 * (Z.img c).base → (Z.img c).marked ≠ 0 →
      Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, u, .left⟩
  | lent {T : Tale} : Bears img σ .shared →
      (∀ i a, img.code σ.t.rip = some i → reach σ.t i = some a → Lends (Z.img T.ctx) T.line T.due a) →
      Acts Z img W σ τ .on T T
  | noted {c : Nat} {J : List Nat} {u v : Mid} {d : Due} {p : Pt} {o : S.SOp} : Bears img σ o → p.reg = σ.t.reg →
      Notes (Z.img c) p u o v → d = dueAt o → Acts Z img W σ τ .on ⟨c, J, u, d⟩ ⟨c, J, v, .no⟩
  | map {c : Nat} {J : List Nat} {u v : Mid} {b n : Nat} : Asks img σ none 2 (8 * n) → 0 < n →
      u.Step (some (.room b n)) v → τ.t.reg .rax = 8 * b →
      Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .room b n⟩
  | noRoom {c : Nat} {J : List Nat} {u v : Mid} {n : Nat} : Asks img σ none 2 (8 * n) → 0 < n →
      u.Step (some (.noRoom n)) v → (∀ b, τ.t.reg .rax = 8 * b → ¬ Maps b n) →
      Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | unmap {c : Nat} {J : List Nat} {u : Mid} {b n : Nat} : Asks img σ none 10 (8 * b) → σ.t.reg .rsi = 8 * n →
      Acts Z img W σ τ .on ⟨c, J, u, .gone b n⟩ ⟨c, J, u, .no⟩
  /-- The host is asked for the memory of a place: it grants it, or the place gets no room. -/
  | asked {c a : Nat} {J : List Nat} {u : Mid} : Asks img σ none commitCall a → τ.t.reg .rax = committed →
      (∃ v, Refuses (Z.img c) u v) → Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, u, .granted⟩
  | denied {c a : Nat} {J : List Nat} {u v : Mid} : Asks img σ none commitCall a → τ.t.reg .rax ≠ committed →
      Refuses (Z.img c) u v → Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | send {c : Nat} {J : List Nat} {u v : Mid} {q x : Nat} : Asks img σ none 1 q → σ.t.reg .rsi = q → σ.t.reg .rdx = x →
      σ.t.reg .r10 = 0 → σ.t.reg .r8 = 0 → u.Step (some (.send q x)) v →
      Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | look {c : Nat} {J : List Nat} {u v : Mid} {q : Nat} : Asks img σ none 9 q → σ.t.reg .rdx = 1 →
      u.Step (some (.look q (some (τ.t.reg .rax)))) v → Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | miss {c : Nat} {J : List Nat} {u v : Mid} {q : Nat} : Asks img σ none 9 q → σ.t.reg .rdx = 1 →
      u.Step (some (.look q none)) v → Acts Z img W σ τ .miss ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | wait {c : Nat} {J : List Nat} {u v : Mid} {q : Nat} : Asks img σ none 0 q →
      u.Step (some (.look q (some (τ.t.reg .rax)))) v → (Z.img c).waits →
      Acts Z img W σ τ .on ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  | intr {c : Nat} {J : List Nat} {u v : Mid} {q : Nat} : Asks img σ none 0 q →
      u.Step (some (.look q none)) v → (Z.img c).waits → Acts Z img W σ τ .intr ⟨c, J, u, .no⟩ ⟨c, J, v, .no⟩
  /-- The context takes lock `l`, and finds in its place what lies there. -/
  | lock {c : Nat} {J : List Nat} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {l : Nat} {w : Option Nat}
      {on : (Extra.lock l (W.rank l)).on = true} {k : KCode} {K : List KCode} : l ∈ Z.locks →
      Bears img σ (.acquire l (W.rank l)) → (Extra.lock l (W.rank l)).Does R [.lock l w] V →
      (∀ x ∈ w, S.wordOf τ.val (Z.latch (.cell l)) = x) →
      Acts Z img W σ τ .on ⟨c, J, ⟨R, B, L, .atom (.more (.lock l (W.rank l)) on) k, K, false⟩, .no⟩
        ⟨c, J, ⟨V, B, L, k, K, false⟩, .no⟩
  /-- The context gives lock `l` back, and leaves in its place what lies there. -/
  | unlock {c : Nat} {J : List Nat} {R V : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {l : Nat} {w : Option Nat}
      {on : (Extra.unlock l).on = true} {k : KCode} {K : List KCode} : l ∈ Z.locks →
      Bears img σ (.release l) → (Extra.unlock l).Does R [.unlock l w] V →
      (∀ x ∈ w, S.wordOf σ.val (Z.latch (.cell l)) = x) →
      Acts Z img W σ τ .on ⟨c, J, ⟨R, B, L, .atom (.more (.unlock l) on) k, K, false⟩, .no⟩
        ⟨c, J, ⟨V, B, L, k, K, false⟩, .no⟩
  /-- Context 0 starts the context register `x` names. -/
  | started {J : List Nat} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {s x n : Nat}
      {on : (Extra.spawn s x n).on = true} {k : KCode} {K : List KCode} : Z.mem (R.num x) → R.num x ≠ 0 →
      R.num x ∉ J → Asks img σ none 3 (Z.entry (R.num x)) → τ.t.reg .rax < 2 ^ 64 - 1 →
      Acts Z img W σ τ .on ⟨0, J, ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩, .no⟩
        ⟨0, J ++ [R.num x], ⟨R.set s 1, B, L, k, K, false⟩, .no⟩
  | refused {J : List Nat} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {s x n : Nat}
      {on : (Extra.spawn s x n).on = true} {k : KCode} {K : List KCode} : Z.mem (R.num x) → R.num x ≠ 0 →
      R.num x ∉ J → Asks img σ none 3 (Z.entry (R.num x)) → τ.t.reg .rax = 2 ^ 64 - 1 →
      Acts Z img W σ τ .on ⟨0, J, ⟨R, B, L, .atom (.more (.spawn s x n) on) k, K, false⟩, .no⟩
        ⟨0, J, ⟨R.set s 0, B, L, k, K, false⟩, .no⟩
  /-- Context 0 waited for the end of the context register `x` names, whose thread is `j`. -/
  | joined {J : List Nat} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {x j : Nat} {N : S.Ledger.Kid}
      {on : (Extra.join x).on = true} {k : KCode} {K : List KCode} : Z.mem (R.num x) → R.num x ≠ 0 →
      R.num x ∈ J → Asks img σ (some (.join .rcx)) 11 j → σ.t.reg .rcx = R.num x → σ.deal.kids j = some N →
      N.entry = (Z.entry (R.num x), 0) →
      Acts Z img W σ τ .on ⟨0, J, ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩, .no⟩
        ⟨0, J, ⟨R, B, L, k, K, false⟩, .no⟩
  /-- The context ends: it gave back every room, and holds no lock. -/
  | exit {c : Nat} {J : List Nat} {u v : Mid} {d : Due} : Asks img σ none 4 0 →
      d = .left ∨ d = .no ∧ (Z.img c).marked = 0 → u.rooms = [] → (∀ l, u.regs.mine l = none) → u.Step none v →
      v.over = true → Acts Z img W σ τ .gone ⟨c, J, u, d⟩ ⟨c, J, v, d⟩

/-- The next instruction is the take of each lock in whose queue the thread stands without holding it. -/
def Unhurried (img : S.SImage) (σ : Sight) : Prop :=
  ∀ l, (∃ r, img.ann σ.t.rip = some (.acquire l r)) ∨ σ.stand l = .out ∨ σ.stand l = .holds

/-- The lines behind `u` that show nothing come to one that waits for context `c`. -/
def Joining (u : Mid) (c : Nat) : Prop := ∃ R B L x on k K,
  Relation.ReflTransGen Hush u ⟨R, B, L, .atom (.more (.join x) on) k, K, false⟩ ∧ c = R.num x

/-- What the threads of a program tell: each is on the way of its lines behind what it told; what shows is a step of the
    lines behind those that show nothing, and no thread shows anything while it waits for a lock; a started thread
    tells its context from the first line on; and only context 0 waits for another one, and holds no lock then. -/
def Cast.trail (Z : Cast) (img : S.SImage) (os : S.Os) (W : Sites) : Trail Tale where
  there g _ σ := ∃ v p, Relation.ReflTransGen Hush g.line v ∧ Z.On W os g.ctx g.kids v g.due p σ
  link g σ w τ g' := ∃ v, Relation.ReflTransGen Hush g.line v ∧ Z.Acts img W σ τ w { g with line := v } g' ∧
    Unhurried img σ
  born _ σ _ τ g' := ∃ e, Z.mem e ∧ e ≠ 0 ∧ Asks img σ none 3 (Z.entry e) ∧ τ.t.entry = (Z.entry e, 0) ∧ g' = Z.start e
  still g a := Z.May g a
  waits g σ := g.ctx = 0 ∧ (∀ l, σ.stand l = .out) ∧ img.ann σ.t.rip = some (.join .rcx) ∧ σ.t.reg .rcx ≠ 0 ∧
    g.due = .no ∧ Joining g.line (σ.t.reg .rcx)

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {W : Sites} {c k : Nat} {J : List Nat} {d d' : Due}
  {p : Pt} {σ τ : Sight} {u v v' : Mid} {w : How} {L : List (Nat × Nat)} {i : S.SInstr} {m : Option S.SOp}
  {S' : S.Ledger.Walk Tale → Sight → Prop}

/-- Thread `k`, which told `g`, can go on as the lines of the program say. -/
abbrev Cast.Can (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (W : Sites) (g : Tale) (k : Nat) (σ : Sight) :
    Prop := S.Ledger.Safe img os hw W (Z.trail img os W) ⟨g, k⟩ σ

/-- The next instruction of thread `k`, which told `g`, leads into `S'`. -/
abbrev Cast.Goes (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (W : Sites)
    (S' : S.Ledger.Walk Tale → Sight → Prop) (g : Tale) (k : Nat) (σ : Sight) : Prop :=
  S.Ledger.Goes img os hw W (Z.trail img os W) S' ⟨g, k⟩ σ

/-- Every thread of context `c` at the lines `u` is one of `S'`, also where it told less: the lines in between show
    nothing. -/
def Cast.Fed (Z : Cast) (os : S.Os) (W : Sites) (S' : S.Ledger.Walk Tale → Sight → Prop) (c : Nat) (u : Mid) (d : Due)
    (p : Pt) : Prop :=
  ∀ ⦃J u₁ σ k⦄, Relation.ReflTransGen Hush u₁ u → Z.At W os c J u d p σ → S' ⟨⟨c, J, u₁, d⟩, k⟩ σ

/-- What the image of the program shows where the lines of context `c` are. -/
theorem Cast.Tends.shows (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ)
    (hi : (Z.img c).code p.rip = some (i, m)) : img.code σ.t.rip = some i ∧ img.ann σ.t.rip = m := by
  rw [h.rip]
  exact O.code c hc _ _ hi

theorem Cast.Tends.bears {o : S.SOp} (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ)
    (hi : (Z.img c).code p.rip = some (i, some o)) (hs : i ≠ .syscall) : Bears img σ o :=
  let ⟨h1, h2⟩ := h.shows O hc hi
  ⟨h2, fun h3 => hs (Option.some.inj (h1.symm.trans h3))⟩

theorem Cast.Tends.asks {n a : Nat} (O : Z.Ok img os hw W) (hc : Z.mem c) (h : Z.Tends os c L p σ)
    (hi : (Z.img c).code p.rip = some (.syscall, m)) (h1 : p.reg .rax = n) (h2 : p.reg .rdi = a) : Asks img σ m n a :=
  let ⟨h3, h4⟩ := h.shows O hc hi
  ⟨h3, h4, (congrFun h.reg _).trans h1, (congrFun h.reg _).trans h2⟩

/-- A context on the way of its lines, behind what its thread told, is safe. -/
theorem Cast.Way.there (h : Z.Way c v d p) : Z.Fed os W (S.Ledger.Safe img os hw W (Z.trail img os W)) c v d p :=
  fun _ _ _ _ hu h1 => S.Ledger.Safe.there ⟨v, p, hu, h1, h⟩

/-- A thread between two lines stands out of the queue of each lock, or holds it. -/
theorem Cast.Keeps.stands {H : Nat → Option Nat} (h : Z.Keeps W c J H σ) (l : Nat) {P : Prop} :
    P ∨ σ.stand l = .out ∨ σ.stand l = .holds := by
  have key := h.keys l
  cases h1 : H l with
  | none => exact .inr (.inl (key.out h1))
  | some r => exact .inr (.inr (key.held r h1).2.2)

theorem Cast.Keeps.unhurried {H : Nat → Option Nat} (h : Z.Keeps W c J H σ) : Unhurried img σ := fun l => h.stands l

/-- An instruction that shows a step of the lines from `v` to `v'`, behind which the context is at `v'`. -/
theorem Cast.Fed.past (hs : Unhurried img σ) (h : Z.Fed os W S' c v' d' p) (hu : Relation.ReflTransGen Hush u v)
    (ha : Z.Acts img W σ τ w ⟨c, J, v, d⟩ ⟨c, J, v', d'⟩) (hN : Z.Knows c J v') (hc : Z.mem c)
    (hT : Z.Tends os c (d'.rooms v'.rooms) p τ) (hK : Z.Keeps W c J v'.regs.mine τ) :
    (Z.trail img os W).Past img S' ⟨⟨c, J, u, d⟩, k⟩ σ w k τ :=
  .link (g := ⟨c, J, v', d'⟩) ⟨v, hu, ha, hs⟩ fun _ => h .refl ⟨hc, hT, hK, hN⟩

/-- An instruction that shows nothing. -/
theorem Cast.Fed.stay (h : Z.Fed os W S' c v d p) (hs : (Z.trail img os W).Rests img ⟨c, J, u, d⟩ σ)
    (hu : Relation.ReflTransGen Hush u v)
    (hN : Z.Knows c J v) (hc : Z.mem c) (hT : Z.Tends os c (d.rooms v.rooms) p τ) (hK : Z.Keeps W c J v.regs.mine τ) :
    (Z.trail img os W).Past img S' ⟨⟨c, J, u, d⟩, k⟩ σ .on k τ :=
  .rest (k := ⟨_, _⟩) hs (h hu ⟨hc, hT, hK, hN⟩)

/-- A step of the lines no instruction shows. -/
theorem Cast.Fed.hush (h : Z.Fed os W S' c v d p) (hs : Relation.ReflTransGen Hush u v) : Z.Fed os W S' c u d p :=
  fun _ _ _ _ hu h1 => h (hu.trans hs)
    ⟨h1.mem, by rw [show d.rooms v.rooms = _ from congrArg d.rooms (hushes_rooms hs)]; exact h1.tends,
      (hushes_mine hs).symm ▸ h1.keeps, h1.knows.hush hs⟩

end Gabbro.Core.Lang.M0a.OnS
