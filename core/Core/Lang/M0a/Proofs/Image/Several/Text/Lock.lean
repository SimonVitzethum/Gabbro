module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Rules
public import Core.Lang.M0a.Image.Threads

/-
  The instructions for `lock` and `unlock`, at any address, for any lock and any thread: whoever stands out of the queue
  with a node of its own can run the first and holds the lock behind it (`From.lock`), and whoever holds the lock can
  run the second and is out again, with the node before (`From.unlock`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard lockI unlockI slotMem)

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {y : Yard} {k : Nat} {p q : Place}
  {i l m n a v w : Nat}

/-- The addresses of private memory are words. -/
def Low (y : Yard) : Prop := y.base + 2 ^ 28 ≤ 2 ^ 61

/-- The words the templates use for lock `l` fit it: private memory holds none of its nodes, not its tail and nothing
    it keeps. -/
structure Fits (W : Sites) (y : Yard) (l : Nat) : Prop where
  high : Low y
  tail : y.tail l = W.tail l
  room : 8 * W.tail l < 2 ^ 64
  node : y.node l < 2 ^ 28
  before : y.before l < 2 ^ 28
  apart : y.node l ≠ y.before l
  clear : ∀ i, i < 2 ^ 28 → ¬ W.node l (y.word i)
  keeps : ∀ i b, i < 2 ^ 28 → InWord (y.word i) b → ¬ W.keeps l b
  tails : ∀ i, i < 2 ^ 28 → y.word i ≠ W.tail l

/-- The two words of private memory that `lock l` and `unlock l` use fit it. -/
structure Seats (W : Sites) (y : Yard) (l : Nat) : Prop where
  high : Low y
  tail : y.tail l = W.tail l
  room : 8 * W.tail l < 2 ^ 64
  node : y.node l < 2 ^ 28
  before : y.before l < 2 ^ 28
  apart : y.node l ≠ y.before l
  clear : ¬ W.node l (y.word (y.before l))
  keeps : ∀ b, InWord (y.word (y.node l)) b → ¬ W.keeps l b

theorem Fits.seats (h : Fits W y l) : Seats W y l :=
  ⟨h.high, h.tail, h.room, h.node, h.before, h.apart, h.clear _ h.before, fun b => h.keeps _ b h.node⟩

theorem slot_addr (hy : Low y) (h : p.reg .rbp = 8 * y.base) (hi : i < 2 ^ 28) :
    p.addr (slotMem i) = 8 * y.word i := by
  show word (p.reg .rbp + 8 * i) = 8 * (y.base + i)
  rw [h, ← Nat.mul_add]
  refine word_id (Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_left (by decide : 0 < 8)).mpr
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) hy)) (Nat.le_of_eq all_words))

theorem Low.word (hy : Low y) : 8 * y.base < 2 ^ 64 :=
  Nat.lt_of_lt_of_le ((Nat.mul_lt_mul_left (by decide : 0 < 8)).mpr
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos 28)) hy)) (Nat.le_of_eq all_words)

theorem word_one (h : y.word i = y.word m) : i = m := Nat.add_left_cancel h

/-- The thread owns word `i` of private memory, which holds `v`. -/
structure Slot (y : Yard) (p : Place) (i v : Nat) : Prop where
  own : ∀ b, InWord (y.word i) b → p.own b
  val : wordOf p.val (y.word i) = v

/-- What a thread before `lock l` brings: private memory with the address of its node `m`, and room in the order of the
    locks. -/
structure Ready (W : Sites) (y : Yard) (l m : Nat) (p : Place) : Prop where
  base : p.reg .rbp = 8 * y.base
  zero : p.reg .r8 = 0
  node : Slot y p (y.node l) (8 * m)
  before : ∀ b, InWord (y.word (y.before l)) b → p.own b
  small : 8 * m < 2 ^ 64
  is : W.node l m
  own : ∀ b, InWord m b → p.own b
  out : p.stand l = .out
  order : ∀ l' m' n', p.stand l' = .holds m' n' → W.rank l' < W.rank l

/-- The place behind the instructions for `lock l`; `n` is the node before. -/
structure Took (W : Sites) (y : Yard) (l m n : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 10
  reg : ∀ c, c ≠ .rax → c ≠ .rsi → c ≠ .rdi → q.reg c = p.reg c
  own : ∀ b, q.own b ↔ W.keeps l b ∨ ¬ InWord m b ∧ p.own b
  val : ∀ b, ¬ InWord m b → ¬ InWord (y.word (y.before l)) b → p.own b → q.val b = p.val b
  before : wordOf q.val (y.word (y.before l)) = 8 * n
  stand : q.stand = Function.update p.stand l (.holds m n)
  alone : p.alone → q.alone
  small : 8 * n < 2 ^ 64
  is : W.node l n
  clean : q.clean
  deal : q.deal = p.deal
  words : (∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64

/-- While a thread waits, it goes round the three instructions of the loop: at the first with anything in `rax`, at the
    second with zero, at the third with the flags of what it saw. -/
theorem From.wait {r : Nat} (ht : Holds img a (lockI y l r a)) (hp : p.at_ = a + 6) (h1 : p.reg .rsi = 8 * n)
    (h2 : 8 * n < 2 ^ 64) (h3 : p.reg .r8 = 0) (h4 : p.stand l = .waits m n)
    (h : From img os hw W G k { p with
      at_ := a + 9, reg := put p.reg .rax 0, flags := fun _ => True, stand := Function.update p.stand l (.turn m n),
      clean := True }) : From img os hw W G k p := by
  let A : Nat → Place := fun x => { p with at_ := a + 6, reg := put p.reg .rax x, flags := fun _ => True }
  let B : Place := { p with at_ := a + 7, reg := put p.reg .rax 0, flags := fun _ => True }
  let C : Nat → Place := fun v =>
    { p with at_ := a + 8, reg := put p.reg .rax v, flags := (· = cmpFlags 0 v), clean := True }
  let D : Place := { p with
    at_ := a + 8, reg := put p.reg .rax 0, flags := (· = cmpFlags 0 0),
    stand := Function.update p.stand l (.turn m n), clean := True }
  let Q : Nat → Sight → Prop := fun j τ => j = k ∧
    ((∃ x, Meets τ (A x)) ∨ Meets τ B ∨ ∃ v, v ≠ 0 ∧ v < 2 ^ 64 ∧ Meets τ (C v))
  have twice : ∀ x y, put (put p.reg .rax x) .rax y = put p.reg .rax y := fun x y => by
    funext q
    by_cases hq : q = .rax
    · rw [hq, put_same, put_same]
    · rw [put_other hq, put_other hq, put_other hq]
  have g1 : put p.reg .rax 0 .rsi = 8 * n := (put_other (by exact nofun)).trans h1
  have g2 : put p.reg .rax 0 .r8 = 0 := (put_other (by exact nofun)).trans h3
  obtain ⟨c1, c2⟩ := ht.at_ (p := p) (i := 6) rfl hp
  refine .of (.movRI c1 (quiet_at c2) fun σ hσ =>
    Safe.turning (Q := Q) (fun j τ hτ _ => ?_) ⟨rfl, .inr (.inl ?_)⟩)
  · obtain ⟨rfl, ⟨x, hτ⟩ | hτ | ⟨v, hv, hlt, hτ⟩⟩ := hτ
    · obtain ⟨c1, c2⟩ := ht.at_ (p := A x) (i := 6) rfl rfl
      refine Next.movRI c1 (quiet_at c2) (fun τ' h5 => .inl ⟨rfl, .inr (.inl ?_)⟩) τ hτ
      exact ⟨h5.rip, h5.buf, h5.reg.trans (twice x 0), h5.flags, h5.own, h5.val, h5.stand, h5.clean, h5.alone,
        h5.deal⟩
    · obtain ⟨c1, c2⟩ := ht.at_ (p := B) (i := 7) rfl rfl
      refine Next.look (l := l) (m := m) (n := n) c1 (quiet_at c2)
        (addr_zero g1 h2) (show put p.reg .rax 0 .rax = 0 from put_same.trans word_zero)
        g2 h4 ?_ ?_ τ hτ
      · refine fun τ' h5 => .inr ?_
        refine Safe.of ?_
        change Meets τ' D at h5
        obtain ⟨c1, c2⟩ := ht.at_ (p := D) (i := 8) rfl rfl
        refine Next.jcc c1 (quiet_at c2) ?_ ?_ τ' h5
        · rintro τ'' h6
          obtain ⟨h7, h8⟩ := h6.flags
          rw [show _ = _ from h7, flags_same] at h8
          cases h8
        · exact fun τ'' h6 => h τ''
            ⟨h6.rip, h6.buf, h6.reg, trivial, h6.own, h6.val, h6.stand, h6.clean, h6.alone, h6.deal⟩
      · refine fun v hv hlt τ' h5 => .inl ⟨rfl, .inr (.inr ⟨v, hv, hlt, ?_⟩)⟩
        exact ⟨h5.rip, h5.buf, h5.reg.trans (twice 0 v), h5.flags, h5.own, h5.val, h5.stand, h5.clean, h5.alone,
          h5.deal⟩
    · obtain ⟨c1, c2⟩ := ht.at_ (p := C v) (i := 8) rfl rfl
      refine Next.jcc c1 (quiet_at c2) (fun τ' h6 => .inl ⟨rfl, .inl ⟨v, h6.rip, h6.buf, h6.reg, trivial, h6.own,
        h6.val, h6.stand, fun _ => h6.clean trivial, h6.alone, h6.deal⟩⟩) (fun τ' h6 => ?_) τ hτ
      obtain ⟨h7, h8⟩ := h6.flags
      rw [show _ = _ from h7, flags_other hv hlt] at h8
      cases h8
  · refine ⟨hσ.rip.trans ?_, hσ.buf, hσ.reg, trivial, hσ.own, hσ.val, hσ.stand, hσ.clean, hσ.alone, hσ.deal⟩
    show p.at_ + 1 = a + 7
    rw [hp]

theorem put_apart {r : GReg → Nat} {d c : GReg} {v x : Nat} (h : c ≠ d) (h1 : r c = x) : put r d v c = x :=
  (put_other h).trans h1

theorem put_word {r : GReg → Nat} {d : GReg} {v : Nat} (h : v < 2 ^ 64) : put r d v d = v := put_same.trans (word_id h)

/-- A store leaves the other words as they are. -/
theorem store_apart {val : Bytes} (h : w ≠ n) : wordOf (storeWord val n v) w = wordOf val w := wordOf_other h

/-- **The instructions for `lock` take the lock**, for any lock, any thread and any number of others. -/
theorem Next.lock (hy : Seats W y l) (hp : Holds img p.at_ (lockI y l (W.rank l) p.at_)) (h1 : Ready W y l m p)
    (h : ∀ n q, Took W y l m n p q → From img os hw W G k q) : Next img os hw W (Safe img os hw W G) k p := by
  have mb : m ≠ y.word (y.before l) := fun h2 => hy.clear (h2 ▸ h1.is)
  refine .load (w := y.word (y.node l)) (hp 0 _ rfl).1 (quiet_at (hp 0 _ rfl).2)
    (slot_addr hy.high h1.base hy.node) h1.node.own (From.of ?_)
  rw [h1.node.val]
  refine .movRI (hp 1 _ rfl).1 (quiet_at (hp 1 _ rfl).2) (From.of ?_)
  generalize e0 : put (put p.reg .rsi (8 * m)) .rax 1 = r₁
  have a1 : r₁ .rsi = 8 * m := by rw [← e0]; exact put_apart nofun (put_word h1.small)
  have a2 : r₁ .rax = 1 := e0 ▸ put_word (small_word (by decide))
  have a3 : ∀ c, c ≠ .rax → c ≠ .rsi → r₁ c = p.reg c := fun c c1 c2 => e0 ▸ put_apart c1 (put_other c2)
  refine .store (w := m) (hp 2 _ rfl).1 (quiet_at (hp 2 _ rfl).2) (addr_zero (v := 8 * m) a1 h1.small) h1.own
    (From.of ?_)
  refine .movRI (hp 3 _ rfl).1 (quiet_at (hp 3 _ rfl).2) (From.of ?_)
  have b1 : put r₁ .rdi (8 * y.tail l) .rdi = 8 * W.tail l := by rw [hy.tail]; exact put_word (hy.room)
  have b2 : put r₁ .rdi (8 * y.tail l) .rsi = 8 * m := put_apart nofun a1
  refine .enter (l := l) (m := m) (hp 4 _ rfl).1 (quiet_at (hp 4 _ rfl).2) (addr_zero b1 (hy.room))
    b2 h1.small h1.out h1.is h1.own ?_ fun n hn hlt => From.of ?_
  · show wordOf (storeWord p.val m (r₁ .rax)) m ≠ 0
    rw [a2, wordOf_store (small_word (by decide))]
    exact nofun
  generalize e1 : put (put r₁ .rdi (8 * y.tail l)) .rsi (8 * n) = r₂
  have c1 : r₂ .rsi = 8 * n := e1 ▸ put_word hlt
  have c2 : ∀ c, c ≠ .rax → c ≠ .rsi → c ≠ .rdi → r₂ c = p.reg c :=
    fun c d1 d2 d3 => e1 ▸ put_apart d2 (put_apart d3 (a3 c d1 d2))
  refine .store (w := y.word (y.before l)) (hp 5 _ rfl).1 (quiet_at (hp 5 _ rfl).2)
    (slot_addr hy.high ((c2 .rbp nofun nofun nofun).trans h1.base) hy.before)
    (fun b hb => ⟨fun h2 => mb (word_same h2 hb), h1.before b hb⟩) ?_
  refine From.wait (l := l) (m := m) (n := n) hp rfl c1 hlt ((c2 .r8 nofun nofun nofun).trans h1.zero)
    (Function.update_self ..) (From.of ?_)
  refine .take (l := l) (m := m) (n := n) (hp 9 _ rfl).1 (hp 9 _ rfl).2 (Function.update_self ..)
    (fun l' m' n' h2 => ?_) fun val hval => h n _ ?_
  · by_cases hl : l' = l
    · rw [hl] at h2
      cases (Function.update_self ..).symm.trans h2
    · exact h1.order l' m' n' ((Function.update_of_ne hl ..).symm.trans
        ((Function.update_of_ne hl ..).symm.trans h2))
  · refine ⟨rfl, fun c d1 d2 d3 => put_apart d1 (put_apart d1 (c2 c d1 d2 d3)), fun b => Iff.rfl,
      fun b h2 h3 h4 => ?_, ?_, ?_, id, hlt, hn, trivial, rfl,
      fun h => put_small (put_small (e1 ▸ put_small (put_small (e0 ▸ put_small (put_small h)))))⟩
    · exact (hval b ⟨h2, h4⟩).trans ((if_neg h3).trans (if_neg h2))
    · refine (read64_congr fun b d1 d2 => hval b
        ⟨fun h2 => mb (word_same h2 ⟨d1, d2⟩), h1.before b ⟨d1, d2⟩⟩).trans ?_
      show wordOf (storeWord _ (y.word (y.before l)) (r₂ .rsi)) (y.word (y.before l)) = 8 * n
      rw [c1, wordOf_store hlt]
    · show Function.update (Function.update (Function.update p.stand l _) l _) l _ = _
      rw [Function.update_idem, Function.update_idem]

theorem From.lock (hy : Seats W y l) (hp : Holds img p.at_ (lockI y l (W.rank l) p.at_)) (h1 : Ready W y l m p)
    (h : ∀ n q, Took W y l m n p q → From img os hw W G k q) : From img os hw W G k p := .of (.lock hy hp h1 h)

/-- The place behind the instructions for `unlock l`; `n` is the thread's node from here on. -/
structure Left (W : Sites) (y : Yard) (l n : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 5
  reg : ∀ c, c ≠ .rax → c ≠ .rcx → c ≠ .rdx → q.reg c = p.reg c
  fresh : ∀ b, InWord n b → ¬ p.own b
  own : ∀ b, q.own b ↔ InWord n b ∨ ¬ W.keeps l b ∧ p.own b
  val : ∀ b, ¬ InWord (y.word (y.node l)) b → p.own b → ¬ W.keeps l b → q.val b = p.val b
  node : wordOf q.val (y.word (y.node l)) = 8 * n
  stand : q.stand = Function.update p.stand l .out
  alone : p.alone → q.alone
  clean : q.clean
  deal : q.deal = p.deal
  words : (∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64

/-- **The instructions for `unlock` leave the lock**: the thread owns the node before from then on, and no longer what
    the lock keeps. -/
theorem Next.unlock (hy : Seats W y l) (hp : Holds img p.at_ (unlockI y l)) (hb : p.reg .rbp = 8 * y.base)
    (h1 : p.stand l = .holds m n) (h2 : ∀ b, W.keeps l b → p.own b) (h3 : Slot y p (y.node l) (8 * m))
    (h4 : Slot y p (y.before l) (8 * n)) (hm : 8 * m < 2 ^ 64) (hn : 8 * n < 2 ^ 64)
    (h : ∀ q, Left W y l n p q → From img os hw W G k q) : Next img os hw W (Safe img os hw W G) k p := by
  refine .load (w := y.word (y.node l)) (hp 0 _ rfl).1 (quiet_at (hp 0 _ rfl).2)
    (slot_addr hy.high hb hy.node) h3.own (From.of ?_)
  have hb' : put p.reg .rcx (wordOf p.val (y.word (y.node l))) .rbp = 8 * y.base := put_apart nofun hb
  refine .load (w := y.word (y.before l)) (hp 1 _ rfl).1 (quiet_at (hp 1 _ rfl).2)
    (slot_addr hy.high hb' hy.before) h4.own (From.of ?_)
  rw [h3.val, h4.val]
  generalize e0 : put (put p.reg .rcx (8 * m)) .rdx (8 * n) = r₁
  have a1 : r₁ .rcx = 8 * m := by rw [← e0]; exact put_apart nofun (put_word hm)
  have a2 : r₁ .rdx = 8 * n := e0 ▸ put_word hn
  have a3 : ∀ c, c ≠ .rcx → c ≠ .rdx → r₁ c = p.reg c := fun c c1 c2 => e0 ▸ put_apart c2 (put_other c1)
  refine .store (w := y.word (y.node l)) (hp 2 _ rfl).1 (quiet_at (hp 2 _ rfl).2)
    (slot_addr hy.high ((a3 .rbp nofun nofun).trans hb) hy.node) h3.own (From.of ?_)
  refine .movRI (hp 3 _ rfl).1 (quiet_at (hp 3 _ rfl).2) (From.of ?_)
  have a4 : put r₁ .rax 0 .rcx = 8 * m := put_apart nofun a1
  have a5 : put r₁ .rax 0 .rax = 0 := put_same.trans word_zero
  refine .leave (l := l) (m := m) (n := n) (hp 4 _ rfl).1 (addr_zero a4 hm)
    a5 (hp 4 _ rfl).2 h1 h2 fun v val hv hnew hval => h _ ?_
  refine ⟨rfl, fun c c1 c2 c3 => put_apart c1 (put_apart c1 (a3 c c2 c3)), hnew, fun b => Iff.rfl,
    fun b c1 c2 c3 => (hval b c2 c3).trans (if_neg c1), ?_, rfl, id, trivial, rfl,
    fun h => put_small (put_small (e0 ▸ put_small (put_small h)))⟩
  refine (read64_congr fun b c1 c2 => hval b (h3.own b ⟨c1, c2⟩) (hy.keeps b ⟨c1, c2⟩)).trans ?_
  show wordOf (storeWord p.val (y.word (y.node l)) (r₁ .rdx)) (y.word (y.node l)) = 8 * n
  rw [a2, wordOf_store hn]

theorem From.unlock (hy : Seats W y l) (hp : Holds img p.at_ (unlockI y l)) (hb : p.reg .rbp = 8 * y.base)
    (h1 : p.stand l = .holds m n) (h2 : ∀ b, W.keeps l b → p.own b) (h3 : Slot y p (y.node l) (8 * m))
    (h4 : Slot y p (y.before l) (8 * n)) (hm : 8 * m < 2 ^ 64) (hn : 8 * n < 2 ^ 64)
    (h : ∀ q, Left W y l n p q → From img os hw W G k q) : From img os hw W G k p :=
  .of (.unlock hy hp hb h1 h2 h3 h4 hm hn h)

end Gabbro.Core.S.Ledger
