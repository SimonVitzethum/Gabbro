module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Rules
public import Core.Lang.M0a.Image.Threads

/-
  The instructions for `lock` and `unlock`, at any address, for any lock and any thread: whoever stands out of the queue
  can run the first and holds the lock behind it (`From.lock`), and whoever holds the lock can run the second and is out
  again (`From.unlock`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard lockI unlockI slotMem)

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {Γ : Type} {G : Trail Γ}
  {y : Yard} {k : Walk Γ} {p q : Place}
  {i l m n a v w : Nat}

/-- The addresses of private memory are words. -/
def Low (y : Yard) : Prop := y.base + 2 ^ 28 ≤ 2 ^ 61

/-- The words the templates use for lock `l` are those of the lock. -/
structure Seats (W : Sites) (y : Yard) (l : Nat) : Prop where
  next : y.next l = W.next l
  turn : y.turn l = W.turn l
  room : 8 * W.next l < 2 ^ 64 ∧ 8 * W.turn l < 2 ^ 64

/-- They fit it: private memory holds none of its words and nothing it keeps. -/
structure Fits (W : Sites) (y : Yard) (l : Nat) : Prop where
  high : Low y
  seats : Seats W y l
  keeps : ∀ i b, i < 2 ^ 28 → InWord (y.word i) b → ¬ W.keeps l b
  clear : ∀ i, i < 2 ^ 28 → ¬ W.Word l (y.word i)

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

/-- What a thread before `lock l` brings: it stands out of the queue, and has room in the order of the locks. -/
structure Ready (W : Sites) (l : Nat) (p : Place) : Prop where
  out : p.stand l = .out
  order : ∀ l', p.stand l' = .holds → W.rank l' < W.rank l

/-- The place behind the instructions for `lock l`. -/
structure Took (W : Sites) (l : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 8
  reg : ∀ c, c ≠ .rax → c ≠ .rsi → c ≠ .rdi → q.reg c = p.reg c
  own : ∀ b, q.own b ↔ W.keeps l b ∨ p.own b
  val : ∀ b, p.own b → q.val b = p.val b
  stand : q.stand = Function.update p.stand l .holds
  alone : p.alone → q.alone
  clean : q.clean
  deal : q.deal = p.deal
  words : (∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64

/-- While a thread waits, it goes round the three instructions of the loop: at the first with anything in `rax`, at the
    second with its number, at the third with the flags of what it saw. -/
theorem From.wait {r : Nat} (ht : Holds img a (lockI y l r a)) (hp : p.at_ = a + 4) (h1 : p.reg .rsi = v)
    (h2 : v < 2 ^ 64) (h3 : p.reg .rdi = 8 * W.turn l) (hs : 8 * W.turn l < 2 ^ 64) (h4 : p.stand l = .waits v)
    (h : From img os hw W G k { p with
      at_ := a + 7, reg := put p.reg .rax v, flags := fun _ => True, stand := Function.update p.stand l .turn,
      clean := True }) : From img os hw W G k p := by
  let A : Nat → Place := fun x => { p with at_ := a + 4, reg := put p.reg .rax x, flags := fun _ => True }
  let B : Place := { p with at_ := a + 5, reg := put p.reg .rax v, flags := fun _ => True }
  let C : Nat → Place := fun u =>
    { p with at_ := a + 6, reg := put p.reg .rax u, flags := (· = cmpFlags v u), clean := True }
  let D : Place := { p with
    at_ := a + 6, reg := put p.reg .rax v, flags := (· = cmpFlags v v),
    stand := Function.update p.stand l .turn, clean := True }
  let Q : Walk Γ → Sight → Prop := fun j τ => j = k ∧
    ((∃ x, Meets τ (A x)) ∨ Meets τ B ∨ ∃ u, u ≠ v ∧ u < 2 ^ 64 ∧ Meets τ (C u))
  have twice : ∀ x y, put (put p.reg .rax x) .rax y = put p.reg .rax y := fun x y => by
    funext q
    by_cases hq : q = .rax
    · rw [hq, put_same, put_same]
    · rw [put_other hq, put_other hq, put_other hq]
  have g0 : ∀ x, put p.reg .rax x .rsi = v := fun x => (put_other (by exact nofun)).trans h1
  have g2 : put p.reg .rax v .rdi = 8 * W.turn l := (put_other (by exact nofun)).trans h3
  obtain ⟨c1, c2⟩ := ht.at_ (p := p) (i := 4) rfl hp
  refine .of (.movRR c1 c2 fun σ hσ =>
    Safe.turning (Q := Q) (fun j τ hτ _ => ?_) ⟨rfl, .inr (.inl ?_)⟩)
  · obtain ⟨rfl, ⟨x, hτ⟩ | hτ | ⟨u, hu, hlt, hτ⟩⟩ := hτ
    · obtain ⟨c1, c2⟩ := ht.at_ (p := A x) (i := 4) rfl rfl
      refine Next.movRR c1 c2 (fun τ' h5 => .inl ⟨rfl, .inr (.inl ?_)⟩) τ hτ
      refine ⟨h5.rip, h5.buf, h5.reg.trans ?_, h5.flags, h5.own, h5.val, h5.stand, h5.clean, h5.alone, h5.deal⟩
      show put (put p.reg .rax x) .rax (put p.reg .rax x .rsi) = put p.reg .rax v
      rw [twice, g0]
    · obtain ⟨c1, c2⟩ := ht.at_ (p := B) (i := 5) rfl rfl
      refine Next.look (l := l) (v := v) c1 c2 (addr_zero g2 hs)
        (show put p.reg .rax v .rax = v from put_same.trans (word_id h2)) (g0 v) h2 h4 ?_ ?_ τ hτ
      · refine fun τ' h5 => .inr ?_
        refine Safe.of ?_
        change Meets τ' D at h5
        obtain ⟨c1, c2⟩ := ht.at_ (p := D) (i := 6) rfl rfl
        refine Next.jcc c1 c2 ?_ ?_ τ' h5
        · rintro τ'' h6
          obtain ⟨h7, h8⟩ := h6.flags
          rw [show _ = _ from h7, flags_same] at h8
          cases h8
        · exact fun τ'' h6 => h τ''
            ⟨h6.rip, h6.buf, h6.reg, trivial, h6.own, h6.val, h6.stand, h6.clean, h6.alone, h6.deal⟩
      · refine fun u hu hlt τ' h5 => .inl ⟨rfl, .inr (.inr ⟨u, hu, hlt, ?_⟩)⟩
        exact ⟨h5.rip, h5.buf, h5.reg.trans (twice v u), h5.flags, h5.own, h5.val, h5.stand, h5.clean, h5.alone,
          h5.deal⟩
    · obtain ⟨c1, c2⟩ := ht.at_ (p := C u) (i := 6) rfl rfl
      refine Next.jcc c1 c2 (fun τ' h6 => .inl ⟨rfl, .inl ⟨u, h6.rip, h6.buf, h6.reg, trivial, h6.own,
        h6.val, h6.stand, fun _ => h6.clean trivial, h6.alone, h6.deal⟩⟩) (fun τ' h6 => ?_) τ hτ
      obtain ⟨h7, h8⟩ := h6.flags
      rw [show _ = _ from h7, flags_other hu h2 hlt] at h8
      cases h8
  · refine ⟨hσ.rip.trans ?_, hσ.buf, hσ.reg.trans ?_, trivial, hσ.own, hσ.val, hσ.stand, hσ.clean, hσ.alone, hσ.deal⟩
    · show p.at_ + 1 = a + 5
      rw [hp]
    · show put p.reg .rax (p.reg .rsi) = put p.reg .rax v
      rw [h1]

theorem put_apart {r : GReg → Nat} {d c : GReg} {v x : Nat} (h : c ≠ d) (h1 : r c = x) : put r d v c = x :=
  (put_other h).trans h1

theorem put_word {r : GReg → Nat} {d : GReg} {v : Nat} (h : v < 2 ^ 64) : put r d v d = v := put_same.trans (word_id h)

/-- A store leaves the other words as they are. -/
theorem store_apart {val : Bytes} (h : w ≠ n) : wordOf (storeWord val n v) w = wordOf val w := wordOf_other h

/-- **The instructions for `lock` take the lock**, for any lock, any thread and any number of others. The last one, at
    the place `u`, shows it. -/
theorem Next.lock (hy : Seats W y l) (hp : Holds img p.at_ (lockI y l (W.rank l) p.at_)) (h1 : Ready W l p)
    (h : ∀ u q, u.at_ = p.at_ + 7 → u.stand = Function.update p.stand l .turn → Took W l p q →
        Passes img G (Safe img os hw W G) k u q) : Next img os hw W G (Safe
        img os hw W G) k p := by
  refine .movRI (hp 0 _ rfl).1 (hp 0 _ rfl).2 (From.of ?_)
  refine .movRI (hp 1 _ rfl).1 (hp 1 _ rfl).2 (From.of ?_)
  generalize e0 : put (put p.reg .rdi (8 * y.next l)) .rsi 1 = r₁
  have a1 : r₁ .rdi = 8 * W.next l := by rw [← e0, hy.next]; exact put_apart nofun (put_word hy.room.1)
  have a2 : r₁ .rsi = 1 := e0 ▸ put_word (small_word (by decide))
  have a3 : ∀ c, c ≠ .rsi → c ≠ .rdi → r₁ c = p.reg c := fun c c1 c2 => e0 ▸ put_apart c1 (put_other c2)
  refine .enter (l := l) (hp 2 _ rfl).1 (addr_zero a1 hy.room.1) a2 h1.out (hp 2 _ rfl).2 fun v hv =>
    From.of ?_
  refine .movRI (hp 3 _ rfl).1 (hp 3 _ rfl).2 ?_
  generalize e1 : put (put r₁ .rsi v) .rdi (8 * y.turn l) = r₂
  have c1 : r₂ .rsi = v := by rw [← e1]; exact put_apart nofun (put_word hv)
  have c0 : r₂ .rdi = 8 * W.turn l := by rw [← e1, hy.turn]; exact put_word hy.room.2
  have c2 : ∀ c, c ≠ .rsi → c ≠ .rdi → r₂ c = p.reg c :=
    fun c d1 d2 => e1 ▸ put_apart d2 (put_apart d1 (a3 c d1 d2))
  refine From.wait (l := l) (v := v) hp rfl c1 hv c0 hy.room.2 (Function.update_self ..) (From.of ?_)
  refine .take (l := l) (hp 7 _ rfl).1 (hp 7 _ rfl).2 (Function.update_self ..) (fun l' h2 => ?_)
    fun val hval => h _ _ rfl (Function.update_idem ..) ?_
  · by_cases hl : l' = l
    · rw [hl] at h2
      cases (Function.update_self ..).symm.trans h2
    · exact h1.order l' ((Function.update_of_ne hl ..).symm.trans ((Function.update_of_ne hl ..).symm.trans h2))
  · refine ⟨rfl, fun c d1 d2 d3 => put_apart d1 (put_apart d1 (c2 c d2 d3)), fun b => Iff.rfl, hval, ?_, id, trivial,
      rfl, fun h => put_small (put_small (e1 ▸ put_small (put_small (e0 ▸ put_small (put_small h)))))⟩
    show Function.update (Function.update (Function.update p.stand l _) l _) l _ = _
    rw [Function.update_idem, Function.update_idem]

theorem From.lock (hy : Seats W y l) (hp : Holds img p.at_ (lockI y l (W.rank l) p.at_)) (h1 : Ready W l p)
    (h : ∀ u q, u.at_ = p.at_ + 7 → u.stand = Function.update p.stand l .turn → Took W l p q →
        Passes img G (Safe img os hw W G) k u q) : From img os hw W G k p :=
  .of (.lock hy hp h1 h)

/-- The place behind the instructions for `unlock l`. -/
structure Left (W : Sites) (l : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 3
  reg : ∀ c, c ≠ .rax → c ≠ .rcx → q.reg c = p.reg c
  own : ∀ b, q.own b ↔ ¬ W.keeps l b ∧ p.own b
  val : q.val = p.val
  stand : q.stand = Function.update p.stand l .out
  alone : p.alone → q.alone
  clean : q.clean
  deal : q.deal = p.deal
  words : (∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64

/-- **The instructions for `unlock` leave the lock**: from then on the thread no longer owns what the lock keeps. The
    last one, at the place `u`, shows it. -/
theorem Next.unlock (hy : Seats W y l) (hp : Holds img p.at_ (unlockI y l)) (h1 : p.stand l = .holds)
    (h2 : ∀ b, W.keeps l b → p.own b) (h : ∀ u q, u.at_ = p.at_ + 2 → u.own = p.own → u.val = p.val →
        u.stand = p.stand →
      Left W l p q → Passes img G (Safe img os hw W G) k u q) :
    Next img os hw W G (Safe img os hw W G) k p := by
  refine .movRI (hp 0 _ rfl).1 (hp 0 _ rfl).2 (From.of ?_)
  refine .movRI (hp 1 _ rfl).1 (hp 1 _ rfl).2 (From.of ?_)
  have a1 : put (put p.reg .rcx (8 * y.turn l)) .rax 1 .rcx = 8 * W.turn l := by
    rw [hy.turn]
    exact put_apart nofun (put_word hy.room.2)
  have a2 : put (put p.reg .rcx (8 * y.turn l)) .rax 1 .rax = 1 := put_word (small_word (by decide))
  refine .leave (l := l) (hp 2 _ rfl).1 (addr_zero a1 hy.room.2) a2
    (hp 2 _ rfl).2 h1 h2 fun v hv => h _ _ rfl rfl rfl rfl ?_
  exact ⟨rfl, fun c c1 c2 => put_apart c1 (put_apart c1 (put_other c2)), fun b => Iff.rfl, rfl, rfl, id, trivial, rfl,
    fun h => put_small (put_small (put_small h))⟩

theorem From.unlock (hy : Seats W y l) (hp : Holds img p.at_ (unlockI y l)) (h1 : p.stand l = .holds)
    (h2 : ∀ b, W.keeps l b → p.own b) (h : ∀ u q, u.at_ = p.at_ + 2 → u.own = p.own → u.val = p.val →
        u.stand = p.stand →
      Left W l p q → Passes img G (Safe img os hw W G) k u q) : From img os hw W G k p :=
  .of (.unlock hy hp h1 h2 h)

end Gabbro.Core.S.Ledger
