module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Kind

/-
  The instructions for `lock` and `unlock`, at any address, for any lock and any thread: whoever stands out of the queue
  can run the first and holds the lock behind it (`Kind.lock`), and whoever holds the lock can run the second and is out
  again (`Kind.unlock`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard lockI unlockI slotMem)

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {Γ : Type} {G : Trail Γ}
  {S : Walk Γ → Sight → Prop}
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

/-- What a thread before `lock l` brings: it stands out of the queue of every lock it does not hold, and has room in the order of the locks. -/
structure Ready (W : Sites) (l : Nat) (p : Place) : Prop where
  out : p.stand l = .out
  idle : ∀ l', p.stand l' = .out ∨ p.stand l' = .holds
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

/-- A thread that comes to the loop with its number waits there until it is served, and then is behind it. -/
theorem Kind.wait (K : Kind img os hw W G S) {r : Nat} (ht : Holds img a (lockI y l r a)) (hp : p.at_ = a + 4)
    (h1 : p.reg .rsi = v) (h2 : v < 2 ^ 64) (h3 : p.reg .rdi = 8 * W.turn l) (hs : 8 * W.turn l < 2 ^ 64)
    (h4 : p.stand l = .waits v)
    (h5 : ∀ l', l' ≠ l → p.stand l' = .out ∨ p.stand l' = .holds ∧ W.rank l' < W.rank l)
    (h : Into S k { p with
      at_ := a + 7, reg := put p.reg .rax v, flags := fun _ => True, stand := Function.update p.stand l .turn,
      clean := True }) : Into S k p := by
  let L : Lap := ⟨l, v, a, p⟩
  have hL : L.Good img W S k := by
    refine ⟨⟨y, r, ht⟩, h1, h2, h3, hs, h4, h5, K.from_ ?_⟩
    obtain ⟨c1, c2⟩ := ht.at_ (p := L.served) (i := 6) rfl rfl
    refine .jcc c1 c2 ?_ ?_
    · rintro τ h6
      obtain ⟨h7, h8⟩ := h6.flags
      rw [show _ = _ from h7, flags_same] at h8
      cases h8
    · exact fun τ h6 => h τ
        ⟨h6.rip, h6.buf, h6.reg, trivial, h6.own, h6.val, h6.stand, h6.clean, h6.alone, h6.deal⟩
  obtain ⟨c1, c2⟩ := ht.at_ (p := p) (i := 4) rfl hp
  refine K.from_ (.movRR c1 c2 fun σ hσ => K.loop ⟨L, hL, .inr (.inl ?_)⟩)
  refine ⟨hσ.rip.trans ?_, hσ.buf, hσ.reg.trans ?_, trivial, hσ.own, hσ.val, hσ.stand, hσ.clean, hσ.alone, hσ.deal⟩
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
theorem Next.lock (K : Kind img os hw W G S) (hy : Seats W y l) (hp : Holds img p.at_ (lockI y l (W.rank l) p.at_)) (h1 : Ready W l p)
    (h : ∀ u q, u.at_ = p.at_ + 7 → u.stand = Function.update p.stand l .turn → Took W l p q →
        Passes img G S k u q) : Next img os hw W G S k p := by
  refine .movRI (hp 0 _ rfl).1 (hp 0 _ rfl).2 (K.from_ ?_)
  refine .movRI (hp 1 _ rfl).1 (hp 1 _ rfl).2 (K.from_ ?_)
  generalize e0 : put (put p.reg .rdi (8 * y.next l)) .rsi 1 = r₁
  have a1 : r₁ .rdi = 8 * W.next l := by rw [← e0, hy.next]; exact put_apart nofun (put_word hy.room.1)
  have a2 : r₁ .rsi = 1 := e0 ▸ put_word (small_word (by decide))
  have a3 : ∀ c, c ≠ .rsi → c ≠ .rdi → r₁ c = p.reg c := fun c c1 c2 => e0 ▸ put_apart c1 (put_other c2)
  refine .enter (l := l) (hp 2 _ rfl).1 (addr_zero a1 hy.room.1) a2 h1.out (hp 2 _ rfl).2 fun v hv =>
    K.from_ ?_
  refine .movRI (hp 3 _ rfl).1 (hp 3 _ rfl).2 ?_
  generalize e1 : put (put r₁ .rsi v) .rdi (8 * y.turn l) = r₂
  have c1 : r₂ .rsi = v := by rw [← e1]; exact put_apart nofun (put_word hv)
  have c0 : r₂ .rdi = 8 * W.turn l := by rw [← e1, hy.turn]; exact put_word hy.room.2
  have c2 : ∀ c, c ≠ .rsi → c ≠ .rdi → r₂ c = p.reg c :=
    fun c d1 d2 => e1 ▸ put_apart d2 (put_apart d1 (a3 c d1 d2))
  refine K.wait (l := l) (v := v) hp rfl c1 hv c0 hy.room.2 (Function.update_self ..) (fun l' hl => ?_) (K.from_ ?_)
  · have h2 : Function.update p.stand l (.waits v) l' = p.stand l' := Function.update_of_ne hl ..
    show Function.update p.stand l (.waits v) l' = _ ∨ Function.update p.stand l (.waits v) l' = _ ∧ _
    rw [h2]
    exact (h1.idle l').imp_right fun h3 => ⟨h3, h1.order l' h3⟩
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

theorem Kind.lock (K : Kind img os hw W G S) (hy : Seats W y l) (hp : Holds img p.at_ (lockI y l (W.rank l) p.at_)) (h1 : Ready W l p)
    (h : ∀ u q, u.at_ = p.at_ + 7 → u.stand = Function.update p.stand l .turn → Took W l p q →
        Passes img G S k u q) : Into S k p :=
  K.from_ (.lock K hy hp h1 h)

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
theorem Next.unlock (K : Kind img os hw W G S) (hy : Seats W y l) (hp : Holds img p.at_ (unlockI y l)) (h1 : p.stand l = .holds)
    (h2 : ∀ b, W.keeps l b → p.own b) (h : ∀ u q, u.at_ = p.at_ + 2 → u.own = p.own → u.val = p.val →
        u.stand = p.stand →
      Left W l p q → Passes img G S k u q) :
    Next img os hw W G S k p := by
  refine .movRI (hp 0 _ rfl).1 (hp 0 _ rfl).2 (K.from_ ?_)
  refine .movRI (hp 1 _ rfl).1 (hp 1 _ rfl).2 (K.from_ ?_)
  have a1 : put (put p.reg .rcx (8 * y.turn l)) .rax 1 .rcx = 8 * W.turn l := by
    rw [hy.turn]
    exact put_apart nofun (put_word hy.room.2)
  have a2 : put (put p.reg .rcx (8 * y.turn l)) .rax 1 .rax = 1 := put_word (small_word (by decide))
  refine .leave (l := l) (hp 2 _ rfl).1 (addr_zero a1 hy.room.2) a2
    (hp 2 _ rfl).2 h1 h2 fun v hv => h _ _ rfl rfl rfl rfl ?_
  exact ⟨rfl, fun c c1 c2 => put_apart c1 (put_apart c1 (put_other c2)), fun b => Iff.rfl, rfl, rfl, id, trivial, rfl,
    fun h => put_small (put_small (put_small h))⟩

theorem Kind.unlock (K : Kind img os hw W G S) (hy : Seats W y l) (hp : Holds img p.at_ (unlockI y l)) (h1 : p.stand l = .holds)
    (h2 : ∀ b, W.keeps l b → p.own b) (h : ∀ u q, u.at_ = p.at_ + 2 → u.own = p.own → u.val = p.val →
        u.stand = p.stand →
      Left W l p q → Passes img G S k u q) : Into S k p :=
  K.from_ (.unlock K hy hp h1 h2 h)

end Gabbro.Core.S.Ledger
