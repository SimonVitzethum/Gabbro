module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Threads
public import Core.Lang.M0a.Proofs.Image.Several.Text.Section

/-
  The instructions that make a lock ready and share it (`From.open_`), those that keep the address of a node
  (`From.home`), and those for `spawn` and `join` (`Next.spawnI`, `Next.joinI`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard openI homeI spawnI joinI slotMem putI cellOf)

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {y : Yard} {k : Nat} {p q : Place} {Q : Nat → Prop}
  {R : (Nat → Prop) → Bytes → Prop} {K : Kid} {c f j l m r s : Nat}

/-- **The only thread makes a lock ready and shares it**; it no longer owns the lock's words and what the lock keeps. -/
theorem From.open_ (hy : y.tail l = W.tail l) (ht : 8 * W.tail l < 2 ^ 64) (o : Holds img p.at_ (openI y l f))
    (h1 : p.alone) (h2 : p.stand l = .fresh f)
    (hf : W.node l f) (hs : 8 * f < 2 ^ 64)
    (h3 : ∀ b, InWord (W.tail l) b ∨ InWord f b ∨ W.keeps l b → p.own b)
    (h : ∀ q, q.at_ = p.at_ + 7 → (∀ c, c ≠ .rax → c ≠ .rdi → q.reg c = p.reg c) →
      (∀ b, q.own b ↔ ¬ (InWord (W.tail l) b ∨ InWord f b ∨ W.keeps l b) ∧ p.own b) →
      (∀ b, ¬ InWord (W.tail l) b → ¬ InWord f b → q.val b = p.val b) →
      q.stand = Function.update p.stand l .out → q.alone → q.deal = p.deal →
      ((∀ c, p.reg c < 2 ^ 64) → ∀ c, q.reg c < 2 ^ 64) → From img os hw W G k q) :
    From img os hw W G k p := by
  have tf : f ≠ W.tail l := fun h1 => W.node_tail l l (h1 ▸ hf)
  refine From.of (.movRI (o 0 _ rfl).1 (quiet_at (o 0 _ rfl).2) (From.of ?_))
  refine .movRI (o 1 _ rfl).1 (quiet_at (o 1 _ rfl).2) (From.of ?_)
  generalize h4 : put (put p.reg .rdi (8 * y.tail l)) .rax (8 * f) = r₁
  have e1 : r₁ .rdi = 8 * W.tail l := by rw [← h4, hy]; exact put_apart nofun (put_word ht)
  have e2 : r₁ .rax = 8 * f := h4 ▸ put_word hs
  have e5 : ∀ c, c ≠ .rax → c ≠ .rdi → r₁ c = p.reg c := fun c c1 c2 => h4 ▸ put_apart c1 (put_other c2)
  refine .store (w := W.tail l) (o 2 _ rfl).1 (quiet_at (o 2 _ rfl).2) (addr_zero (v := 8 * W.tail l) e1 ht)
    (fun b hb => h3 b (.inl hb)) (From.of ?_)
  refine .movRI (o 3 _ rfl).1 (quiet_at (o 3 _ rfl).2) (From.of ?_)
  refine .movRI (o 4 _ rfl).1 (quiet_at (o 4 _ rfl).2) (From.of ?_)
  generalize h5 : put (put r₁ .rdi (8 * f)) .rax 0 = r₂
  have e3 : r₂ .rdi = 8 * f := by rw [← h5]; exact put_apart nofun (put_word hs)
  have e4 : r₂ .rax = 0 := h5 ▸ put_same.trans word_zero
  have e6 : ∀ c, c ≠ .rax → c ≠ .rdi → r₂ c = p.reg c :=
    fun c c1 c2 => h5 ▸ put_apart c1 (put_apart c2 (e5 c c1 c2))
  refine .store (w := f) (o 5 _ rfl).1 (quiet_at (o 5 _ rfl).2) (addr_zero (v := 8 * f) e3 hs)
    (fun b hb => h3 b (.inr (.inl hb))) (From.of ?_)
  refine .share (l := l) (f := f) (o 6 _ rfl).1 (quiet_at (o 6 _ rfl).2) h1 h2 hf h3 ?_ ?_
    (h _ rfl e6 (fun _ => Iff.rfl) (fun b c1 c2 => (if_neg c2).trans (if_neg c1)) rfl h1 rfl fun c1 =>
      h5 ▸ put_small (put_small (h4 ▸ put_small
      (put_small c1))))
  · show wordOf (storeWord (storeWord _ (W.tail l) (r₁ .rax)) f (r₂ .rax)) (W.tail l) = 8 * f
    rw [wordOf_other (Ne.symm tf), e2, wordOf_store hs]
  · show wordOf (storeWord (storeWord _ (W.tail l) (r₁ .rax)) f (r₂ .rax)) f = 0
    rw [e4, wordOf_store (Nat.two_pow_pos 64)]

/-- The thread keeps the address of its node `m`. -/
theorem From.home (hy : Seats W y l) (o : Holds img p.at_ (homeI y l m)) (hb : p.reg .rbp = 8 * y.base)
    (hs : 8 * m < 2 ^ 64) (h1 : ∀ b, InWord (y.word (y.node l)) b → p.own b)
    (h : ∀ q, q.at_ = p.at_ + 2 → (∀ c, c ≠ .rax → q.reg c = p.reg c) → q.own = p.own →
      (∀ b, ¬ InWord (y.word (y.node l)) b → q.val b = p.val b) → Slot y q (y.node l) (8 * m) → q.stand = p.stand →
      (p.alone → q.alone) → q.deal = p.deal → ((∀ c, p.reg c < 2 ^ 64) → ∀ c, q.reg c < 2 ^ 64) →
        From img os hw W G k q) : From img os hw W G k p := by
  refine From.of (.movRI (o 0 _ rfl).1 (quiet_at (o 0 _ rfl).2) (From.of ?_))
  have e1 : put p.reg .rax (8 * m) .rbp = 8 * y.base := put_apart nofun hb
  have e2 : put p.reg .rax (8 * m) .rax = 8 * m := put_word hs
  refine .store (w := y.word (y.node l)) (o 1 _ rfl).1 (quiet_at (o 1 _ rfl).2) (slot_addr hy.high e1 hy.node) h1
    (h _ rfl (fun c c1 => put_other c1) rfl (fun b c1 => if_neg c1) ⟨h1, ?_⟩ rfl id rfl put_small)
  show wordOf (storeWord p.val _ (put p.reg .rax (8 * m) .rax)) _ = 8 * m
  rw [e2, wordOf_store hs]

/-- The place `q` behind the instructions for `spawn s c d` at `a`, where the answer `r` of the call was in `rax` at the
    place `p` behind it. -/
structure Told (y : Yard) (s c r a : Nat) (p q : Place) : Prop where
  at_ : q.at_ = a + 13
  reg : ∀ g, g ≠ .rax → g ≠ .rcx → cellOf s ≠ .reg g → q.reg g = p.reg g
  own : q.own = p.own
  val : ∀ b, ¬ InWord (y.word (y.kid c)) b → (∀ i, cellOf s = .slot i → ¬ InWord (y.word i) b) → q.val b = p.val b
  kid : wordOf q.val (y.word (y.kid c)) = r
  held : Says y q s (if r = 2 ^ 64 - 1 then 0 else 1)
  stand : q.stand = p.stand
  deal : q.deal = p.deal
  alone : q.alone = p.alone
  small : (∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64

/-- The instructions behind the call of `spawn s c d` keep its answer and say in `s` whether a thread runs. -/
theorem From.told {a : Nat} (hy : Low y) (o : Holds img a (spawnI y s c a)) (h0 : p.at_ = a + 6)
    (hb : p.reg .rbp = 8 * y.base) (hr : p.reg .rax = r) (hlt : r < 2 ^ 64) (hk : y.kid c < 2 ^ 28)
    (h1 : ∀ b, InWord (y.word (y.kid c)) b → p.own b)
    (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ i ≠ y.kid c ∧ ∀ b, InWord (y.word i) b → p.own b)
    (h : ∀ q, Told y s c r a p q → From img os hw W G k q) : From img os hw W G k p := by
  have g : ∀ i e, (spawnI y s c a)[6 + i]? = some e → img.code (p.at_ + i) = some e.1 ∧ img.ann (p.at_ + i) = e.2 :=
    fun i e h2 => by
      rw [h0, Nat.add_assoc]
      exact o (6 + i) e h2
  have top : 2 ^ 64 - 1 < 2 ^ 64 := Nat.sub_lt (Nat.two_pow_pos 64) (Nat.succ_pos 0)
  refine From.of (.store (w := y.word (y.kid c)) (g 0 _ rfl).1 (quiet_at (g 0 _ rfl).2) (slot_addr hy hb hk) h1
    (From.of ?_))
  refine .movRI (g 1 _ rfl).1 (quiet_at (g 1 _ rfl).2) (From.of ?_)
  refine .cmp (g 2 _ rfl).1 (quiet_at (g 2 _ rfl).2) (From.of ?_)
  refine .movRI (g 3 _ rfl).1 (quiet_at (g 3 _ rfl).2) (From.of ?_)
  have flag : ∀ f, f = cmpFlags (put p.reg .rcx (2 ^ 64 - 1) .rax) (put p.reg .rcx (2 ^ 64 - 1) .rcx) →
      (Cond.holds .e f = true ↔ r = 2 ^ 64 - 1) := by
    rintro f rfl
    rw [put_other (by exact nofun), put_same, hr]
    show decide (word r = word (word (2 ^ 64 - 1))) = true ↔ _
    rw [word_id hlt, word_id top, word_id top]
    exact decide_eq_true_iff
  have last : ∀ q : Place, q.at_ = a + 12 → q.reg .rbp = p.reg .rbp → q.reg .rax = (if r = 2 ^ 64 - 1 then 0 else 1) →
      (∀ g, g ≠ .rax → g ≠ .rcx → q.reg g = p.reg g) → q.own = p.own →
      q.val = storeWord p.val (y.word (y.kid c)) (p.reg .rax) → q.stand = p.stand → q.deal = p.deal →
      q.alone = p.alone → ((∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64) → From img os hw W G k q :=
      fun q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 => by
    have c0 : (if r = 2 ^ 64 - 1 then 0 else 1) < 2 ^ 64 := by
      split
      · exact Nat.two_pow_pos 64
      · exact small_word (by decide)
    refine From.putI (s := s) hy (by rw [c1]; exact (o 12 _ rfl).1) (by rw [c1]; exact quiet_at (o 12 _ rfl).2)
      (c2.trans hb) (c3 ▸ c0) (fun i hi => ⟨(hs i hi).1, by rw [c5]; exact (hs i hi).2.2⟩) fun u hu => h u
        ⟨hu.at_.trans (congrArg (· + 1) c1), fun g d1 d2 d3 => (hu.reg g d3).trans (c4 g d1 d2), hu.own.trans c5,
          fun b d1 d2 => (hu.val b d2).trans (by rw [c6]; exact if_neg d1), ?_, c3 ▸ hu.held, hu.stand.trans c7,
          hu.deal.trans c8, hu.alone.trans c9, fun h => hu.small (c10 h)⟩
    refine (read64_congr fun b d1 d2 => hu.val b fun i hi d3 => ?_).trans ?_
    · exact (hs i hi).2.1 (word_one (word_same d3 ⟨d1, d2⟩))
    · show wordOf q.val _ = r
      rw [c6, hr, wordOf_store hlt]
  have a1 : put (put p.reg .rcx (2 ^ 64 - 1)) .rax 0 .rbp = p.reg .rbp := put_apart nofun (put_other (by exact nofun))
  have a2 : put (put p.reg .rcx (2 ^ 64 - 1)) .rax 0 .rax = 0 := put_same.trans word_zero
  have a3 : ∀ g, g ≠ .rax → g ≠ .rcx → put (put p.reg .rcx (2 ^ 64 - 1)) .rax 0 g = p.reg g := fun g d1 d2 =>
    put_apart d1 (put_other d2)
  have b1 : put (put (put p.reg .rcx (2 ^ 64 - 1)) .rax 0) .rax 1 .rbp = p.reg .rbp :=
    (put_other (by exact nofun)).trans a1
  by_cases h2 : r = 2 ^ 64 - 1
  · refine .jcc (g 4 _ rfl).1 (quiet_at (g 4 _ rfl).2) (last _ rfl a1 (a2.trans (if_pos h2).symm) a3 rfl rfl rfl rfl
      rfl fun h => put_small (put_small h)) fun σ hσ => absurd (hσ.flags.2.symm.trans ((flag _ hσ.flags.1).mpr h2))
          Bool.false_ne_true
  · refine .jcc (g 4 _ rfl).1 (quiet_at (g 4 _ rfl).2) (fun σ hσ => absurd ((flag _ hσ.flags.1).mp hσ.flags.2) h2)
      (have b2 : put (put (put p.reg .rcx (2 ^ 64 - 1)) .rax 0) .rax 1 .rax = if r = 2 ^ 64 - 1 then 0 else 1 :=
        (put_word (small_word (by decide))).trans (if_neg h2).symm
      From.of (.movRI (g 5 _ rfl).1 (quiet_at (g 5 _ rfl).2) (last _ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl fun h =>
        put_small (put_small (put_small h)))))
    · exact congrArg (· + 6) h0
    · exact b1
    · exact b2
    · exact fun g d1 d2 => (put_other d1).trans (a3 g d1 d2)

/-- The place at `a` behind the instructions for `spawn s c d`: thread `r` runs, with the bytes `Q`. -/
structure Begun (y : Yard) (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (s c r a : Nat) (p q : Place) :
    Prop where
  at_ : q.at_ = a
  reg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → g ≠ .r11 → cellOf s ≠ .reg g →
    q.reg g = word (p.reg g)
  own : ∀ b, q.own b ↔ ¬ Q b ∧ p.own b
  val : ∀ b, ¬ InWord (y.word (y.kid c)) b → (∀ i, cellOf s = .slot i → ¬ InWord (y.word i) b) → q.val b = p.val b
  kid : wordOf q.val (y.word (y.kid c)) = r
  held : Says y q s 1
  small : r < 2 ^ 64 - 1
  fresh : p.deal.kids r = none
  stand : q.stand = p.stand
  deal : q.deal = p.deal.started r ⟨y.entry c, R⟩
  words : ∀ g, q.reg g < 2 ^ 64

/-- The place at `a` behind them where the host started no thread. -/
structure Refused (y : Yard) (s c a : Nat) (p q : Place) : Prop where
  at_ : q.at_ = a
  reg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → g ≠ .r11 → cellOf s ≠ .reg g →
    q.reg g = word (p.reg g)
  own : q.own = p.own
  val : ∀ b, ¬ InWord (y.word (y.kid c)) b → (∀ i, cellOf s = .slot i → ¬ InWord (y.word i) b) → q.val b = p.val b
  held : Says y q s 0
  stand : q.stand = p.stand
  deal : q.deal = p.deal
  alone : q.alone = p.alone
  words : ∀ g, q.reg g < 2 ^ 64

/-- The place at which a started thread begins. -/
structure Born (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (a sp : Nat) (p q : Place) : Prop where
  at_ : q.at_ = a
  stack : q.reg .rsp = sp
  own : ∀ b, q.own b ↔ Q b
  val : ∀ b, Q b → q.val b = p.val b
  stand : ∀ l, q.stand l = (p.stand l).born
  deal : q.deal = ⟨R, fun _ => none⟩
  words : ∀ g, q.reg g < 2 ^ 64

/-- **The instructions for `spawn` start a thread** and give it the bytes `Q`; both are safe if the places after the
    start are, and so is the starter where the host refuses. `R` is what the new thread is to leave. -/
theorem Next.spawnI (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (hy : Low y) (hos : Serves img os)
    (o : Holds img p.at_ (spawnI y s c p.at_)) (hb : p.reg .rbp = 8 * y.base) (he : y.entry c < 2 ^ 64)
    (hsp : y.stack c < 2 ^ 64) (hk : y.kid c < 2 ^ 28) (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ i ≠ y.kid c ∧
      ∀ b, InWord (y.word i) b → ¬ Q b ∧ p.own b)
    (h1 : ∀ b, Q b → p.own b) (h2 : ∀ b, InWord (y.word (y.kid c)) b → ¬ Q b ∧ p.own b)
    (h3 : ∀ r q, Begun y Q R s c r (p.at_ + 13) p q → From img os hw W G k q)
    (h5 : ∀ q, Refused y s c (p.at_ + 13) p q → From img os hw W G k q)
    (h4 : ∀ j q, Born Q R (y.entry c) (y.stack c) p q → From img os hw W G j q) :
    Next img os hw W (Safe img os hw W G) k p := by
  refine .movRI (o 0 _ rfl).1 (quiet_at (o 0 _ rfl).2) (From.of ?_)
  refine .movRI (o 1 _ rfl).1 (quiet_at (o 1 _ rfl).2) (From.of ?_)
  refine .movRI (o 2 _ rfl).1 (quiet_at (o 2 _ rfl).2) (From.of ?_)
  refine .mfence (o 3 _ rfl).1 (quiet_at (o 3 _ rfl).2) (From.of ?_)
  refine .movRI (o 4 _ rfl).1 (quiet_at (o 4 _ rfl).2) (From.of ?_)
  generalize h6 : put (put (put (put p.reg .rdi (y.entry c)) .rsi (y.stack c)) .rdx 0) .rax 3 = r₁
  have e1 : r₁ .rax = 3 := h6 ▸ put_word (small_word (by decide))
  have e2 : r₁ .rdi = y.entry c := by
    rw [← h6]
    exact put_apart nofun (put_apart nofun (put_apart nofun (put_word he)))
  have e4 : r₁ .rsi = y.stack c := by
    rw [← h6]
    exact put_apart nofun (put_apart nofun (put_word hsp))
  have e3 : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → r₁ g = p.reg g := fun g c1 c2 c3 c4 =>
    h6 ▸ put_apart c1 (put_apart c2 (put_apart c3 (put_other c4)))
  have go := fun h => hos.spawn h [r₁ .rdi, r₁ .rsi, r₁ .rdx, r₁ .r10, r₁ .r8, r₁ .r9] _ _ (congrArg some e2)
    (congrArg some e4)
  let p' : Place := ⟨p.at_ + 1 + 1 + 1 + 1 + 1, r₁, p.flags, p.own, p.val, p.stand, True, p.alone, p.deal⟩
  have kept : ∀ fl r, ∀ g : GReg, g ≠ .rax → g ≠ .rcx → g ≠ .r11 → p'.answered os hw fl r g = word (r₁ g) :=
    fun fl r g c1 c2 c3 => hos.kept (.inl rfl) e1 c1 c2 c3
  have base : ∀ fl r, p'.answered os hw fl r .rbp = 8 * y.base := fun fl r => by
    rw [kept fl r .rbp nofun nofun nofun, e3 .rbp nofun nofun nofun nofun, hb]
    exact word_id hy.word
  have ans : ∀ fl r, p'.answered os hw fl r .rax = word r := fun _ _ => Place.answer
  refine .spawn Q R (o 5 _ rfl).1 ?_ ?_ ?_ ?_ (quiet_at (o 5 _ rfl).2) h1 (fun r h v m fl ha hno => ?_)
    (fun r h entry sp fl hr hd hsq => ?_) fun j h entry sp fl hsq => ?_
  · show os.exits (r₁ .rax) = false
    rw [e1]
    exact hos.goes.1
  · intro v
    show os.maps (r₁ .rax) _ v = none
    rw [e1]
    exact hos.maps 3 (.inl rfl) _ v
  · show Mute os (r₁ .rax) _
    rw [e1]
    exact hos.mute 3 (.inl rfl) _
  · show CallsIn img (r₁ .rax) _ _
    rw [e1]
    exact hos.within (.inl rfl)
  · change os.answer h (r₁ .rax) _ v m r [] at ha
    change os.spawn h (r₁ .rax) _ = none at hno
    rw [e1] at ha hno
    obtain rfl := hos.fails h _ v m r hno ha
    have top : 2 ^ 64 - 1 < 2 ^ 64 := Nat.sub_lt (Nat.two_pow_pos 64) (Nat.succ_pos 0)
    refine From.told (r := 2 ^ 64 - 1) hy o rfl (base fl (2 ^ 64 - 1)) ((ans fl (2 ^ 64 - 1)).trans (word_id top)) top
        hk
      (fun b hb => (h2 b hb).2) (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1, fun b hb => ((hs i hi).2.2 b hb).2⟩)
      fun q hq => h5 q ⟨hq.at_, fun g c1 c2 c3 c4 c5 c6 c7 => ?_, hq.own, hq.val, ?_, hq.stand, hq.deal, hq.alone,
        hq.small Place.answered_small⟩
    · exact (hq.reg g c1 c2 c7).trans ((kept fl (2 ^ 64 - 1) g c1 c2 c6).trans (congrArg word (e3 g c1 c3 c4 c5)))
    · exact (if_pos rfl : (if 2 ^ 64 - 1 = 2 ^ 64 - 1 then 0 else 1) = 0) ▸ hq.held
  · change os.spawn h (r₁ .rax) _ = _ at hsq
    rw [e1] at hsq
    rcases go h with h7 | h7 <;> cases h7.symm.trans hsq
    have hr' : r < 2 ^ 64 := Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)
    refine From.told (r := r) hy o rfl (base fl r) ((ans fl r).trans (word_id hr')) hr' hk h2
      (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2⟩)
      fun q hq => h3 r q ⟨hq.at_, fun g c1 c2 c3 c4 c5 c6 c7 => ?_, fun b => by rw [hq.own], hq.val, hq.kid, ?_, hr, hd,
        hq.stand, hq.deal, hq.small Place.answered_small⟩
    · exact (hq.reg g c1 c2 c7).trans ((kept fl r g c1 c2 c6).trans (congrArg word (e3 g c1 c3 c4 c5)))
    · exact (if_neg (Nat.ne_of_lt hr) : (if r = 2 ^ 64 - 1 then 0 else 1) = 1) ▸ hq.held
  · change os.spawn h (r₁ .rax) _ = _ at hsq
    rw [e1] at hsq
    rcases go h with h7 | h7 <;> cases h7.symm.trans hsq
    have b1 : p'.starts os fl (y.stack c) .rsp = y.stack c := by
      rw [Place.starts]
      exact put_word hsp
    exact h4 j _ ⟨rfl, b1, fun _ => Iff.rfl, fun _ _ => rfl, fun _ => rfl, rfl, put_small fun _ => word_lt _⟩

/-- The place behind the instructions for `join c`: the thread owns what thread `j` left, the bytes `got`. -/
structure Joined (got : Nat → Prop) (K : Kid) (j : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 5
  reg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → g ≠ .r11 → q.reg g = word (p.reg g)
  own : ∀ b, q.own b ↔ got b ∨ p.own b
  apart : ∀ b, got b → ¬ p.own b
  val : ∀ b, p.own b → q.val b = p.val b
  brings : K.brings got (mask got q.val)
  stand : q.stand = p.stand
  deal : q.deal = p.deal.joined j
  words : ∀ g, q.reg g < 2 ^ 64

/-- **The instructions for `join` wait for the end of a thread**, and from then on what it left is the waiting one's. -/
theorem Next.joinI (hy : Low y) (hos : Serves img os) (o : Holds img p.at_ (joinI y c))
    (hb : p.reg .rbp = 8 * y.base) (hk : y.kid c < 2 ^ 28) (h1 : Slot y p (y.kid c) j) (hj : j < 2 ^ 64)
    (h2 : p.deal.kids j = some K) (h3 : img.decl.ctxOf K.entry = some (y.ctx c))
    (h : ∀ got q, Joined got K j p q → From img os hw W G k q) :
    Next img os hw W (Safe img os hw W G) k p := by
  refine .load (w := y.word (y.kid c)) (o 0 _ rfl).1 (quiet_at (o 0 _ rfl).2) (slot_addr hy hb hk) h1.own
    (From.of ?_)
  rw [h1.val]
  refine .movRI (o 1 _ rfl).1 (quiet_at (o 1 _ rfl).2) (From.of ?_)
  refine .movRI (o 2 _ rfl).1 (quiet_at (o 2 _ rfl).2) (From.of ?_)
  refine .movRI (o 3 _ rfl).1 (quiet_at (o 3 _ rfl).2) (From.of ?_)
  generalize h5 : put (put (put (put p.reg .rdi j) .rsi 0) .rdx 0) .rax 11 = r₁
  have e1 : r₁ .rax = 11 := h5 ▸ put_word (small_word (by decide))
  have e2 : r₁ .rdi = j := by
    rw [← h5]
    exact put_apart nofun (put_apart nofun (put_apart nofun (put_word hj)))
  have e3 : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → r₁ g = p.reg g := fun g c1 c2 c3 c4 =>
    h5 ▸ put_apart c1 (put_apart c2 (put_apart c3 (put_other c4)))
  refine .join (o 4 _ rfl).1 ?_ ?_ ?_ ?_ ?_ (o 4 _ rfl).2 ?_ h2 h3 fun r fl own val c1 c2 c3 => ?_
  · show os.exits (r₁ .rax) = false
    rw [e1]
    exact hos.goes.2
  · intro h
    show os.spawn h (r₁ .rax) _ = none
    rw [e1]
    exact (hos.still h _).2
  · intro v
    show os.maps (r₁ .rax) _ v = none
    rw [e1]
    exact hos.maps 11 (.inr (.inr rfl)) _ v
  · show Mute os (r₁ .rax) _
    rw [e1]
    exact hos.mute 11 (.inr (.inr rfl)) _
  · show CallsIn img (r₁ .rax) _ _
    rw [e1]
    exact hos.within (.inr (.inr rfl))
  · show os.awaits (r₁ .rax) _ = _
    rw [e1]
    exact hos.awaits _ _ (congrArg some e2)
  · refine h own _ ⟨rfl, fun g d1 d2 d3 d4 d5 d6 => ?_, fun _ => Iff.rfl, c2, c1, c3, rfl, rfl, Place.answered_small⟩
    exact (hos.kept (.inr rfl) e1 d1 d2 d6).trans (congrArg word (e3 g d1 d3 d4 d5))

end Gabbro.Core.S.Ledger
