module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Threads

/-
  The instructions for `spawn` and `join` (`Next.spawnI`, `Next.joinI`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard spawnI joinI slotMem putI cellOf)

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {Γ : Type}
  {G : Trail Γ} {S : Walk Γ → Sight → Prop} {g₀ g₁ : Γ} {y : Yard} {k : Walk Γ} {p q : Place} {Q : Nat → Prop}
  {R : (Nat → Prop) → Bytes → Prop} {K : Kid} {c j r s : Nat}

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

/-- A tale `g` lets a thread keep the number of the one it started, and say whether it runs. -/
def Trail.Keeps (G : Trail Γ) (y : Yard) (s c : Nat) (g : Γ) : Prop :=
  G.still g (8 * y.word (y.kid c)) ∧ ∀ i, cellOf s = .slot i → G.still g (8 * y.word i)

/-- The instructions behind the call of `spawn s c d` keep its answer and say in `s` whether a thread runs. -/
theorem Kind.told (N : Kind img os hw W G S) {a : Nat} (hy : Low y) (o : Holds img a (spawnI y s c a)) (h0 : p.at_ = a + 6)
    (hb : p.reg .rbp = 8 * y.base) (hr : p.reg .rax = r) (hlt : r < 2 ^ 64) (hk : y.kid c < 2 ^ 28)
    (h1 : ∀ b, InWord (y.word (y.kid c)) b → p.own b)
    (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ i ≠ y.kid c ∧ ∀ b, InWord (y.word i) b → p.own b)
    (ht : G.Keeps y s c k.tale) (h : ∀ q, Told y s c r a p q → Into S k q) : Into S k p := by
  have g : ∀ i e, (spawnI y s c a)[6 + i]? = some e → img.code (p.at_ + i) = some e.1 ∧ img.ann (p.at_ + i) = e.2 :=
    fun i e h2 => by
      rw [h0, Nat.add_assoc]
      exact o (6 + i) e h2
  have top : 2 ^ 64 - 1 < 2 ^ 64 := Nat.sub_lt (Nat.two_pow_pos 64) (Nat.succ_pos 0)
  refine N.from_ (.store (w := y.word (y.kid c)) (g 0 _ rfl).1 (g 0 _ rfl).2 (slot_addr hy hb hk) h1 ht.1
    (N.from_ ?_))
  refine .movRI (g 1 _ rfl).1 (g 1 _ rfl).2 (N.from_ ?_)
  refine .cmp (g 2 _ rfl).1 (g 2 _ rfl).2 (N.from_ ?_)
  refine .movRI (g 3 _ rfl).1 (g 3 _ rfl).2 (N.from_ ?_)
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
      q.alone = p.alone → ((∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64) → Into S k q :=
      fun q c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 => by
    have c0 : (if r = 2 ^ 64 - 1 then 0 else 1) < 2 ^ 64 := by
      split
      · exact Nat.two_pow_pos 64
      · exact small_word (by decide)
    refine N.putI (s := s) hy (by rw [c1]; exact (o 12 _ rfl).1) (by rw [c1]; exact (o 12 _ rfl).2)
      (c2.trans hb) (c3 ▸ c0) (fun i hi => ⟨(hs i hi).1, by rw [c5]; exact (hs i hi).2.2⟩) ht.2 fun u hu => h u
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
  · refine .jcc (g 4 _ rfl).1 (g 4 _ rfl).2 (last _ rfl a1 (a2.trans (if_pos h2).symm) a3 rfl rfl rfl rfl
      rfl fun h => put_small (put_small h)) fun σ hσ => absurd (hσ.flags.2.symm.trans ((flag _ hσ.flags.1).mpr h2))
          Bool.false_ne_true
  · refine .jcc (g 4 _ rfl).1 (g 4 _ rfl).2 (fun σ hσ => absurd ((flag _ hσ.flags.1).mp hσ.flags.2) h2)
      (have b2 : put (put (put p.reg .rcx (2 ^ 64 - 1)) .rax 0) .rax 1 .rax = if r = 2 ^ 64 - 1 then 0 else 1 :=
        (put_word (small_word (by decide))).trans (if_neg h2).symm
      N.from_ (.movRI (g 5 _ rfl).1 (g 5 _ rfl).2 (last _ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl fun h =>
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
  deal : q.deal = p.deal.started r ⟨(y.entry c, 0), R⟩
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
  stand : ∀ l, q.stand l = .out
  deal : q.deal = ⟨R, fun _ => none⟩
  words : ∀ g, q.reg g < 2 ^ 64

/-- **The instructions for `spawn` start a thread** and give it the bytes `Q`; both are safe if the places after the
    start are, and so is the starter where the host refuses. `R` is what the new thread is to leave. The tale of the
    starter goes on as `g₁` or `g₀`, as the answer says. -/
theorem Next.spawnI (N : Kind img os hw W G S) (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (hy : Low y) (hos : Serves img os)
    (o : Holds img p.at_ (spawnI y s c p.at_)) (hb : p.reg .rbp = 8 * y.base) (he : y.entry c < 2 ^ 64)
    (hsp : y.stack c < 2 ^ 64) (hk : y.kid c < 2 ^ 28) (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ i ≠ y.kid c ∧
      ∀ b, InWord (y.word i) b → ¬ Q b ∧ p.own b)
    (h1 : ∀ b, Q b → p.own b) (h2 : ∀ b, InWord (y.word (y.kid c)) b → ¬ Q b ∧ p.own b)
    (h8 : G.Keeps y s c g₀) (h9 : G.Keeps y s c g₁)
    (h3 : ∀ r q, Begun y Q R s c r (p.at_ + 13) p q → Into S ⟨g₁, k.thread⟩ q)
    (h5 : ∀ q, Refused y s c (p.at_ + 13) p q → Into S ⟨g₀, k.thread⟩ q)
    (h4 : ∀ j q, j ≠ k.thread → Born Q R (y.entry c) (y.stack c) p q →
      ∀ σ τ, Calling p (p.at_ + 5) 3 (y.entry c) σ → τ.t.entry = (y.entry c, 0) → Meets τ q →
        G.Past img S k σ .on j τ)
    (h6 : ∀ σ τ, Calling p (p.at_ + 5) 3 (y.entry c) σ → τ.t.reg .rax < 2 ^ 64 - 1 → G.link k.tale σ .on τ g₁)
    (h7 : ∀ σ τ, Calling p (p.at_ + 5) 3 (y.entry c) σ → τ.t.reg .rax = 2 ^ 64 - 1 → G.link k.tale σ .on τ g₀) :
    Next img os hw W G S k p := by
  refine .movRI (o 0 _ rfl).1 (o 0 _ rfl).2 (N.from_ ?_)
  refine .movRI (o 1 _ rfl).1 (o 1 _ rfl).2 (N.from_ ?_)
  refine .movRI (o 2 _ rfl).1 (o 2 _ rfl).2 (N.from_ ?_)
  refine .mfence (o 3 _ rfl).1 (o 3 _ rfl).2 (N.from_ ?_)
  refine .movRI (o 4 _ rfl).1 (o 4 _ rfl).2 (N.from_ ?_)
  generalize h0 : put (put (put (put p.reg .rdi (y.entry c)) .rsi (y.stack c)) .rdx 0) .rax 3 = r₁
  have e1 : r₁ .rax = 3 := h0 ▸ put_word (small_word (by decide))
  have e2 : r₁ .rdi = y.entry c := by
    rw [← h0]
    exact put_apart nofun (put_apart nofun (put_apart nofun (put_word he)))
  have e4 : r₁ .rsi = y.stack c := by
    rw [← h0]
    exact put_apart nofun (put_apart nofun (put_word hsp))
  have e5 : r₁ .rdx = 0 := by
    rw [← h0]
    exact put_apart nofun (put_word (small_word (by decide)))
  have e3 : ∀ g, g ≠ .rax → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → r₁ g = p.reg g := fun g c1 c2 c3 c4 =>
    h0 ▸ put_apart c1 (put_apart c2 (put_apart c3 (put_other c4)))
  have go := fun h => hos.spawn h [r₁ .rdi, r₁ .rsi, r₁ .rdx, r₁ .r10, r₁ .r8, r₁ .r9] _ _ (congrArg some e2)
    (congrArg some e4)
  let p' : Place := ⟨p.at_ + 1 + 1 + 1 + 1 + 1, r₁, p.flags, p.own, p.val, p.stand, True, p.alone, p.deal⟩
  have kept : ∀ fl r, ∀ g : GReg, g ≠ .rax → g ≠ .rcx → g ≠ .r11 → p'.answered os hw fl r g = word (r₁ g) :=
    fun fl r g c1 c2 c3 => hos.kept (.inl rfl) e1 c1 c2 c3
  have base : ∀ fl r, p'.answered os hw fl r .rbp = 8 * y.base := fun fl r => by
    rw [kept fl r .rbp nofun nofun nofun, e3 .rbp nofun nofun nofun nofun, hb]
    exact word_id hy.word
  have ans : ∀ fl r, p'.answered os hw fl r .rax = word r := fun _ _ => Place.answer
  have call : ∀ {σ}, Meets σ p' → Calling p (p.at_ + 5) 3 (y.entry c) σ := fun h => h.calling rfl e1 e2 rfl rfl rfl rfl
  refine .spawn Q R (o 5 _ rfl).1 ?_ ?_ ?_ ?_ (quiet_at (o 5 _ rfl).2) h1 (fun r h v m fl ha hno => ?_)
    (fun r h entry sp fl hr hd hsq => ?_) (fun j h entry sp fl hj hsq σ τ hσ hn hτ => ?_) ?_ ?_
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
    refine fun σ τ hσ hτ => .link (h7 σ τ (call hσ) (by rw [hτ.reg]; exact (ans fl _).trans (word_id top))) fun _ =>
      (?_ : Into S _ _) τ hτ
    refine N.told (r := 2 ^ 64 - 1) hy o rfl (base fl (2 ^ 64 - 1)) ((ans fl (2 ^ 64 - 1)).trans (word_id top)) top
        hk
      (fun b hb => (h2 b hb).2) (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1, fun b hb => ((hs i hi).2.2 b hb).2⟩) h8
      fun q hq => h5 q ⟨hq.at_, fun g c1 c2 c3 c4 c5 c6 c7 => ?_, hq.own, hq.val, ?_, hq.stand, hq.deal, hq.alone,
        hq.small Place.answered_small⟩
    · exact (hq.reg g c1 c2 c7).trans ((kept fl (2 ^ 64 - 1) g c1 c2 c6).trans (congrArg word (e3 g c1 c3 c4 c5)))
    · exact (if_pos rfl : (if 2 ^ 64 - 1 = 2 ^ 64 - 1 then 0 else 1) = 0) ▸ hq.held
  · change os.spawn h (r₁ .rax) _ = _ at hsq
    rw [e1] at hsq
    rcases go h with h8 | h8 <;> cases h8.symm.trans hsq
    have hr' : r < 2 ^ 64 := Nat.lt_of_lt_of_le hr (Nat.sub_le _ _)
    refine fun σ τ hσ hτ => .link (h6 σ τ (call hσ) (by
      rw [hτ.reg]; exact ((ans fl r).trans (word_id hr')).trans_lt hr)) fun _ =>
      (?_ : Into S _ _) τ hτ
    refine N.told (r := r) hy o rfl (base fl r) ((ans fl r).trans (word_id hr')) hr' hk h2
      (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2⟩) h9
      fun q hq => h3 r q ⟨hq.at_, fun g c1 c2 c3 c4 c5 c6 c7 => ?_, fun b => by rw [hq.own], hq.val, hq.kid, ?_, hr, hd,
        hq.stand,
        hq.deal.trans (congrArg (fun a => p.deal.started r ⟨(y.entry c, a), R⟩) e5), hq.small Place.answered_small⟩
    · exact (hq.reg g c1 c2 c7).trans ((kept fl r g c1 c2 c6).trans (congrArg word (e3 g c1 c3 c4 c5)))
    · exact (if_neg (Nat.ne_of_lt hr) : (if r = 2 ^ 64 - 1 then 0 else 1) = 1) ▸ hq.held
  · change os.spawn h (r₁ .rax) _ = _ at hsq
    rw [e1] at hsq
    rcases go h with h8 | h8 <;> cases h8.symm.trans hsq
    have b1 : p'.starts os fl (y.stack c) .rsp = y.stack c := by
      rw [Place.starts]
      exact put_word hsp
    exact (fun q hq b => h4 j q hj b σ τ (call hσ) (hn.trans (congrArg (y.entry c, ·) e5)) hq) _ hτ ⟨rfl, b1,
      fun _ => Iff.rfl, fun _ _ => rfl, fun _ => rfl,
      rfl, put_small fun _ => word_lt _⟩
  · show img.io.input (r₁ .rax) _ = none
    rw [e1]
    exact hos.asks 3 (.inl rfl) _
  · show os.awaits (r₁ .rax) _ = none
    rw [e1]
    exact hos.calm 3 (.inl rfl) _

/-- The place behind the instructions for `join c`: the thread owns what thread `j` left, the bytes `got`. -/
structure Joined (got : Nat → Prop) (K : Kid) (j : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 6
  reg : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → g ≠ .r11 → q.reg g = word (p.reg g)
  own : ∀ b, q.own b ↔ got b ∨ p.own b
  apart : ∀ b, got b → ¬ p.own b
  val : ∀ b, p.own b → q.val b = p.val b
  brings : K.brings got (mask got q.val)
  stand : q.stand = p.stand
  deal : q.deal = p.deal.joined j
  words : ∀ g, q.reg g < 2 ^ 64

/-- **The instructions for `join` wait for the end of a thread**, and from then on what it left is the waiting one's. -/
theorem Next.joinI (N : Kind img os hw W G S) (hy : Low y) (hos : Serves img os) (o : Holds img p.at_ (joinI y c))
    (hb : p.reg .rbp = 8 * y.base) (hk : y.kid c < 2 ^ 28) (hx : y.ctx c < 2 ^ 64) (h1 : Slot y p (y.kid c) j)
    (h0 : G.still k.tale (8 * y.word (y.kid c)))
    (hj : j < 2 ^ 64)
    (h2 : p.deal.kids j = some K) (h3 : img.decl.ctxOf K.entry = some (y.ctx c))
    (h4 : ∀ σ, σ.stand = p.stand → img.ann σ.t.rip = some (.join .rcx) → σ.t.reg .rcx = y.ctx c → G.waits k.tale σ)
    (h : ∀ got q, Joined got K j p q → ∀ σ τ, Calling p (p.at_ + 5) 11 j σ → σ.t.reg .rcx = y.ctx c → Meets τ q →
      G.Past img S k σ .on k.thread τ) :
    Next img os hw W G S k p := by
  refine .load (w := y.word (y.kid c)) (o 0 _ rfl).1 (o 0 _ rfl).2 (slot_addr hy hb hk) h1.own h0
    (N.from_ ?_)
  rw [h1.val]
  refine .movRI (o 1 _ rfl).1 (o 1 _ rfl).2 (N.from_ ?_)
  refine .movRI (o 2 _ rfl).1 (o 2 _ rfl).2 (N.from_ ?_)
  refine .movRI (o 3 _ rfl).1 (o 3 _ rfl).2 (N.from_ ?_)
  refine .movRI (o 4 _ rfl).1 (o 4 _ rfl).2 (N.from_ ?_)
  generalize h5 : put (put (put (put (put p.reg .rdi j) .rsi 0) .rdx 0) .rcx (y.ctx c)) .rax 11 = r₁
  have e1 : r₁ .rax = 11 := h5 ▸ put_word (small_word (by decide))
  have e2 : r₁ .rdi = j := by
    rw [← h5]
    exact put_apart nofun (put_apart nofun (put_apart nofun (put_apart nofun (put_word hj))))
  have e4 : r₁ .rcx = y.ctx c := h5 ▸ put_apart nofun (put_word hx)
  have e3 : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → g ≠ .rdi → r₁ g = p.reg g := fun g c1 cx c2 c3 c4 =>
    h5 ▸ put_apart c1 (put_apart cx (put_apart c2 (put_apart c3 (put_other c4))))
  refine .join (o 5 _ rfl).1 ?_ ?_ ?_ ?_ ?_ ⟨(o 5 _ rfl).2, e4⟩ ?_
    (fun σ hσ => h4 σ hσ.stand ((congrArg img.ann hσ.rip).trans (o 5 _ rfl).2) ((congrFun hσ.reg _).trans e4)) h2 h3
    fun r fl own val c1 c2 c3 σ τ hσ hτ => ?_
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
  · refine (fun q hq b => h own q b σ τ (hσ.calling rfl e1 e2 rfl rfl rfl rfl) (by rw [hσ.reg]; exact e4) hq) _ hτ
      ⟨rfl, fun g d1 d2 d3 d4 d5 d6 => ?_, fun _ => Iff.rfl, c2, c1, c3, rfl, rfl, Place.answered_small⟩
    exact (hos.kept (.inr rfl) e1 d1 d2 d6).trans (congrArg word (e3 g d1 d2 d3 d4 d5))

end Gabbro.Core.S.Ledger
