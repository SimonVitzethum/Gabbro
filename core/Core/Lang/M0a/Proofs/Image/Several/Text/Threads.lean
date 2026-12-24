module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Lock

/-
  The calls that end a thread, start one and wait for one (`Next.exit`, `Next.spawn`, `Next.join`), and the instructions
  for `stop`, `spawn` and `join`, at any address: a thread that ends leaves what it agreed to (`Next.endI`), one that is
  started begins with the bytes it is given (`Next.spawnI`), and the one that waits for it owns what it left
  (`Next.joinI`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard endI slotMem putI cellOf)

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {y : Yard} {k : Nat} {σ : Sight} {P : Nat → Sight → Prop}
  {p q : Place} {K : Kid} {i j l v c s a : Nat}

/-- The arguments of a call at a place. -/
def Place.args (p : Place) : List Nat := [p.reg .rdi, p.reg .rsi, p.reg .rdx, p.reg .r10, p.reg .r8, p.reg .r9]

theorem Meets.args (h : Meets σ p) : σ.t.args = p.args := by
  rw [Thread.args, h.reg]
  rfl

theorem Meets.owned (h : Meets σ p) : σ.own = p.own := funext fun b => propext (h.own b)

theorem Next.exit (h1 : img.code p.at_ = some .syscall) (h2 : os.exits (p.reg .rax) = true)
    (h3 : ∀ h, os.spawn h (p.reg .rax) p.args = none) (h4 : ∀ r, os.maps (p.reg .rax) p.args r = none)
    (h0 : Mute os (p.reg .rax) p.args)
    (h5 : CallsIn img (p.reg .rax) p.args p.own) (h6 : Quiet (img.ann p.at_)) (h7 : p.clean)
    (h8 : ∀ l, p.stand l = .out ∨ ∃ f, p.stand l = .fresh f)
    (h9 : ∀ val, (∀ b, p.own b → val b = p.val b) → p.deal.due p.own val) : Next img os hw W P k p := fun σ hσ => by
  refine .exit (by rw [hσ.rip]; exact h1) (by rw [hσ.reg]; exact h2) (by rw [hσ.reg, hσ.args]; exact h3)
    (by rw [hσ.reg, hσ.args]; exact h4) (by rw [hσ.reg, hσ.args]; exact h0)
    (by rw [hσ.reg, hσ.args, hσ.owned]; exact h5) (by rw [hσ.rip]; exact h6) (hσ.clean h7) (by rw [hσ.stand]; exact h8)
        ?_
  rw [hσ.deal, hσ.owned]
  exact h9 _ hσ.val

/-- The registers of a thread after a call with the flags `fl`, answered with `r`. -/
def Place.answered (p : Place) (os : Os) (hw : SHw) (fl : Flags) (r : Nat) : GReg → Nat :=
  put (put (put (fun q => word (os.callRegs (p.reg .rax) p.args p.reg fl q)) .rax r) .rcx (hw.retAddr (p.at_ + 1)))
    .r11 (hw.rflags fl)

/-- The registers of the thread a call with the flags `fl` starts on the stack `sp`. -/
def Place.starts (p : Place) (os : Os) (fl : Flags) (sp : Nat) : GReg → Nat :=
  put (fun q => word (os.spawnRegs (p.reg .rax) p.args p.reg fl q)) .rsp sp

theorem Meets.answered (h : Meets σ p) (r : Nat) : (called os hw σ.t r).reg = p.answered os hw σ.t.flags r := by
  rw [Place.answered, ← h.reg, ← h.args, ← h.rip]
  rfl

/-- The call that starts a thread, gives it the bytes `Q`, and agrees with it that it leaves `R`; or the host starts
    none. -/
theorem Next.spawn (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (h1 : img.code p.at_ = some .syscall)
    (h2 : os.exits (p.reg .rax) = false)
    (h4 : ∀ r, os.maps (p.reg .rax) p.args r = none) (h0 : Mute os (p.reg .rax) p.args)
    (h5 : CallsIn img (p.reg .rax) p.args p.own) (h6 : Quiet (img.ann p.at_)) (h7 : ∀ b, Q b → p.own b)
    (h8 : ∀ r h v m fl, os.answer h (p.reg .rax) p.args v m r [] → os.spawn h (p.reg .rax) p.args = none →
      Into P k { p with at_ := p.at_ + 1, reg := p.answered os hw fl r, flags := fun _ => True })
    (h9 : ∀ r h entry sp fl, r < 2 ^ 64 - 1 → p.deal.kids r = none → os.spawn h (p.reg .rax) p.args = some (entry, sp) →
      Into P k { p with
        at_ := p.at_ + 1, reg := p.answered os hw fl r, flags := fun _ => True, own := fun b => ¬ Q b ∧ p.own b,
        clean := True, alone := False, deal := p.deal.started r ⟨entry, R⟩ })
    (h10 : ∀ j h entry sp fl, os.spawn h (p.reg .rax) p.args = some (entry, sp) →
      Into P j ⟨entry, p.starts os fl sp, fun _ => True, Q, p.val, fun l => (p.stand l).born, True, False,
        ⟨R, fun _ => none⟩⟩) :
    Next img os hw W P k p := fun σ hσ => by
  refine .spawn Q R (by rw [hσ.rip]; exact h1) (by rw [hσ.reg]; exact h2)
    (by rw [hσ.reg, hσ.args]; exact h4) (by rw [hσ.reg, hσ.args]; exact h0)
    (by rw [hσ.reg, hσ.args, hσ.owned]; exact h5) (by rw [hσ.rip]; exact h6)
    (fun b hb => (hσ.own b).mpr (h7 b hb))
    (fun r h v m ha hs => h8 r h v m σ.t.flags (by rwa [hσ.reg, hσ.args] at ha) (by rwa [hσ.reg, hσ.args] at hs) _
      ⟨congrArg (· + 1) hσ.rip, hσ.buf, hσ.answered r, trivial, hσ.own, hσ.val, hσ.stand, hσ.clean, hσ.alone, hσ.deal⟩)
    (fun r h entry sp hr hk hs => h9 r h entry sp σ.t.flags hr (by rw [← hσ.deal]; exact hk) ?_ _ ?_)
    fun j h entry sp hs => h10 j h entry sp σ.t.flags ?_ _ ?_
  · rwa [hσ.reg, hσ.args] at hs
  · refine ⟨congrArg (· + 1) hσ.rip, hσ.buf, hσ.answered r, trivial, fun b => and_congr_right fun _ => hσ.own b,
      fun b hb => (mask_in (P := fun b => ¬ Q b ∧ σ.own b) ⟨hb.1, (hσ.own b).mpr hb.2⟩).trans (hσ.val b hb.2),
      hσ.stand, id, id, congrArg (·.started r ⟨entry, R⟩) hσ.deal⟩
  · rwa [hσ.reg, hσ.args] at hs
  · refine ⟨rfl, rfl, ?_, trivial, fun b => Iff.rfl,
      fun b hb => (mask_in (P := Q) hb).trans (hσ.val b (h7 b hb)), ?_, id, id, rfl⟩
    · rw [Place.starts, ← hσ.reg, ← hσ.args]
      rfl
    · show (fun l => (σ.stand l).born) = _
      rw [hσ.stand]

/-- The call that waits for the end of thread `j`: from then on the thread owns what that one left. -/
theorem Next.join (h1 : img.code p.at_ = some .syscall) (h2 : os.exits (p.reg .rax) = false)
    (h3 : ∀ h, os.spawn h (p.reg .rax) p.args = none) (h4 : ∀ r, os.maps (p.reg .rax) p.args r = none)
    (h0 : Mute os (p.reg .rax) p.args)
    (h5 : CallsIn img (p.reg .rax) p.args p.own) (h6 : img.ann p.at_ = some (.join c))
    (h7 : os.awaits (p.reg .rax) p.args = some j) (h8 : p.deal.kids j = some K) (h9 : img.decl.ctxOf K.entry = some c)
    (h : ∀ r fl own val, (∀ b, p.own b → val b = p.val b) → (∀ b, own b → ¬ p.own b) → K.brings own (mask own val) →
      Into P k { p with
        at_ := p.at_ + 1, reg := p.answered os hw fl r, flags := fun _ => True, own := fun b => own b ∨ p.own b,
        val := val, deal := p.deal.joined j }) : Next img os hw W P k p := fun σ hσ => by
  refine .join (by rw [hσ.rip]; exact h1) (by rw [hσ.reg]; exact h2) (by rw [hσ.reg, hσ.args]; exact h3)
    (by rw [hσ.reg, hσ.args]; exact h4) (by rw [hσ.reg, hσ.args]; exact h0)
    (by rw [hσ.reg, hσ.args, hσ.owned]; exact h5) (by rw [hσ.rip]; exact h6)
    (by rw [hσ.reg, hσ.args]; exact h7) (by rw [hσ.deal]; exact h8) h9 fun r own val _ hv ho hb =>
      h r σ.t.flags own val (fun b hb => (hv b ((hσ.own b).mpr hb)).trans (hσ.val b hb))
        (fun b c1 c2 => ho b c1 ((hσ.own b).mpr c2)) hb _ ?_
  exact ⟨congrArg (· + 1) hσ.rip, hσ.buf, hσ.answered r, trivial, fun b => or_congr_right (hσ.own b),
    fun b hb => mask_in (P := fun b => own b ∨ σ.own b) (hb.imp_right (hσ.own b).mpr), hσ.stand, hσ.clean, hσ.alone,
    congrArg (·.joined j) hσ.deal⟩

/-- The calls of the contract the templates make: 4 ends a thread, 3 starts one at its first argument with the stack its
    second one names, or answers that it did not, 11 waits for the one its first argument names. None does anything
        else, and none changes a register the contract does not name. -/
structure Serves (img : SImage) (os : Os) : Prop where
  ends : os.exits 4 = true
  goes : os.exits 3 = false ∧ os.exits 11 = false
  spawn : ∀ h args a b, args[0]? = some a → args[1]? = some b →
    os.spawn h 3 args = none ∨ os.spawn h 3 args = some (a, b)
  fails : ∀ h args v m r, os.spawn h 3 args = none → os.answer h 3 args v m r [] → r = 2 ^ 64 - 1
  mute : ∀ n, n = 3 ∨ n = 4 ∨ n = 11 → ∀ args, Mute os n args
  still : ∀ h args, os.spawn h 4 args = none ∧ os.spawn h 11 args = none
  awaits : ∀ args a, args[0]? = some a → os.awaits 11 args = some a
  maps : ∀ n, n = 3 ∨ n = 4 ∨ n = 11 → ∀ args r, os.maps n args r = none
  reads : ∀ n, n = 3 ∨ n = 4 ∨ n = 11 → ∀ args, img.io.reads n args = none ∧ img.io.fills n args = none
  regs : ∀ n, n = 3 ∨ n = 11 → ∀ args reg fl c, os.callRegs n args reg fl c = reg c
  shut : ∀ n, n = 3 ∨ n = 4 ∨ n = 11 → ∀ args, img.io.grants n args = none ∧ img.io.stops n = false

theorem Serves.within (h : Serves img os) {n : Nat} {args : List Nat} {P : Nat → Prop}
    (hn : n = 3 ∨ n = 4 ∨ n = 11) : CallsIn img n args P := by
  refine ⟨?_, (h.shut n hn args).1, (h.shut n hn args).2⟩
  rintro a len (h1 | h1)
  · cases (h.reads n hn args).1.symm.trans h1
  · cases (h.reads n hn args).2.symm.trans h1

/-- What a call leaves of the registers the contract does not name. -/
theorem Serves.kept (h : Serves img os) {n : Nat} (hn : n = 3 ∨ n = 11) (hr : p.reg .rax = n) {fl : Flags} {r : Nat}
    {c : GReg} (h1 : c ≠ .rax) (h2 : c ≠ .rcx) (h3 : c ≠ .r11) : p.answered os hw fl r c = word (p.reg c) := by
  rw [Place.answered, put_other h3, put_other h2, put_other h1, hr, h.regs n hn]

theorem Place.answer {fl : Flags} {r : Nat} : p.answered os hw fl r .rax = word r := by
  rw [Place.answered, put_other (by exact nofun), put_other (by exact nofun), put_same]

theorem put_small {r : GReg → Nat} {d : GReg} (h : ∀ g, r g < 2 ^ 64) : ∀ g, put r d v g < 2 ^ 64 := fun g => by
  rw [put]
  split
  · exact word_lt v
  · exact h g

theorem Place.answered_small {fl : Flags} {r : Nat} : ∀ g, p.answered os hw fl r g < 2 ^ 64 :=
  put_small (put_small (put_small fun _ => word_lt _))

/-- **The instructions for `stop` end a thread** that stands out of every queue and has what it agreed to leave. -/
theorem Next.endI (hos : Serves img os) {m : Option SOp} (hm : Quiet m) (hp : Holds img p.at_ (endI m p.at_))
    (h1 : ∀ l, p.stand l = .out ∨ ∃ f, p.stand l = .fresh f)
    (h2 : ∀ val, (∀ b, p.own b → val b = p.val b) → p.deal.due p.own val) :
    Next img os hw W (Safe img os hw W G) k p := by
  refine .mfence (hp 0 _ rfl).1 (quiet_at (hp 0 _ rfl).2) (From.of ?_)
  refine .movRI (hp 1 _ rfl).1 (quiet_at (hp 1 _ rfl).2) (From.of ?_)
  refine .movRI (hp 2 _ rfl).1 (quiet_at (hp 2 _ rfl).2) (From.of ?_)
  refine .movRI (hp 3 _ rfl).1 (quiet_at (hp 3 _ rfl).2) (From.of ?_)
  refine .movRI (hp 4 _ rfl).1 (by rw [show img.ann _ = _ from (hp 4 _ rfl).2]; exact hm) (From.of ?_)
  generalize put (put (put p.reg .rdi 0) .rsi 0) .rdx 0 = r
  have h4 : put r .rax 4 .rax = 4 := put_word (small_word (by decide))
  refine .exit (hp 5 _ rfl).1 ?_ ?_ ?_ ?_ ?_ (quiet_at (hp 5 _ rfl).2) trivial h1 h2 <;>
    (dsimp only; rw [h4])
  · exact hos.ends
  · exact fun h => (hos.still h _).1
  · exact hos.maps 4 (.inr (.inl rfl)) _
  · exact hos.mute 4 (.inr (.inl rfl)) _
  · exact hos.within (.inr (.inl rfl))

/-- Register `s` of the text holds `v`. -/
def Says (y : Yard) (q : Place) (s v : Nat) : Prop :=
  match cellOf s with
  | .reg g => q.reg g = v
  | .slot i => wordOf q.val (y.word i) = v

/-- The place behind an instruction that puts `rax` into register `s` of the text. -/
structure Wrote (y : Yard) (s : Nat) (p q : Place) : Prop where
  at_ : q.at_ = p.at_ + 1
  reg : ∀ c, cellOf s ≠ .reg c → q.reg c = p.reg c
  val : ∀ b, (∀ i, cellOf s = .slot i → ¬ InWord (y.word i) b) → q.val b = p.val b
  own : q.own = p.own
  stand : q.stand = p.stand
  deal : q.deal = p.deal
  alone : q.alone = p.alone
  held : Says y q s (p.reg .rax)
  small : (∀ g, p.reg g < 2 ^ 64) → ∀ g, q.reg g < 2 ^ 64

/-- `rax` goes into register `s` of the text, which the thread owns where it is a word of private memory. -/
theorem From.putI (hy : Low y) (h1 : img.code p.at_ = some (putI s .rax)) (h2 : Quiet (img.ann p.at_))
    (hb : p.reg .rbp = 8 * y.base) (hr : p.reg .rax < 2 ^ 64)
    (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ ∀ b, InWord (y.word i) b → p.own b)
    (h : ∀ q, Wrote y s p q → From img os hw W G k q) : From img os hw W G k p := by
  rw [Lang.M0a.putI] at h1
  cases hc : cellOf s with
  | reg g =>
    rw [hc] at h1
    refine From.of (.movRR h1 h2 (h _ ⟨rfl, fun c hg => put_other fun h3 => hg (h3 ▸ hc), fun _ _ => rfl, rfl, rfl,
      rfl, rfl, by rw [Says, hc]; exact put_word hr, put_small⟩))
  | slot i =>
    rw [hc] at h1
    obtain ⟨h3, h4⟩ := hs i hc
    exact From.of (.store (w := y.word i) h1 h2 (slot_addr hy hb h3) h4 (h _ ⟨rfl, fun _ _ => rfl,
      fun b hb => if_neg (hb i hc), rfl, rfl, rfl, rfl, by rw [Says, hc]; exact wordOf_store hr, id⟩))

end Gabbro.Core.S.Ledger
