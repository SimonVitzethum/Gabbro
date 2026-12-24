module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Legs

/-
  A thread that can go on for ever as a text says (`Safe`), and rules for it: what holds at a place follows from what
  holds after its instruction (`From`). So a text is followed from its end to its start, piece by piece.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

theorem Case.mono {img : SImage} {os : Os} {hw : SHw} {W : Sites} {P P' : Nat → Sight → Prop} {k : Nat} {σ : Sight}
    (hP : ∀ k σ, P k σ → P' k σ) (h : Case img os hw W P k σ) : Case img os hw W P' k σ := by
  cases h with
  | step h1 h2 h0 h3 h4 h5 => exact .step h1 h2 h0 h3 h4 fun a b c d => hP _ _ (h5 a b c d)
  | look h1 h2 h3 h4 h5 h6 h7 h8 => exact .look h1 h2 h3 h4 h5 h6 (hP _ _ h7) fun a b c => hP _ _ (h8 a b c)
  | enter h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .enter h1 h2 h3 h4 h5 h6 h7 h8 h9 fun a b c => hP _ _ (h10 a b c)
  | take h1 h2 h0 h3 h4 h5 h6 h7 => exact .take h1 h2 h0 h3 h4 h5 h6 fun a b c d e f => hP _ _ (h7 a b c d e f)
  | leave h1 h2 h3 h4 h5 h0 h6 => exact .leave h1 h2 h3 h4 h5 h0 fun a b c d e => hP _ _ (h6 a b c d e)
  | share h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .share h1 h2 h3 h4 h5 h6 h7 h8 (hP _ _ h9)
  | call h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 =>
    exact .call h1 h2 h3 h4 h0 h5 h6 (fun a b => hP _ _ (h7 a b)) (fun a => hP _ _ (h8 a)) fun a b => hP _ _ (h9 a b)
  | exit h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 => exact .exit h1 h2 h3 h4 h0 h5 h6 h7 h8 h9
  | spawn Q R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact .spawn Q R h1 h2 h3 h4 h5 h6 h7 (fun a b c d e f => hP _ _ (h8 a b c d e f))
      (fun a b c d e f g => hP _ _ (h9 a b c d e f g))
      fun a b c d e => hP _ _ (h10 a b c d e)
  | join h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 h10 =>
    exact .join h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 fun a b c d e f g => hP _ _ (h10 a b c d e f g)
  | map h1 h2 h3 h4 h5 h6 h7 h0 h8 h9 =>
    exact .map h1 h2 h3 h4 h5 h6 h7 h0 (fun a b c d e f g i j k => hP _ _ (h8 a b c d e f g i j k))
      fun a b c => hP _ _ (h9 a b c)
  | unmap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .unmap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun a b => hP _ _ (h12 a b)) (hP _ _ h13)

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Nat → Sight → Prop)

/-- Thread `k`, which sees `σ`, is at a place of some set of places that are places of `G` or satisfy `Case`: it can go
    on as the text says until it comes to one of `G`. -/
def Safe (k : Nat) (σ : Sight) : Prop :=
  ∃ P : Nat → Sight → Prop, P k σ ∧ ∀ j τ, P j τ → τ.t.done = false → G j τ ∨ Case img os hw W P j τ

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G Q : Nat → Sight → Prop} {k : Nat} {σ : Sight}

theorem Safe.case (h : Safe img os hw W G k σ) (hd : σ.t.done = false) :
    G k σ ∨ Case img os hw W (Safe img os hw W G) k σ :=
  let ⟨P, h1, h2⟩ := h
  (h2 k σ h1 hd).imp_right fun h => h.mono fun _ _ h3 => ⟨P, h3, h2⟩

theorem Safe.there (h : G k σ) : Safe img os hw W G k σ := ⟨G, h, fun _ _ h _ => .inl h⟩

/-- No place. -/
def Never : Nat → Sight → Prop := fun _ _ => False

/-- Where every place of `G` leads on to one of `G`, a thread that can go on until `G` can go on for ever. -/
theorem Safe.closed (h : ∀ j τ, G j τ → τ.t.done = false → Case img os hw W (Safe img os hw W G) j τ)
    (h1 : Safe img os hw W G k σ) : Safe img os hw W Never k σ :=
  ⟨Safe img os hw W G, h1, fun j τ h2 hd => .inr ((h2.case hd).elim (h j τ · hd) id)⟩

/-- Places whose every step leads to one of them or to a safe one are safe. -/
theorem Safe.turning (h : ∀ j τ, Q j τ → τ.t.done = false →
    Case img os hw W (fun j τ => Q j τ ∨ Safe img os hw W G j τ) j τ) (h1 : Q k σ) : Safe img os hw W G k σ := by
  refine ⟨fun j τ => Q j τ ∨ Safe img os hw W G j τ, .inl h1, fun j τ h2 hd => ?_⟩
  rcases h2 with h2 | h2
  · exact .inr (h j τ h2 hd)
  · exact (h2.case hd).imp_right fun h => h.mono fun _ _ h3 => .inr h3

theorem Safe.of (h : Case img os hw W (Safe img os hw W G) k σ) : Safe img os hw W G k σ :=
  Safe.turning (Q := fun j τ => j = k ∧ τ = σ) (fun j τ h1 _ => by
    obtain ⟨rfl, rfl⟩ := h1
    exact h.mono fun _ _ h2 => .inr h2) ⟨rfl, rfl⟩

/-- What a text knows of a thread at a place: the registers, what the flags may be, the bytes it owns, what it reads in
    them, where it stands at each lock, whether its buffer is empty, whether it is the only thread, and what it has
    agreed with others. -/
structure Place where
  at_ : Nat
  reg : GReg → Nat
  flags : Flags → Prop
  own : Nat → Prop
  val : Bytes
  stand : Nat → Stand
  clean : Prop
  alone : Prop
  deal : Deal

/-- The thread that sees `σ` is at the place `p`. -/
structure Meets (σ : Sight) (p : Place) : Prop where
  rip : σ.t.rip = p.at_
  buf : σ.t.buf = []
  reg : σ.t.reg = p.reg
  flags : p.flags σ.t.flags
  own : ∀ b, σ.own b ↔ p.own b
  val : ∀ b, p.own b → σ.val b = p.val b
  stand : σ.stand = p.stand
  clean : p.clean → σ.clean
  alone : p.alone → σ.alone
  deal : σ.deal = p.deal

/-- The address an operand names at a place. -/
def Place.addr (p : Place) (o : Mem) : Nat := word (p.reg o.base + o.disp)

/-- Every thread at the place `p` is one of `P`. -/
def Into (P : Nat → Sight → Prop) (k : Nat) (p : Place) : Prop := ∀ σ, Meets σ p → P k σ

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Nat → Sight → Prop)

/-- The next instruction of every thread at the place `p` leads into `P`. -/
def Next (P : Nat → Sight → Prop) (k : Nat) (p : Place) : Prop := ∀ σ, Meets σ p → Case img os hw W P k σ

/-- Every thread at the place `p` is safe. -/
def From (k : Nat) (p : Place) : Prop := ∀ σ, Meets σ p → Safe img os hw W G k σ

end

variable {P : Nat → Sight → Prop} {p q : Place} {i : SInstr} {d c : GReg} {o : Mem} {v w l m f a : Nat}

theorem From.of (h : Next img os hw W (Safe img os hw W G) k p) : From img os hw W G k p := fun σ hσ => .of (h σ hσ)

theorem Meets.addr (h : Meets σ p) : σ.t.addr o = p.addr o := by rw [Thread.addr, h.reg]; rfl

/-- A register set to a word. -/
def put (r : GReg → Nat) (d : GReg) (v : Nat) : GReg → Nat := fun q => if q = d then word v else r q

theorem put_same {r : GReg → Nat} : put r d v d = word v := if_pos rfl

theorem put_other {r : GReg → Nat} (h : c ≠ d) : put r d v c = r c := if_neg h

/-- One local instruction that names no lock. -/
theorem Next.one (h1 : img.code p.at_ = some i) (h2 : Local i)
    (h3 : ∀ σ, Meets σ p → ∀ a, reach σ.t i = some a → ∀ b, a ≤ b → b < a + 8 → p.own b) (h4 : Quiet (img.ann p.at_))
    (h5 : ∀ σ start t' m', Meets σ p → Exec hw start σ.val σ.t i t' m' → ∃ q, Into P k q ∧
      Meets ⟨norm t', σ.own, mask σ.own (t'.view m'), σ.stand, cleaned i σ.clean, σ.alone, σ.deal⟩ q)
    (h0 : ∀ σ, Meets σ p → Sure σ.t i := by exact fun _ _ => ⟨nofun, nofun⟩) :
    Next img os hw W P k p := fun σ hσ => by
  rw [← hσ.rip] at h1 h4
  refine .step h1 h2 (h0 σ hσ) (fun a ha b hb hb' => (hσ.own b).mpr (h3 σ hσ a ha b hb hb')) h4 fun start t' m' h => ?_
  obtain ⟨q, h6, h7⟩ := h5 σ start t' m' hσ h
  exact h6 _ h7

/-- What a thread sees after an instruction that stores nothing. -/
theorem Meets.quiet {t' : Thread} {al cl : Prop} (h : Meets σ p) (h1 : t'.buf = σ.t.buf) (hr : t'.rip = q.at_)
    (hg : t'.reg = q.reg) (hf : q.flags t'.flags) (ho : q.own = p.own) (hv : q.val = p.val) (hs : q.stand = p.stand)
    (hc : q.clean → cl) (ha : q.alone → al) (hd : q.deal = p.deal := by rfl) :
    Meets ⟨norm t', σ.own, mask σ.own (t'.view σ.val), σ.stand, cl, al, σ.deal⟩ q where
  rip := hr
  buf := rfl
  reg := hg
  flags := hf
  own b := by rw [ho]; exact h.own b
  val b hb := by
    rw [ho] at hb
    show mask σ.own (t'.view σ.val) b = _
    rw [mask_in ((h.own b).mpr hb), view_empty (h1.trans h.buf), hv]
    exact h.val b hb
  stand := h.stand.trans hs.symm
  clean := hc
  alone := ha
  deal := h.deal.trans hd.symm

theorem Next.movRI (h1 : img.code p.at_ = some (.movRI d v)) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with at_ := p.at_ + 1, reg := put p.reg d v }) : Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | movRI => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then _ else σ.t.reg q) = _
        rw [hσ.reg]
        rfl) hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.movRR (h1 : img.code p.at_ = some (.movRR d c)) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with at_ := p.at_ + 1, reg := put p.reg d (p.reg c) }) : Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | movRR => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then word (σ.t.reg c) else σ.t.reg q) = _
        rw [hσ.reg]
        rfl) hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.alu {u : AluOp} (h1 : img.code p.at_ = some (.alu u d c)) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg d (u.eval (p.reg d) (p.reg c)), flags := fun _ => True }) :
    Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | alu => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then word (u.eval (σ.t.reg d) (σ.t.reg c)) else σ.t.reg q) = _
        rw [hσ.reg]
        rfl) trivial rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.cmp (h1 : img.code p.at_ = some (.cmp d c)) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with at_ := p.at_ + 1, flags := (· = cmpFlags (p.reg d) (p.reg c)) }) : Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | cmp => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) hσ.reg (by
        show cmpFlags (σ.t.reg d) (σ.t.reg c) = _
        rw [hσ.reg]) rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.jmp (h1 : img.code p.at_ = some (.jmp a)) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with at_ := a }) : Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | jmp => exact ⟨_, h, hσ.quiet rfl rfl hσ.reg hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩

/-- A jump on a condition: each way, with what the condition says. -/
theorem Next.jcc {cc : Cond} (h1 : img.code p.at_ = some (.jcc cc a)) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with at_ := a, flags := fun f => p.flags f ∧ cc.holds f = true })
    (h' : Into P k { p with at_ := p.at_ + 1, flags := fun f => p.flags f ∧ cc.holds f = false }) :
    Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | jccTaken _ _ h2 => exact ⟨_, h, hσ.quiet rfl rfl hσ.reg ⟨hσ.flags, h2⟩ rfl rfl rfl hσ.clean hσ.alone⟩
    | jccNext _ _ h2 =>
      exact ⟨_, h', hσ.quiet rfl (congrArg (· + 1) hσ.rip) hσ.reg ⟨hσ.flags, h2⟩ rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.load (h1 : img.code p.at_ = some (.load d o)) (h4 : Quiet (img.ann p.at_)) (h5 : p.addr o = 8 * w)
    (h6 : ∀ b, InWord w b → p.own b)
    (h : Into P k { p with at_ := p.at_ + 1, reg := put p.reg d (wordOf p.val w) }) :
    Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun σ hσ a ha b hb hb' => by
    cases ha
    rw [hσ.addr, h5] at hb hb'
    exact h6 b ⟨hb, hb'⟩) h4 (fun σ _ _ _ hσ hx => by
    cases hx with
    | load => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then word (read64 (σ.t.view σ.val) (σ.t.addr o)) else σ.t.reg q) = _
        rw [hσ.reg, view_empty hσ.buf, hσ.addr, h5]
        rw [show read64 σ.val (8 * w) = wordOf p.val w from read64_congr fun b c1 c2 => hσ.val b (h6 b ⟨c1, c2⟩)]
        rfl) hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩) fun σ hσ => ⟨nofun, fun a ha => by
    cases ha
    rw [hσ.addr, h5]
    exact Nat.dvd_mul_right 8 w⟩

theorem Next.store (h1 : img.code p.at_ = some (.store o c)) (h4 : Quiet (img.ann p.at_)) (h5 : p.addr o = 8 * w)
    (h6 : ∀ b, InWord w b → p.own b)
    (h : Into P k { p with at_ := p.at_ + 1, val := storeWord p.val w (p.reg c), clean := False }) :
    Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun σ hσ a ha b hb hb' => by
    cases ha
    rw [hσ.addr, h5] at hb hb'
    exact h6 b ⟨hb, hb'⟩) h4 (fun σ _ _ _ hσ hx => by
    cases hx with
    | store =>
      refine ⟨_, h, congrArg (· + 1) hσ.rip, rfl, hσ.reg, hσ.flags, hσ.own, fun b hb => ?_, hσ.stand, False.elim,
        hσ.alone, hσ.deal⟩
      show mask σ.own (Thread.view _ _) b = storeWord p.val w (p.reg c) b
      rw [mask_in ((hσ.own b).mpr hb), Thread.view]
      show List.foldl (fun (m : Bytes) (p : Pending) => p.apply m) σ.val (σ.t.buf ++ [_]) b = _
      rw [hσ.buf, hσ.addr, h5, hσ.reg]
      show Pending.apply _ σ.val b = Pending.apply _ p.val b
      show (if _ then _ else σ.val b) = (if _ then _ else p.val b)
      rw [hσ.val b hb]) fun σ hσ => ⟨nofun, fun a ha => by
    cases ha
    rw [hσ.addr, h5]
    exact Nat.dvd_mul_right 8 w⟩

/-- A fence empties the buffer. -/
theorem Next.mfence (h1 : img.code p.at_ = some .mfence) (h4 : Quiet (img.ann p.at_))
    (h : Into P k { p with at_ := p.at_ + 1, clean := True }) : Next img os hw W P k p :=
  .one h1 ⟨fun _ _ => ⟨nofun, nofun⟩, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | mfence => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) hσ.reg hσ.flags rfl rfl rfl id hσ.alone⟩

end Gabbro.Core.S.Ledger
