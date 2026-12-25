module

public import Core.Lang.M0a.Proofs.Image.Several.Crew.Legs

/-
  A thread that can go on for ever as a text says (`Safe`), and rules for it: what holds at a place follows from what
  holds after its instruction (`From`). So a text is followed from its end to its start, piece by piece.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

theorem Case.mono {img : SImage} {os : Os} {hw : SHw} {W : Sites} {P P' : How → Nat → Sight → Prop} {k : Nat}
    {σ : Sight} (hP : ∀ w k σ, P w k σ → P' w k σ) (h : Case img os hw W P k σ) : Case img os hw W P' k σ := by
  cases h with
  | step h1 h2 h0 h3 h4 h5 => exact .step h1 h2 h0 h3 h4 fun a b c d => hP _ _ _ (h5 a b c d)
  | look h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    exact .look h1 h2 h3 h4 h5 h6 h7 (hP _ _ _ h8) fun a b c => hP _ _ _ (h9 a b c)
  | enter h1 h2 h3 h4 h5 h6 => exact .enter h1 h2 h3 h4 h5 fun a b c => hP _ _ _ (h6 a b c)
  | take h1 h2 h0 h3 h4 h5 h6 h7 => exact .take h1 h2 h0 h3 h4 h5 h6 fun a b c d e f => hP _ _ _ (h7 a b c d e f)
  | leave h1 h2 h3 h4 h5 h0 h6 => exact .leave h1 h2 h3 h4 h5 h0 fun a b c => hP _ _ _ (h6 a b c)
  | call h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 =>
    exact .call h1 h2 h3 h4 h0 h5 h6 (fun a b => hP _ _ _ (h7 a b)) (fun a => hP _ _ _ (h8 a)) fun a b =>
      hP _ _ _ (h9 a b)
  | exit h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 h10 => exact .exit h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 (hP _ _ _ h10)
  | spawn Q R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    exact .spawn Q R h1 h2 h3 h4 h5 h6 h7 (fun a b c d e f => hP _ _ _ (h8 a b c d e f))
      (fun a b c d e f g => hP _ _ _ (h9 a b c d e f g))
      (fun a b c d e f => hP _ _ _ (h10 a b c d e f)) h11
  | join h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 h10 =>
    exact .join h1 h2 h3 h4 h0 h5 h6 h7 h8 h9 fun a b c d e f g => hP _ _ _ (h10 a b c d e f g)
  | map h1 h2 h3 h4 h5 h6 h7 h0 h8 h9 =>
    exact .map h1 h2 h3 h4 h5 h6 h7 h0 (fun a b c d e f g i j k => hP _ _ _ (h8 a b c d e f g i j k))
      fun a b c => hP _ _ _ (h9 a b c)
  | unmap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 =>
    exact .unmap h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 (fun a b => hP _ _ _ (h12 a b)) (hP _ _ _ h13)

/-- What follows a thread through a text beside its sight, a tale of `Γ`: the stations of each tale; how the tale goes
    on where an instruction shows something, a mark or a call (`link`); the tale of a thread that is started (`born`);
    the addresses an instruction that shows nothing may read or write (`still`); and where a thread may wait for the
    end of another (`waits`). An instruction that shows nothing leaves the tale. -/
structure Trail (Γ : Type) where
  there : Γ → Nat → Sight → Prop
  link : Γ → Sight → How → Sight → Γ → Prop
  born : Γ → Sight → Nat → Sight → Γ → Prop
  still : Γ → Nat → Prop
  waits : Γ → Sight → Prop

/-- A thread and its tale. -/
structure Walk (Γ : Type) where
  tale : Γ
  thread : Nat

/-- The next instruction of the thread shows nothing. -/
def Silent (img : SImage) (σ : Sight) : Prop := img.ann σ.t.rip = none ∧ img.code σ.t.rip ≠ some .syscall

variable {Γ : Type}

/-- The next instruction of the thread, whose tale is `g`, shows nothing and reaches only what the tale lets it. -/
def Trail.Rests (G : Trail Γ) (img : SImage) (g : Γ) (σ : Sight) : Prop :=
  Silent img σ ∧ ∀ i a, img.code σ.t.rip = some i → reach σ.t i = some a → G.still g a

/-- Thread `j` sees `τ` after the thread `k` stepped from `σ` in the way `w`, and is at one of the places `P`, with a
    tale that goes on that of `k`. -/
def Trail.Past (G : Trail Γ) (img : SImage) (P : Walk Γ → Sight → Prop) (k : Walk Γ) (σ : Sight) (w : How) (j : Nat)
    (τ : Sight) : Prop :=
  ∃ g, (w ≠ .gone → P ⟨g, j⟩ τ) ∧
    (j = k.thread ∧ (G.link k.tale σ w τ g ∨ G.Rests img k.tale σ ∧ w = .on ∧ g = k.tale) ∨
      j ≠ k.thread ∧ G.born k.tale σ j τ g)

/-- Where the thread calls for the end of another, its tale lets it wait. -/
def Trail.Waits (G : Trail Γ) (img : SImage) (os : Os) (g : Γ) (σ : Sight) : Prop :=
  img.code σ.t.rip = some .syscall → ∀ j, os.awaits (σ.t.reg .rax) σ.t.args = some j → G.waits g σ

/-- The trail without stations. -/
def Trail.shut (G : Trail Γ) : Trail Γ := { G with there := fun _ _ _ => False }

/-- No place. -/
def Never : Nat → Sight → Prop := fun _ _ => False

/-- A trail that tells nothing. -/
def Trail.free (P : Nat → Sight → Prop) : Trail Unit :=
  ⟨fun _ => P, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ => True, fun _ _ => True⟩

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ)

/-- The next instruction of thread `k`, which sees `σ`, leads into `P`, and waits for another thread only where the tale
    lets it. -/
structure Goes (P : Walk Γ → Sight → Prop) (k : Walk Γ) (σ : Sight) : Prop where
  case : Case img os hw W (G.Past img P k σ) k.thread σ
  waits : G.Waits img os k.tale σ

/-- Thread `k`, which sees `σ`, is at a place of some set of places that are stations or satisfy `Case`: it can go
    on as the text says until it comes to a station of its tale. -/
def Safe (k : Walk Γ) (σ : Sight) : Prop :=
  ∃ P : Walk Γ → Sight → Prop, P k σ ∧ ∀ j τ, P j τ → τ.t.done = false →
    G.there j.tale j.thread τ ∨ Case img os hw W (G.Past img P j τ) j.thread τ

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {Q P P' : Walk Γ → Sight → Prop} {k : Walk Γ}
  {σ τ : Sight} {w' : How} {j : Nat} {g : Γ}

theorem Trail.Past.mono (h : G.Past img P k σ w' j τ) (hP : ∀ k σ, P k σ → P' k σ) : G.Past img P' k σ w' j τ :=
  let ⟨g, h1, h2⟩ := h
  ⟨g, fun h3 => hP _ _ (h1 h3), h2⟩

theorem Safe.case (h : Safe img os hw W G k σ) (hd : σ.t.done = false) :
    G.there k.tale k.thread σ ∨ Case img os hw W (G.Past img (Safe img os hw W G) k σ) k.thread σ :=
  let ⟨P, h1, h2⟩ := h
  (h2 k σ h1 hd).imp_right fun h => h.mono fun _ _ _ h4 => h4.mono fun _ _ h3 => ⟨P, h3, h2⟩

theorem Safe.there (h : G.there k.tale k.thread σ) : Safe img os hw W G k σ :=
  ⟨fun k => G.there k.tale k.thread, h, fun _ _ h _ => .inl h⟩

/-- Where every station leads on to one, a thread that can go on until a station can go on for ever. -/
theorem Safe.closed (h : ∀ (j : Walk Γ) τ, G.there j.tale j.thread τ → τ.t.done = false →
    Case img os hw W (G.Past img (Safe img os hw W G) j τ) j.thread τ)
    (h1 : Safe img os hw W G k σ) : Safe img os hw W G.shut k σ :=
  ⟨Safe img os hw W G, h1, fun j τ h2 hd => .inr ((h2.case hd).elim (h j τ · hd) id)⟩

/-- A thread that can go on for ever is at a place that satisfies `Case`. -/
theorem Safe.goes (h : Safe img os hw W G.shut k σ) (hd : σ.t.done = false) :
    Case img os hw W (G.Past img (Safe img os hw W G.shut) k σ) k.thread σ := (h.case hd).resolve_left id

/-- Places whose every step leads to one of them or to a safe one are safe. -/
theorem Safe.turning (h : ∀ j τ, Q j τ → τ.t.done = false →
    Case img os hw W (G.Past img (fun j τ => Q j τ ∨ Safe img os hw W G j τ) j τ) j.thread τ) (h1 : Q k σ) :
    Safe img os hw W G k σ := by
  refine ⟨fun j τ => Q j τ ∨ Safe img os hw W G j τ, .inl h1, fun j τ h2 hd => ?_⟩
  rcases h2 with h2 | h2
  · exact .inr (h j τ h2 hd)
  · exact (h2.case hd).imp_right fun h => h.mono fun _ _ _ h4 => h4.mono fun _ _ h3 => .inr h3

theorem Safe.of (h : Case img os hw W (G.Past img (Safe img os hw W G) k σ) k.thread σ) : Safe img os hw W G k σ :=
  Safe.turning (Q := fun j τ => j = k ∧ τ = σ) (fun j τ h1 _ => by
    obtain ⟨rfl, rfl⟩ := h1
    exact h.mono fun _ _ _ h4 => h4.mono fun _ _ h2 => .inr h2) ⟨rfl, rfl⟩

theorem Trail.Past.rest (hs : G.Rests img k.tale σ) (h : P k τ) : G.Past img P k σ .on k.thread τ :=
  ⟨k.tale, fun _ => h, .inl ⟨rfl, .inr ⟨hs, rfl, rfl⟩⟩⟩

theorem Trail.Past.link (hl : G.link k.tale σ w' τ g) (h : w' ≠ .gone → P ⟨g, k.thread⟩ τ) :
    G.Past img P k σ w' k.thread τ :=
  ⟨g, h, .inl ⟨rfl, .inl hl⟩⟩

theorem Trail.Past.born (hj : j ≠ k.thread) (hl : G.born k.tale σ j τ g) (h : P ⟨g, j⟩ τ) : G.Past img P k σ w' j τ :=
  ⟨g, fun _ => h, .inr ⟨hj, hl⟩⟩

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
def Into (P : Walk Γ → Sight → Prop) (k : Walk Γ) (p : Place) : Prop := ∀ σ, Meets σ p → P k σ

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ)

/-- The next instruction of every thread at the place `p` leads into `P`. -/
def Next (P : Walk Γ → Sight → Prop) (k : Walk Γ) (p : Place) : Prop :=
  ∀ σ, Meets σ p → Goes img os hw W G P k σ

/-- A step from the place `p` to the place `q` that shows something leads into `P`. -/
def Passes (P : Walk Γ → Sight → Prop) (k : Walk Γ) (p q : Place) : Prop :=
  ∀ σ τ, Meets σ p → Meets τ q → G.Past img P k σ .on k.thread τ

/-- Every thread at the place `p` is safe. -/
def From (k : Walk Γ) (p : Place) : Prop := ∀ σ, Meets σ p → Safe img os hw W G k σ

end

variable {p q : Place} {i : SInstr} {d c : GReg} {o : Mem} {v w l m f a : Nat}

theorem From.of (h : Next img os hw W G (Safe img os hw W G) k p) : From img os hw W G k p :=
  fun σ hσ => .of (h σ hσ).case

theorem Meets.addr (h : Meets σ p) : σ.t.addr o = p.addr o := by rw [Thread.addr, h.reg]; rfl

/-- A register set to a word. -/
def put (r : GReg → Nat) (d : GReg) (v : Nat) : GReg → Nat := fun q => if q = d then word v else r q

theorem put_same {r : GReg → Nat} : put r d v d = word v := if_pos rfl

theorem put_other {r : GReg → Nat} (h : c ≠ d) : put r d v c = r c := if_neg h

theorem Goes.mono (h : Goes img os hw W G P k σ) (hP : ∀ k σ, P k σ → P' k σ) : Goes img os hw W G P' k σ :=
  ⟨h.case.mono fun _ _ _ h => h.mono hP, h.waits⟩

/-- An instruction that is no call waits for no thread. -/
theorem no_wait (h : img.code a = some i) (hi : i ≠ .syscall) (ha : σ.t.rip = a) : G.Waits img os g σ := fun h1 => by
  rw [ha, h] at h1
  exact absurd (Option.some.inj h1) hi

theorem quiet_none : Quiet none := nofun

theorem quiet_at (h : img.ann a = none) : Quiet (img.ann a) := h ▸ quiet_none

/-- One local instruction that names no lock, and may show something. -/
theorem Next.some_ (h1 : img.code p.at_ = some i) (h2 : Local i)
    (h3 : ∀ σ, Meets σ p → ∀ a, reach σ.t i = some a → ∀ b, a ≤ b → b < a + 8 → p.own b) (h4 : Quiet (img.ann p.at_))
    (h5 : ∀ σ start t' m', Meets σ p → Exec hw start σ.val σ.t i t' m' → ∃ q, Passes img G P k p q ∧
      Meets ⟨norm t', σ.own, mask σ.own (t'.view m'), σ.stand, cleaned i σ.clean, σ.alone, σ.deal⟩ q)
    (h0 : ∀ σ, Meets σ p → Sure σ.t i := by exact fun _ _ => ⟨nofun, nofun⟩) :
    Next img os hw W G P k p := fun σ hσ => by
  refine ⟨?_, no_wait h1 h2.2.1 hσ.rip⟩
  rw [← hσ.rip] at h1 h4
  refine .step h1 h2 (h0 σ hσ) (fun a ha b hb hb' => (hσ.own b).mpr (h3 σ hσ a ha b hb hb')) h4 fun start t' m' h => ?_
  obtain ⟨q, h6, h7⟩ := h5 σ start t' m' hσ h
  exact h6 _ _ hσ h7

theorem Meets.rests (h : Meets σ p) (h1 : img.ann p.at_ = none) (h2 : img.code p.at_ = some i) (h3 : i ≠ .syscall)
    (h4 : ∀ a, reach σ.t i = some a → G.still g a := by exact fun _ h => nomatch h) : G.Rests img g σ := by
  refine ⟨⟨h.rip ▸ h1, by rw [h.rip, h2]; exact fun h4 => h3 (Option.some.inj h4)⟩, fun x a h5 h6 => ?_⟩
  rw [h.rip, h2] at h5
  cases h5
  exact h4 a h6

/-- A step that shows nothing. -/
theorem Passes.rest (h1 : img.ann p.at_ = none) (h2 : img.code p.at_ = some i) (h3 : i ≠ .syscall) (h : Into P k q)
    (hs : ∀ σ, Meets σ p → ∀ a, reach σ.t i = some a → G.still k.tale a) :
    Passes img G P k p q := fun σ τ h4 h5 => .rest (h4.rests h1 h2 h3 (hs σ h4)) (h τ h5)

/-- Where a trail tells nothing, a step may show anything. -/
theorem Passes.free {F : Nat → Sight → Prop} {P : Walk Unit → Sight → Prop} {k : Walk Unit} (h : Into P k q) :
    Passes img (Trail.free F) P k p q := fun _ τ _ h1 => .link (g := ()) trivial fun _ => h τ h1

/-- One local instruction that shows nothing, and reaches only what the tale lets it. -/
theorem Next.one (h1 : img.code p.at_ = some i) (h2 : Local i)
    (h3 : ∀ σ, Meets σ p → ∀ a, reach σ.t i = some a → ∀ b, a ≤ b → b < a + 8 → p.own b) (h4 : img.ann p.at_ = none)
    (h5 : ∀ σ start t' m', Meets σ p → Exec hw start σ.val σ.t i t' m' → ∃ q, Into P k q ∧
      Meets ⟨norm t', σ.own, mask σ.own (t'.view m'), σ.stand, cleaned i σ.clean, σ.alone, σ.deal⟩ q)
    (h0 : ∀ σ, Meets σ p → Sure σ.t i := by exact fun _ _ => ⟨nofun, nofun⟩)
    (hs : ∀ σ, Meets σ p → ∀ a, reach σ.t i = some a → G.still k.tale a := by exact fun _ _ _ h => nomatch h) :
    Next img os hw W G P k p :=
  .some_ h1 h2 h3 (quiet_at h4) (fun σ s t' m' h6 h7 => let ⟨q, h8, h9⟩ := h5 σ s t' m' h6 h7
    ⟨q, .rest h4 h1 h2.2.1 h8 hs, h9⟩) h0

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

theorem Next.movRI (h1 : img.code p.at_ = some (.movRI d v)) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with at_ := p.at_ + 1, reg := put p.reg d v }) : Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | movRI => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then _ else σ.t.reg q) = _
        rw [hσ.reg]
        rfl) hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.movRR (h1 : img.code p.at_ = some (.movRR d c)) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with at_ := p.at_ + 1, reg := put p.reg d (p.reg c) }) : Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | movRR => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then word (σ.t.reg c) else σ.t.reg q) = _
        rw [hσ.reg]
        rfl) hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.alu {u : AluOp} (h1 : img.code p.at_ = some (.alu u d c)) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with
      at_ := p.at_ + 1, reg := put p.reg d (u.eval (p.reg d) (p.reg c)), flags := fun _ => True }) :
    Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | alu => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then word (u.eval (σ.t.reg d) (σ.t.reg c)) else σ.t.reg q) = _
        rw [hσ.reg]
        rfl) trivial rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.cmp (h1 : img.code p.at_ = some (.cmp d c)) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with at_ := p.at_ + 1, flags := (· = cmpFlags (p.reg d) (p.reg c)) }) : Next img os hw W G P k p
        :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | cmp => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) hσ.reg (by
        show cmpFlags (σ.t.reg d) (σ.t.reg c) = _
        rw [hσ.reg]) rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.jmp (h1 : img.code p.at_ = some (.jmp a)) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with at_ := a }) : Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | jmp => exact ⟨_, h, hσ.quiet rfl rfl hσ.reg hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩

/-- A jump on a condition: each way, with what the condition says. -/
theorem Next.jcc {cc : Cond} (h1 : img.code p.at_ = some (.jcc cc a)) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with at_ := a, flags := fun f => p.flags f ∧ cc.holds f = true })
    (h' : Into P k { p with at_ := p.at_ + 1, flags := fun f => p.flags f ∧ cc.holds f = false }) :
    Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | jccTaken _ _ h2 => exact ⟨_, h, hσ.quiet rfl rfl hσ.reg ⟨hσ.flags, h2⟩ rfl rfl rfl hσ.clean hσ.alone⟩
    | jccNext _ _ h2 =>
      exact ⟨_, h', hσ.quiet rfl (congrArg (· + 1) hσ.rip) hσ.reg ⟨hσ.flags, h2⟩ rfl rfl rfl hσ.clean hσ.alone⟩

theorem Next.load (h1 : img.code p.at_ = some (.load d o)) (h4 : img.ann p.at_ = none) (h5 : p.addr o = 8 * w)
    (h6 : ∀ b, InWord w b → p.own b) (hs : G.still k.tale (8 * w))
    (h : Into P k { p with at_ := p.at_ + 1, reg := put p.reg d (wordOf p.val w) }) :
    Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun σ hσ a ha b hb hb' => by
    cases ha
    rw [hσ.addr, h5] at hb hb'
    exact h6 b ⟨hb, hb'⟩) h4 (fun σ _ _ _ hσ hx => by
    cases hx with
    | load => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) (by
        show (fun q => if q = d then word (read64 (σ.t.view σ.val) (σ.t.addr o)) else σ.t.reg q) = _
        rw [hσ.reg, view_empty hσ.buf, hσ.addr, h5]
        rw [show read64 σ.val (8 * w) = wordOf p.val w from read64_congr fun b c1 c2 => hσ.val b (h6 b ⟨c1, c2⟩)]
        rfl) hσ.flags rfl rfl rfl hσ.clean hσ.alone⟩) (fun σ hσ => ⟨nofun, fun a ha => by
    cases ha
    rw [hσ.addr, h5]
    exact Nat.dvd_mul_right 8 w⟩) fun σ hσ a ha => by
    cases ha
    rw [hσ.addr, h5]
    exact hs

theorem Next.store (h1 : img.code p.at_ = some (.store o c)) (h4 : img.ann p.at_ = none) (h5 : p.addr o = 8 * w)
    (h6 : ∀ b, InWord w b → p.own b) (hs : G.still k.tale (8 * w))
    (h : Into P k { p with at_ := p.at_ + 1, val := storeWord p.val w (p.reg c), clean := False }) :
    Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun σ hσ a ha b hb hb' => by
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
      rw [hσ.val b hb]) (fun σ hσ => ⟨nofun, fun a ha => by
    cases ha
    rw [hσ.addr, h5]
    exact Nat.dvd_mul_right 8 w⟩) fun σ hσ a ha => by
    cases ha
    rw [hσ.addr, h5]
    exact hs

/-- A fence empties the buffer. -/
theorem Next.mfence (h1 : img.code p.at_ = some .mfence) (h4 : img.ann p.at_ = none)
    (h : Into P k { p with at_ := p.at_ + 1, clean := True }) : Next img os hw W G P k p :=
  .one h1 ⟨nofun, nofun, nofun⟩ (fun _ _ _ h => nomatch h) h4 fun σ _ _ _ hσ hx => by
    cases hx with
    | mfence => exact ⟨_, h, hσ.quiet rfl (congrArg (· + 1) hσ.rip) hσ.reg hσ.flags rfl rfl rfl id hσ.alone⟩

end Gabbro.Core.S.Ledger
