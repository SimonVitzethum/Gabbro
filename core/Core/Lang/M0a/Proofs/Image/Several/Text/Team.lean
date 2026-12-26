module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Open
public import Core.Lang.M0a.Proofs.Image.Several.Text.Section

/-
  Start, work, wait, for two contexts and one lock: context 0 starts context 1, visits the lock,
  waits for the end of context 1 and goes on with what that one left; context 1 does its job on bytes of its own, visits
  the lock and ends. Every instruction but the bodies is one of a template. Every run from the start of the machine,
  whatever the bodies are, has no race, one holder at a time and the discipline of the locks (`Team.legs`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard setI spawnI joinI endI testI cellOf)

/-- The numbers of the text: the lock `l`, the registers `c` and `s` of the start, what the templates know in each
    context, the bytes `G` context 1 is given and leaves with `V` true of what they hold, and where the bodies end: the
    visits at `b₀` and `b₁`, the job at `j`, the rest of context 0 at `t`, and its end at `r` where the host starts no
    context. -/
structure Plan where
  l : Nat
  c : Nat
  s : Nat
  y₀ : Yard
  y₁ : Yard
  G : Nat → Prop
  V : Bytes → Prop
  b₀ : Nat
  b₁ : Nat
  j : Nat
  t : Nat
  r : Nat

/-- What context 1 agrees to leave. -/
def Plan.leaves (π : Plan) (own : Nat → Prop) (val : Bytes) : Prop := (∀ b, π.G b → own b) ∧ π.V val

/-- The bytes of the two contexts. -/
def Plan.uses (π : Plan) (b : Nat) : Prop := (∃ i, i < 2 ^ 28 ∧ InWord (π.y₀.word i) b) ∨ π.G b

/-- The word of context 0 for the number of the thread. -/
def Plan.kid (π : Plan) (b : Nat) : Prop := InWord (π.y₀.word (π.y₀.kid π.c)) b

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Nat → Sight → Prop) (π : Plan)

/-- The text from `a` to `z` does the job: a thread that owns the bytes `G` comes safely to `z` with `V` true. -/
def Job (a z : Nat) : Prop :=
  ∀ k p, p.at_ = a → p.reg .rbp = 8 * π.y₁.base → p.reg .r8 = 0 → (∀ b, π.G b → p.own b) →
    (∀ q, q.at_ = z → q.stand = p.stand → q.deal = p.deal → q.reg .rbp = p.reg .rbp → q.reg .r8 = p.reg .r8 →
      q.own = p.own → (∀ b, ¬ π.G b → q.val b = p.val b) → π.V q.val → From img os hw W (Trail.free G) k q) → From img
          os hw W (Trail.free G) k p

/-- The text from `a` to `z` goes on with the bytes `G`, where `V` is true. -/
def Rest (a z : Nat) : Prop :=
  ∀ k p, p.at_ = a → (∀ b, π.G b → p.own b) → π.V p.val →
    (∀ q, q.at_ = z → q.stand = p.stand → q.deal = p.deal → From img os hw W (Trail.free G) k q) → From img os hw W
        (Trail.free G) k p

/-- The text of the two contexts. -/
structure Team : Prop where
  set₀ : Holds img 0 (setI π.y₀)
  starts : Holds img 2 (spawnI π.y₀ π.s π.c 2)
  tests : Holds img 15 (testI π.s π.r)
  sect₀ : Section img os hw W G π.y₀ (Spares π.kid) π.l 18 π.b₀
  waits : Holds img (π.b₀ + 3) (joinI π.y₀ π.c)
  rest : Rest img os hw W G π (π.b₀ + 9) π.t
  end₀ : ∃ m, Quiet m ∧ Holds img π.t (endI m π.t)
  gone : ∃ m, Quiet m ∧ Holds img π.r (endI m π.r)
  set₁ : Holds img (π.y₀.entry π.c) (setI π.y₁)
  job : Job img os hw W G π (π.y₀.entry π.c + 2) π.j
  sect₁ : Section img os hw W G π.y₁ (Spares π.G) π.l π.j π.b₁
  end₁ : ∃ m, Quiet m ∧ Holds img (π.b₁ + 3) (endI m (π.b₁ + 3))

/-- What the numbers of the plan have to satisfy: the words of the locks, private memory and the bytes `G` are apart. -/
structure Plan.Sound : Prop where
  serves : Serves img os
  fits₀ : Fits W π.y₀ π.l
  fits₁ : Fits W π.y₁ π.l
  context : img.decl.ctxOf (π.y₀.entry π.c, 0) = some (π.y₀.ctx π.c)
  number : π.y₀.ctx π.c < 2 ^ 64
  entry : π.y₀.entry π.c < 2 ^ 64
  stack : π.y₀.stack π.c < 2 ^ 64
  loaded : ∀ b, π.uses b → Covered os.loaded b ∧ ∀ l, ¬ W.Of l b
  locks : ∀ l b, W.Of l b → b < 2 ^ 64 → Covered os.loaded b
  kid : π.y₀.kid π.c < 2 ^ 28
  status : ∀ i, cellOf π.s = .slot i → i < 2 ^ 28 ∧ i ≠ π.y₀.kid π.c
  apart : ∀ b, π.G b → ∀ i, i < 2 ^ 28 → ¬ InWord (π.y₀.word i) b
  local_ : ∀ val val', (∀ b, π.G b → val b = val' b) → π.V val → π.V val'

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {π : Plan} {k : Walk Unit} {l r : Nat} {p q : Place} {y : Yard}

theorem free_cell {s : Nat} : ∀ c : S.GReg, c = .rbp ∨ c = .r8 ∨ c = .rax → cellOf s ≠ .reg c := by
  intro c hc e
  match s with
  | 0 | 1 | 2 | 3 | 4 => rcases hc with rfl | rfl | rfl <;> cases e
  | n + 5 => cases e

/-- The test of a register of the text: to `t` where it holds zero. -/
theorem From.test {s t v : Nat} (hy : Low y) (o : Holds img p.at_ (testI s t)) (hb : p.reg .rbp = 8 * y.base)
    (hz : p.reg .r8 = 0) (hv : v < 2 ^ 64) (h1 : Says y p s v)
    (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ ∀ b, InWord (y.word i) b → p.own b)
    (h : ∀ q, q.at_ = (if v = 0 then t else p.at_ + 3) → q.reg .rax = v → (∀ g, g ≠ .rax → q.reg g = p.reg g) → q.own =
        p.own →
      q.val = p.val → q.stand = p.stand → q.deal = p.deal → q.alone = p.alone → From img os hw W (Trail.free G) k q) :
    From img os hw W (Trail.free G) k p := by
  have go : ∀ u : Place, u.at_ = p.at_ + 1 → u.reg .rax = v → (∀ g, g ≠ .rax → u.reg g = p.reg g) → u.own = p.own →
      u.val = p.val → u.stand = p.stand → u.deal = p.deal → u.alone = p.alone → From img os hw W (Trail.free G) k u :=
          by
    intro u c1 c2 c3 c4 c5 c6 c7 c8
    have flag : ∀ f, f = cmpFlags (u.reg .rax) (u.reg .r8) → (Cond.holds .e f = true ↔ v = 0) := by
      rintro f rfl
      rw [c2, c3 .r8 nofun, hz]
      show decide (word v = word 0) = true ↔ _
      rw [word_id hv, word_zero]
      exact decide_eq_true_iff
    refine From.of (.cmp (by rw [c1]; exact (o 1 _ rfl).1) (by rw [c1]; exact (o 1 _ rfl).2) (From.of ?_))
    have o2 : img.code (u.at_ + 1) = some (.jcc .e t) := by rw [c1]; exact (o 2 _ rfl).1
    have o3 : img.ann (u.at_ + 1) = none := by rw [c1]; exact (o 2 _ rfl).2
    by_cases h2 : v = 0
    · exact .jcc o2 o3 (h _ (if_pos h2).symm c2 c3 c4 c5 c6 c7 c8) fun σ hσ =>
        absurd (hσ.flags.2.symm.trans ((flag _ hσ.flags.1).mpr h2)) Bool.false_ne_true
    · exact .jcc o2 o3 (fun σ hσ => absurd ((flag _ hσ.flags.1).mp hσ.flags.2) h2)
        (h _ ((congrArg (· + 2) c1).trans (if_neg h2).symm) c2 c3 c4 c5 c6 c7 c8)
  have o0 := o 0 _ rfl
  rw [Lang.M0a.getI] at o0
  rw [Says] at h1
  have e : ∀ w, w < 2 ^ 64 → put p.reg .rax w .rax = w := fun w h => put_word h
  cases hc : cellOf s with
  | reg g =>
    rw [hc] at o0 h1
    exact From.of (.movRR o0.1 o0.2 (go _ rfl (by rw [← h1] at hv ⊢; exact e _ hv)
      (fun g c1 => put_other c1) rfl rfl rfl rfl rfl))
  | slot i =>
    rw [hc] at o0 h1
    obtain ⟨h3, h4⟩ := hs i hc
    exact From.of (.load (w := y.word i) o0.1 o0.2 (slot_addr hy hb h3) h4 trivial (go _ rfl
      (by rw [← h1] at hv ⊢; exact e _ hv) (fun g c1 => put_other c1) rfl rfl rfl rfl rfl))

/-- A start and the test of whether a thread runs: to `t` where the host started none. -/
theorem From.start {s c t : Nat} (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (hy : Low y)
    (hos : Serves img os) (o : Holds img p.at_ (spawnI y s c p.at_)) (o' : Holds img (p.at_ + 13) (testI s t))
    (hb : p.reg .rbp = 8 * y.base) (hz : p.reg .r8 = 0) (he : y.entry c < 2 ^ 64)
    (hsp : y.stack c < 2 ^ 64) (hk : y.kid c < 2 ^ 28) (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ i ≠ y.kid c ∧
      ∀ b, InWord (y.word i) b → ¬ Q b ∧ p.own b)
    (h1 : ∀ b, Q b → p.own b) (h2 : ∀ b, InWord (y.word (y.kid c)) b → ¬ Q b ∧ p.own b)
    (h3 : ∀ r q, Begun y Q R s c r (p.at_ + 16) p q → From img os hw W (Trail.free G) k q)
    (h5 : ∀ q, Refused y s c t p q → From img os hw W (Trail.free G) k q)
    (h4 : ∀ (j : Walk Unit) q, Born Q R (y.entry c) (y.stack c) p q → From img os hw W (Trail.free G) j q) : From img
        os hw W (Trail.free G) k p := by
  have zero : word 0 = 0 := word_zero
  have rax : ∀ {q x : Place}, x.reg .rax < 2 ^ 64 → (∀ g, g ≠ .rax → x.reg g = q.reg g) → (∀ g, q.reg g < 2 ^ 64) →
      ∀ g, x.reg g < 2 ^ 64 := fun {q x} c1 c2 c3 g => by
    by_cases h : g = .rax
    · exact h ▸ c1
    · exact c2 g h ▸ c3 g
  have same : ∀ {q x : Place} {v : Nat}, (∀ g, g ≠ .rax → x.reg g = q.reg g) → x.val = q.val → Says y q s v →
      Says y x s v := by
    intro q x v c1 c2 c3
    rw [Says] at c3 ⊢
    cases hc : cellOf s with
    | reg g =>
      rw [hc] at c3
      exact (c1 g fun c4 => free_cell g (.inr (.inr c4)) hc).trans c3
    | slot i =>
      rw [hc] at c3
      show wordOf x.val _ = v
      rw [c2]
      exact c3
  refine From.of (.spawnI Safe.kind (g₀ := ()) (g₁ := ()) Q R hy hos o hb he hsp hk hs h1 h2 ⟨trivial, fun _ _ => trivial⟩
    ⟨trivial, fun _ _ => trivial⟩ (fun r q d => ?_) (fun q d => ?_)
    (fun j q hj d σ τ _ _ hτ => .born (g := ()) hj trivial (h4 ⟨(), j⟩ q d τ hτ)) (fun _ _ _ _ => trivial)
      fun _ _ _ _ => trivial)
  · refine From.test (t := t) hy (d.at_ ▸ o') ((d.reg .rbp nofun nofun nofun nofun nofun nofun
      (free_cell _ (.inl rfl))).trans ((congrArg word hb).trans (word_id hy.word))) ((d.reg .r8 nofun nofun nofun nofun
        nofun nofun (free_cell _ (.inr (.inl rfl)))).trans ((congrArg word hz).trans zero)) (small_word (by decide))
            d.held
      (fun i hi => ⟨(hs i hi).1, fun b hb => (d.own b).mpr ((hs i hi).2.2 b hb)⟩) fun x c1 c0 c2 c3 c4 c5 c6 _ => ?_
    exact h3 r x ⟨c1.trans ((if_neg nofun).trans (congrArg (· + 3) d.at_)), fun g d1 d2 d3 d4 d5 d6 d7 =>
      (c2 g d1).trans (d.reg g d1 d2 d3 d4 d5 d6 d7), fun b => by rw [c3]; exact d.own b, by rw [c4]; exact d.val,
      by rw [c4]; exact d.kid, same c2 c4 d.held, d.small, d.fresh, c5.trans d.stand, c6.trans d.deal,
      rax (c0 ▸ small_word (by decide)) c2 d.words⟩
  · refine From.test (t := t) hy (d.at_ ▸ o') ((d.reg .rbp nofun nofun nofun nofun nofun nofun
      (free_cell _ (.inl rfl))).trans ((congrArg word hb).trans (word_id hy.word))) ((d.reg .r8 nofun nofun nofun nofun
        nofun nofun (free_cell _ (.inr (.inl rfl)))).trans ((congrArg word hz).trans zero)) (small_word (by decide))
            d.held
      (fun i hi => ⟨(hs i hi).1, fun b hb => by rw [d.own]; exact ((hs i hi).2.2 b hb).2⟩) fun x c1 c0 c2 c3 c4 c5 c6
          c7 => ?_
    exact h5 x ⟨c1.trans (if_pos rfl), fun g d1 d2 d3 d4 d5 d6 d7 =>
      (c2 g d1).trans (d.reg g d1 d2 d3 d4 d5 d6 d7), c3.trans d.own, by rw [c4]; exact d.val,
      same c2 c4 d.held, c5.trans d.stand, c6.trans d.deal, c7.trans d.alone,
      rax (c0 ▸ small_word (by decide)) c2 d.words⟩

/-- The first instructions of a context. -/
theorem From.set_ (hy : Low y) (o : Holds img p.at_ (setI y))
    (h : ∀ q, q.at_ = p.at_ + 2 → q.reg .rbp = 8 * y.base → q.reg .r8 = 0 → q.own = p.own → q.val = p.val →
      q.stand = p.stand → q.deal = p.deal → From img os hw W (Trail.free G) k q) : From img os hw W (Trail.free G) k p
          := by
  have e1 : put (put p.reg .rbp (8 * y.base)) .r8 0 .rbp = 8 * y.base := put_apart nofun (put_word hy.word)
  have e2 : put (put p.reg .rbp (8 * y.base)) .r8 0 .r8 = 0 := put_same.trans word_zero
  refine From.of (.movRI (o 0 _ rfl).1 (o 0 _ rfl).2 (From.of ?_))
  exact .movRI (o 1 _ rfl).1 (o 1 _ rfl).2 (h _ rfl e1 e2 rfl rfl rfl rfl)

/-- A thread that stands at no lock is ready for one. -/
theorem ready_out (h : ∀ l, p.stand l = .out) : Ready W l p := ⟨h l, fun l => .inl (h l), fun l' h1 => by cases (h l').symm.trans h1⟩

/-- The end of a thread, where a trail tells nothing. -/
theorem silent_end {F : Nat → Sight → Prop} {k : Walk Unit} {m : Option SOp} (σ τ : Sight)
    (_ : σ.t.rip = p.at_ + 4) (_ : σ.t.reg .rbp = p.reg .rbp) (_ : σ.stand = p.stand)
    (_ : Calling p (p.at_ + 5) 4 0 τ) : ∃ g, ((Trail.free F).link k.tale σ .on τ g ∨
      m = none ∧ g = k.tale) ∧ ∀ ρ, Calling p (p.at_ + 5) 4 0 ρ → ∃ g', (Trail.free F).link g ρ .gone ρ g' :=
  ⟨(), .inl trivial, fun _ _ => ⟨(), trivial⟩⟩

/-- **Context 1 is safe** from its first instruction on, and leaves what it agreed to. -/
theorem Team.second_safe (h : Team img os hw W G π) (g : π.Sound img os W) (h1 : p.at_ = π.y₀.entry π.c)
    (h2 : ∀ b, p.own b ↔ π.G b) (h3 : ∀ l, p.stand l = .out) (h4 : p.deal.due = π.leaves) :
    From img os hw W (Trail.free G) k p := by
  refine From.set_ g.fits₁.high (h1 ▸ h.set₁) fun u a1 a2 a3 a4 _ a6 a7 => ?_
  refine h.job k u (by rw [a1, h1]) a2 a3 (fun b hb => by rw [a4]; exact (h2 b).mpr hb)
    fun v c1 c2 c3 c4 c5 c6 _ c8 => ?_
  have hv : ∀ l, v.stand l = .out := fun l => by rw [c2, a6]; exact h3 l
  refine From.visit (Z := π.G) g.fits₁.seats h.sect₁ c1 (ready_out hv) (c4.trans a2) (c5.trans a3)
    (fun b hb => ⟨by rw [c6, a4]; exact (h2 b).mpr hb, fun h5 => (g.loaded b (.inr hb)).2 π.l (.inr h5)⟩)
    fun w d1 d2 d3 _ _ d5 => ?_
  obtain ⟨m, e1, e2⟩ := h.end₁
  refine From.of (.endI Safe.kind g.serves e1 (d1 ▸ e2) (by rw [d2]; exact hv) (fun val e3 => ?_) silent_end)
  rw [d3, c3, a7, h4]
  refine ⟨fun b hb => (d5 b hb).1, g.local_ _ _ (fun b hb => ?_) c8⟩
  exact (d5 b hb).2.symm.trans (e3 b (d5 b hb).1).symm

/-- **Context 0 is safe** from the start of the machine on, and so is the one it starts. -/
theorem Team.first_safe (h : Team img os hw W G π) (g : π.Sound img os W) (h1 : p.at_ = 0)
    (h2 : ∀ b, π.uses b → p.own b) (h3 : ∀ l, p.stand l = .out)
    (h5 : p.deal = ⟨fun _ _ => True, fun _ => none⟩) : From img os hw W (Trail.free G) k p := by
  refine From.set_ g.fits₀.high (h1 ▸ h.set₀) fun v a1 a2 a3 a4 _ a6 a7 => ?_
  have slot₀ : ∀ i, i < 2 ^ 28 → ∀ b, InWord (π.y₀.word i) b → ¬ π.G b ∧ v.own b := fun i hi b hb =>
    ⟨fun h6 => g.apart b h6 i hi hb, by rw [a4]; exact h2 b (.inl ⟨i, hi, hb⟩)⟩
  have hout : ∀ l, v.stand l = .out := fun l => by rw [a6]; exact h3 l
  have at₀ : v.at_ = 2 := by rw [a1, h1]
  refine From.start (s := π.s) (c := π.c) (t := π.r) π.G π.leaves g.fits₀.high g.serves (by rw [at₀]; exact h.starts)
    (by rw [at₀]; exact h.tests) a2 a3 g.entry g.stack g.kid (fun i hi =>
      ⟨(g.status i hi).1, (g.status i hi).2, slot₀ i (g.status i hi).1⟩) (fun b hb => by
        rw [a4]; exact h2 b (.inr hb)) (slot₀ _ g.kid) (fun r w d => ?_) (fun w d => ?_) fun j w d => ?_
  · have keep : ∀ {c : S.GReg} {x : Nat}, c ≠ .rax → c ≠ .rcx → c ≠ .rdx → c ≠ .rsi → c ≠ .rdi → c ≠ .r11 →
        cellOf π.s ≠ .reg c → v.reg c = x → x < 2 ^ 64 → w.reg c = x := fun e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
      (d.reg _ e1 e2 e3 e4 e5 e6 e7).trans ((congrArg word e8).trans (word_id e9))
    have base : w.reg .rbp = 8 * π.y₀.base :=
      keep nofun nofun nofun nofun nofun nofun (free_cell _ (.inl rfl)) a2 g.fits₀.high.word
    have zero : w.reg .r8 = 0 :=
      keep nofun nofun nofun nofun nofun nofun (free_cell _ (.inr (.inl rfl))) a3 (Nat.two_pow_pos 64)
    have wout : ∀ l, w.stand l = .out := fun l => by rw [d.stand]; exact hout l
    refine From.visit (Z := π.kid) g.fits₀.seats h.sect₀ (by rw [d.at_, at₀]) (ready_out wout) base zero
      (fun b hb => ⟨(d.own b).mpr (slot₀ _ g.kid b hb), g.fits₀.keeps _ b g.kid hb⟩) fun x e1 e2 e3 e4 _ e5 => ?_
    have x1 : x.deal = v.deal.started r ⟨(π.y₀.entry π.c, 0), π.leaves⟩ := e3.trans d.deal
    refine From.of (.joinI Safe.kind (y := π.y₀) (c := π.c) (j := r) (K := ⟨(π.y₀.entry π.c, 0), π.leaves⟩) g.fits₀.high
      g.serves (e1 ▸ h.waits) e4 g.kid g.number ⟨fun b hb => (e5 b hb).1, ?_⟩ trivial
      (Nat.lt_of_lt_of_le d.small (Nat.sub_le _ _)) ?_ g.context (fun _ _ _ _ => trivial)
      fun got z f _ τ _ _ c =>
        .link (g := ()) trivial fun _ => (?_ : From img os hw W (Trail.free G) k z) τ c)
    · exact (read64_congr fun b f1 f2 => (e5 b ⟨f1, f2⟩).2).trans d.kid
    · rw [x1]
      exact Function.update_self ..
    · obtain ⟨f1, f2⟩ := f.brings
      refine h.rest k z (by rw [f.at_, e1]) (fun b hb => (f.own b).mpr (.inl (f1 b hb)))
        (g.local_ _ _ (fun b hb => mask_in (f1 b hb)) f2) fun z' i1 i2 i3 => ?_
      obtain ⟨m, i4, i5⟩ := h.end₀
      refine From.of (.endI Safe.kind g.serves i4 (i1 ▸ i5) (by rw [i2, f.stand, e2]; exact wout) (fun _ _ => ?_) silent_end)
      rw [i3, f.deal, x1, a7, h5]
      trivial
  · obtain ⟨m, i4, i5⟩ := h.gone
    refine From.of (.endI Safe.kind g.serves i4 (d.at_ ▸ i5) (by rw [d.stand]; exact hout) (fun _ _ => ?_) silent_end)
    rw [d.deal, a7, h5]
    trivial
  · exact h.second_safe g d.at_ d.own d.stand (by rw [d.deal])

end Gabbro.Core.S.Ledger
