module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Open

/-
  Start, work, wait, for two contexts and one lock: context 0 makes the lock ready, starts context 1, visits the lock,
  waits for the end of context 1 and goes on with what that one left; context 1 does its job on bytes of its own, visits
  the lock and ends. Every instruction but the bodies is one of a template. Every run from the start of the machine,
  whatever the bodies are, has no race, one holder at a time and the discipline of the locks (`Team.legs`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a (Yard setI opensI homeI spawnI joinI endI testI cellOf)

/-- The numbers of the text: the lock `l` with its first free node `f`, the nodes `m₀` and `m₁`, the registers `c` and
    `s` of the start, what the templates know in each context, the bytes `G` context 1 leaves with `V` true of what
    they hold, and where the bodies end: the visits at `b₀` and `b₁`, the job at `j`, the rest of context 0 at `t`, and
    its end at `r` where the host starts no context. -/
structure Plan where
  l : Nat
  f : Nat
  m₀ : Nat
  m₁ : Nat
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

/-- The bytes context 1 is given. -/
def Plan.gives (π : Plan) (b : Nat) : Prop :=
  InWord π.m₁ b ∨ InWord (π.y₁.word (π.y₁.node π.l)) b ∨ InWord (π.y₁.word (π.y₁.before π.l)) b ∨ π.G b

/-- The bytes the two contexts and the lock use. -/
def Plan.uses (π : Plan) (W : Sites) (b : Nat) : Prop :=
  (InWord (W.tail π.l) b ∨ InWord π.f b ∨ W.keeps π.l b) ∨ (InWord π.m₀ b ∨ InWord π.m₁ b) ∨
    (∃ i, i < 2 ^ 28 ∧ (InWord (π.y₀.word i) b ∨ InWord (π.y₁.word i) b)) ∨ π.G b

/-- The word of context 0 for the number of the thread. -/
def Plan.kid (π : Plan) (b : Nat) : Prop := InWord (π.y₀.word (π.y₀.kid π.c)) b

section

variable (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Nat → Sight → Prop) (π : Plan)

/-- The text from `a` to `z` does the job: a thread that owns the bytes `G` comes safely to `z` with `V` true. -/
def Job (a z : Nat) : Prop :=
  ∀ k p, p.at_ = a → p.reg .rbp = 8 * π.y₁.base → p.reg .r8 = 0 → (∀ b, π.G b → p.own b) →
    (∀ q, q.at_ = z → q.stand = p.stand → q.deal = p.deal → q.reg .rbp = p.reg .rbp → q.reg .r8 = p.reg .r8 →
      q.own = p.own → (∀ b, ¬ π.G b → q.val b = p.val b) → π.V q.val → From img os hw W G k q) → From img os hw W G k p

/-- The text from `a` to `z` goes on with the bytes `G`, where `V` is true. -/
def Rest (a z : Nat) : Prop :=
  ∀ k p, p.at_ = a → (∀ b, π.G b → p.own b) → π.V p.val →
    (∀ q, q.at_ = z → q.stand = p.stand → q.deal = p.deal → From img os hw W G k q) → From img os hw W G k p

/-- The text of the two contexts. -/
structure Team : Prop where
  set₀ : Holds img 0 (setI π.y₀)
  opens : Holds img 2 (opensI π.y₀ (fun _ => π.f) [π.l])
  home₀ : Holds img 9 (homeI π.y₀ π.l)
  starts : Holds img 12 (spawnI π.y₀ π.s π.c 12)
  tests : Holds img 25 (testI π.s π.r)
  sect₀ : Section img os hw W G π.y₀ (Spares π.kid) π.l 28 π.b₀
  waits : Holds img (π.b₀ + 5) (joinI π.y₀ π.c)
  rest : Rest img os hw W G π (π.b₀ + 11) π.t
  end₀ : ∃ m, Quiet m ∧ Holds img π.t (endI m π.t)
  gone : ∃ m, Quiet m ∧ Holds img π.r (endI m π.r)
  set₁ : Holds img (π.y₀.entry π.c) (setI π.y₁)
  home₁ : Holds img (π.y₀.entry π.c + 2) (homeI π.y₁ π.l)
  job : Job img os hw W G π (π.y₀.entry π.c + 5) π.j
  sect₁ : Section img os hw W G π.y₁ (Spares π.G) π.l π.j π.b₁
  end₁ : ∃ m, Quiet m ∧ Holds img (π.b₁ + 5) (endI m (π.b₁ + 5))

/-- What the numbers of the plan have to satisfy: nodes, private memories and the bytes `G` are apart. -/
structure Plan.Sound : Prop where
  serves : Serves img os
  fits₀ : Fits W π.y₀ π.l
  fits₁ : Fits W π.y₁ π.l
  context : img.decl.ctxOf (π.y₀.entry π.c, 0) = some (π.y₀.ctx π.c)
  number : π.y₀.ctx π.c < 2 ^ 64
  entry : π.y₀.entry π.c < 2 ^ 64
  stack : π.y₀.stack π.c < 2 ^ 64
  loaded : ∀ b, π.uses W b → Covered os.loaded b
  nodes : W.node π.l π.f ∧ W.node π.l π.m₀ ∧ W.node π.l π.m₁
  small : 8 * π.f < 2 ^ 64 ∧ 8 * π.m₀ < 2 ^ 64 ∧ 8 * π.m₁ < 2 ^ 64
  first₀ : 8 * π.y₀.first π.l < 2 ^ 64 ∧ word (8 * π.y₀.first π.l + 8 * π.y₀.base) = 8 * π.m₀
  first₁ : 8 * π.y₁.first π.l < 2 ^ 64 ∧ word (8 * π.y₁.first π.l + 8 * π.y₁.base) = 8 * π.m₁
  differ : π.m₀ ≠ π.f ∧ π.m₁ ≠ π.f ∧ π.m₀ ≠ π.m₁
  kid : π.y₀.kid π.c < 2 ^ 28 ∧ π.y₀.kid π.c ≠ π.y₀.node π.l ∧ π.y₀.kid π.c ≠ π.y₀.before π.l
  status : ∀ i, cellOf π.s = .slot i → i < 2 ^ 28 ∧ i ≠ π.y₀.kid π.c ∧ i ≠ π.y₀.node π.l
  apart : ∀ i i', i < 2 ^ 28 → i' < 2 ^ 28 → π.y₀.word i ≠ π.y₁.word i'
  own : ∀ b, π.G b → ¬ W.keeps π.l b ∧ ¬ InWord (W.tail π.l) b ∧ (∀ w, W.node π.l w → ¬ InWord w b) ∧
    ∀ i, i < 2 ^ 28 → ¬ InWord (π.y₀.word i) b ∧ ¬ InWord (π.y₁.word i) b
  local_ : ∀ val val', (∀ b, π.G b → val b = val' b) → π.V val → π.V val'

end

variable {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Nat → Sight → Prop}
  {π : Plan} {k l r : Nat} {p q : Place} {y : Yard}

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
      q.val = p.val → q.stand = p.stand → q.deal = p.deal → q.alone = p.alone → From img os hw W G k q) :
    From img os hw W G k p := by
  have go : ∀ u : Place, u.at_ = p.at_ + 1 → u.reg .rax = v → (∀ g, g ≠ .rax → u.reg g = p.reg g) → u.own = p.own →
      u.val = p.val → u.stand = p.stand → u.deal = p.deal → u.alone = p.alone → From img os hw W G k u := by
    intro u c1 c2 c3 c4 c5 c6 c7 c8
    have flag : ∀ f, f = cmpFlags (u.reg .rax) (u.reg .r8) → (Cond.holds .e f = true ↔ v = 0) := by
      rintro f rfl
      rw [c2, c3 .r8 nofun, hz]
      show decide (word v = word 0) = true ↔ _
      rw [word_id hv, word_zero]
      exact decide_eq_true_iff
    refine From.of (.cmp (by rw [c1]; exact (o 1 _ rfl).1) (by rw [c1]; exact quiet_at (o 1 _ rfl).2) (From.of ?_))
    have o2 : img.code (u.at_ + 1) = some (.jcc .e t) := by rw [c1]; exact (o 2 _ rfl).1
    have o3 : Quiet (img.ann (u.at_ + 1)) := by rw [c1]; exact quiet_at (o 2 _ rfl).2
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
    exact From.of (.movRR o0.1 (quiet_at o0.2) (go _ rfl (by rw [← h1] at hv ⊢; exact e _ hv)
      (fun g c1 => put_other c1) rfl rfl rfl rfl rfl))
  | slot i =>
    rw [hc] at o0 h1
    obtain ⟨h3, h4⟩ := hs i hc
    exact From.of (.load (w := y.word i) o0.1 (quiet_at o0.2) (slot_addr hy hb h3) h4 (go _ rfl
      (by rw [← h1] at hv ⊢; exact e _ hv) (fun g c1 => put_other c1) rfl rfl rfl rfl rfl))

/-- A start and the test of whether a thread runs: to `t` where the host started none. -/
theorem From.start {s c t : Nat} (Q : Nat → Prop) (R : (Nat → Prop) → Bytes → Prop) (hy : Low y)
    (hos : Serves img os) (o : Holds img p.at_ (spawnI y s c p.at_)) (o' : Holds img (p.at_ + 13) (testI s t))
    (hb : p.reg .rbp = 8 * y.base) (hz : p.reg .r8 = 0) (he : y.entry c < 2 ^ 64)
    (hsp : y.stack c < 2 ^ 64) (hk : y.kid c < 2 ^ 28) (hs : ∀ i, cellOf s = .slot i → i < 2 ^ 28 ∧ i ≠ y.kid c ∧
      ∀ b, InWord (y.word i) b → ¬ Q b ∧ p.own b)
    (h1 : ∀ b, Q b → p.own b) (h2 : ∀ b, InWord (y.word (y.kid c)) b → ¬ Q b ∧ p.own b)
    (h3 : ∀ r q, Begun y Q R s c r (p.at_ + 16) p q → From img os hw W G k q)
    (h5 : ∀ q, Refused y s c t p q → From img os hw W G k q)
    (h4 : ∀ j q, Born Q R (y.entry c) (y.stack c) p q → From img os hw W G j q) : From img os hw W G k p := by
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
  refine From.of (.spawnI Q R hy hos o hb he hsp hk hs h1 h2 (fun r q d => ?_) (fun q d => ?_) h4)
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
theorem From.set_ (hy : Fits W y l) (o : Holds img p.at_ (setI y))
    (h : ∀ q, q.at_ = p.at_ + 2 → q.reg .rbp = 8 * y.base → q.reg .r8 = 0 → q.own = p.own → q.val = p.val →
      q.stand = p.stand → (p.alone → q.alone) → q.deal = p.deal → From img os hw W G k q) : From img os hw W G k p := by
  have e1 : put (put p.reg .rbp (8 * y.base)) .r8 0 .rbp = 8 * y.base := by
    refine put_apart nofun (put_word hy.high.word)
  have e2 : put (put p.reg .rbp (8 * y.base)) .r8 0 .r8 = 0 := put_same.trans word_zero
  refine From.of (.movRI (o 0 _ rfl).1 (quiet_at (o 0 _ rfl).2) (From.of ?_))
  exact .movRI (o 1 _ rfl).1 (quiet_at (o 1 _ rfl).2)
    (h _ rfl e1 e2 rfl rfl rfl id rfl)

/-- **Context 1 is safe** from its first instruction on, and leaves what it agreed to. -/
theorem Team.second_safe (h : Team img os hw W G π) (g : π.Sound img os W) (h1 : p.at_ = π.y₀.entry π.c)
    (h2 : ∀ b, p.own b ↔ π.gives b) (h3 : p.stand π.l = .out)
    (h4 : ∀ l, p.stand l = .out ∨ ∃ f, p.stand l = .fresh f) (h5 : p.deal.due = π.leaves) :
    From img os hw W G k p := by
  refine From.set_ g.fits₁ (h1 ▸ h.set₁) fun q a1 a2 a3 a4 a5 a6 _ a7 => ?_
  have o1 : ∀ b, InWord (π.y₁.word (π.y₁.node π.l)) b → q.own b := fun b hb => by
    rw [a4]
    exact (h2 b).mpr (.inr (.inl hb))
  refine From.home (y := π.y₁) (l := π.l) (m := π.m₁) g.fits₁.seats (by rw [a1, h1]; exact h.home₁) a2 g.first₁.1
    g.first₁.2 o1 fun u b1 b2 b3 _ b5 b6 _ b7 _ => ?_
  have hown : u.own = p.own := b3.trans a4
  refine h.job k u (by rw [b1, a1, h1]) ((b2 .rbp nofun).trans a2) ((b2 .r8 nofun).trans a3)
    (fun b hb => by rw [hown]; exact (h2 b).mpr (.inr (.inr (.inr hb)))) fun v c1 c2 c3 c4 c5 c6 c7 c8 => ?_
  have hv : v.stand = p.stand := c2.trans (b6.trans a6)
  have vown : v.own = p.own := c6.trans hown
  have mine : ∀ i, i < 2 ^ 28 → (∀ b, InWord (π.y₁.word i) b → p.own b) → ∀ b, InWord (π.y₁.word i) b → v.own b :=
    fun i _ ho b hb => by rw [vown]; exact ho b hb
  have node : Slot π.y₁ v (π.y₁.node π.l) (8 * π.m₁) := by
    refine ⟨mine _ g.fits₁.node fun b hb => (h2 b).mpr (.inr (.inl hb)), ?_⟩
    refine (read64_congr fun b d1 d2 => c7 b fun d3 => ?_).trans b5.val
    exact ((g.own b d3).2.2.2 _ g.fits₁.node).2 ⟨d1, d2⟩
  refine From.visit (Z := π.G) (m := π.m₁) g.fits₁ h.sect₁ c1
    ⟨c4.trans ((b2 .rbp nofun).trans a2), c5.trans ((b2 .r8 nofun).trans a3), node,
      mine _ g.fits₁.before fun b hb => (h2 b).mpr (.inr (.inr (.inl hb))), g.small.2.2, g.nodes.2.2,
      fun b hb => by rw [vown]; exact (h2 b).mpr (.inl hb), by rw [hv]; exact h3, fun l' m' n' d1 => ?_⟩
    (fun b hb => ?_) fun n w d1 d2 d3 _ d5 => ?_
  · rw [hv] at d1
    rcases h4 l' with d2 | ⟨_, d2⟩ <;> cases d2.symm.trans d1
  · obtain ⟨d1, _, d3, d4⟩ := g.own b hb
    exact ⟨by rw [vown]; exact (h2 b).mpr (.inr (.inr (.inr hb))), d3 _ g.nodes.2.2, d1,
      (d4 _ g.fits₁.node).2, (d4 _ g.fits₁.before).2⟩
  · obtain ⟨m, e1, e2⟩ := h.end₁
    refine From.of (.endI g.serves e1 (d1 ▸ e2) (by rw [d2, hv]; exact h4) fun val e3 => ?_)
    rw [d3, c3, b7, a7, h5]
    refine ⟨fun b hb => (d5 b hb).1, g.local_ _ _ (fun b hb => ?_) c8⟩
    exact (d5 b hb).2.symm.trans (e3 b (d5 b hb).1).symm

/-- **Context 0 is safe** from the start of the machine on, and so is the one it starts. -/
theorem Team.first_safe (h : Team img os hw W G π) (g : π.Sound img os W) (h1 : p.at_ = 0)
    (h2 : ∀ b, π.uses W b → p.own b)
    (h3 : ∀ l, p.stand l = .fresh π.f) (h4 : p.alone) (h5 : p.deal = ⟨fun _ _ => True, fun _ => none⟩) :
    From img os hw W G k p := by
  refine From.set_ g.fits₀ (h1 ▸ h.set₀) fun q a1 a2 a3 a4 _ a6 a7 a8 => ?_
  have one : ∀ {b}, OfLocks W (· ∈ [π.l]) (fun _ => π.f) b ↔
      InWord (W.tail π.l) b ∨ InWord π.f b ∨ W.keeps π.l b := fun {b} =>
    ⟨fun ⟨x, hx, h⟩ => by cases List.mem_singleton.mp hx; exact h, fun h => ⟨_, List.mem_singleton.mpr rfl, h⟩⟩
  refine From.opens (y := π.y₀) (ls := [π.l]) (f := fun _ => π.f) ⟨List.nodup_cons.mpr
      ⟨List.not_mem_nil, List.nodup_nil⟩,
      fun x hx => ?_, fun x hx => ?_⟩ (by rw [a1, h1]; exact h.opens) (a7 h4)
    (fun l _ => by rw [a6]; exact h3 l) (fun b hb => by rw [a4]; exact h2 b (.inl (one.mp hb)))
    fun u b1 b2 b3 _ b5 b6 b7 _ => ?_
  · cases List.mem_singleton.mp hx
    exact ⟨g.fits₀.tail, g.fits₀.room⟩
  · cases List.mem_singleton.mp hx
    exact ⟨g.nodes.1, g.small.1⟩
  have hout : ∀ l, u.stand l = .out ∨ ∃ f, u.stand l = .fresh f := fun l => by
    rw [b5]
    by_cases hl : l = π.l
    · exact .inl (opened_at (List.mem_singleton.mpr hl))
    · rw [opened_not fun h => hl (List.mem_singleton.mp h), a6, h3]
      exact .inr ⟨_, rfl⟩
  have hl : u.stand π.l = .out := (b5 _).trans (opened_at (List.mem_singleton.mpr rfl))
  have own : ∀ b, π.uses W b → ¬ W.keeps π.l b → ¬ InWord (W.tail π.l) b → ¬ InWord π.f b → u.own b :=
    fun b c0 c1 c2 c3 => (b3 b).mpr ⟨fun c4 => (one.mp c4).elim c2 fun c4 => c4.elim c3 c1, by rw [a4]; exact h2 b c0⟩
  have ownNode : ∀ {m b}, (InWord m b → π.uses W b) → W.node π.l m → m ≠ π.f → InWord m b → u.own b := fun c0 c1 c2 c3
      =>
    own _ (c0 c3) (fun c4 => W.keeps_node _ _ _ _ c4 c1 c3) (fun c4 => W.node_tail _ _ (word_same c3 c4 ▸ c1))
      fun c4 => c2 (word_same c3 c4)
  have ownSlot : ∀ {y : Yard}, Fits W y π.l → (∀ i, i < 2 ^ 28 → ∀ b, InWord (y.word i) b → π.uses W b) →
      ∀ i, i < 2 ^ 28 → ∀ b, InWord (y.word i) b → u.own b :=
    fun hy hu i hi b hb => own b (hu i hi b hb) (hy.keeps i b hi hb) (fun c4 => hy.tails i hi (word_same hb c4))
      fun c4 => hy.clear i hi (word_same hb c4 ▸ g.nodes.1)
  have use₀ : ∀ i, i < 2 ^ 28 → ∀ b, InWord (π.y₀.word i) b → π.uses W b := fun i hi b hb =>
    .inr (.inr (.inl ⟨i, hi, .inl hb⟩))
  have use₁ : ∀ i, i < 2 ^ 28 → ∀ b, InWord (π.y₁.word i) b → π.uses W b := fun i hi b hb =>
    .inr (.inr (.inl ⟨i, hi, .inr hb⟩))
  refine From.home (y := π.y₀) (l := π.l) (m := π.m₀) g.fits₀.seats (by rw [b1, a1, h1]; exact h.home₀)
    ((b2 .rbp nofun nofun).trans a2) g.first₀.1 g.first₀.2 (ownSlot g.fits₀ use₀ _ g.fits₀.node)
    fun v c1 c2 c3 _ c5 c6 _ c8 _ => ?_
  have notGiven : ∀ i, i < 2 ^ 28 → ∀ b, InWord (π.y₀.word i) b → ¬ π.gives b := by
    rintro i hi b hb (d1 | d1 | d1 | d1)
    · exact g.fits₀.clear i hi (word_same hb d1 ▸ g.nodes.2.2)
    · exact g.apart _ _ hi g.fits₁.node (word_same hb d1)
    · exact g.apart _ _ hi g.fits₁.before (word_same hb d1)
    · exact ((g.own b d1).2.2.2 i hi).1 hb
  have slot₀ : ∀ i, i < 2 ^ 28 → ∀ b, InWord (π.y₀.word i) b → ¬ π.gives b ∧ v.own b := fun i hi b hb =>
    ⟨notGiven i hi b hb, by rw [c3]; exact ownSlot g.fits₀ use₀ i hi b hb⟩
  have at₀ : v.at_ = 12 := by rw [c1, b1, a1, h1]; rfl
  refine From.start (s := π.s) (c := π.c) (t := π.r) π.gives π.leaves g.fits₀.high g.serves
      (by rw [at₀]; exact h.starts)
    (by rw [at₀]; exact h.tests) ((c2 .rbp nofun).trans ((b2 .rbp nofun nofun).trans a2))
    ((c2 .r8 nofun).trans ((b2 .r8 nofun nofun).trans a3)) g.entry g.stack g.kid.1 (fun i hi =>
        ⟨(g.status i hi).1, (g.status i hi).2.1, slot₀ i (g.status i hi).1⟩) (fun b hb => ?_)
    (slot₀ _ g.kid.1) (fun r w d => ?_) (fun w d => ?_) fun j w d => ?_
  · rw [c3]
    rcases hb with d1 | d1 | d1 | d1
    · exact ownNode (fun d2 => .inr (.inl (.inr d2))) g.nodes.2.2 g.differ.2.1 d1
    · exact ownSlot g.fits₁ use₁ _ g.fits₁.node b d1
    · exact ownSlot g.fits₁ use₁ _ g.fits₁.before b d1
    · obtain ⟨e1, e2, e3, _⟩ := g.own b d1
      exact own b (.inr (.inr (.inr d1))) e1 e2 (e3 _ g.nodes.1)
  · have w1 : w.stand = u.stand := d.stand.trans c6
    have keep : ∀ {c : S.GReg} {x : Nat}, c ≠ .rax → c ≠ .rcx → c ≠ .rdx → c ≠ .rsi → c ≠ .rdi → c ≠ .r11 →
        cellOf π.s ≠ .reg c → v.reg c = x → x < 2 ^ 64 → w.reg c = x := fun e1 e2 e3 e4 e5 e6 e7 e8 e9 =>
      (d.reg _ e1 e2 e3 e4 e5 e6 e7).trans ((congrArg word e8).trans (word_id e9))
    have base : w.reg .rbp = 8 * π.y₀.base := by
      exact keep nofun nofun nofun nofun nofun nofun (free_cell _ (.inl rfl))
        ((c2 .rbp nofun).trans ((b2 .rbp nofun nofun).trans a2)) g.fits₀.high.word
    have zero : w.reg .r8 = 0 :=
      keep nofun nofun nofun nofun nofun nofun (free_cell _ (.inr (.inl rfl)))
        ((c2 .r8 nofun).trans ((b2 .r8 nofun nofun).trans a3)) (Nat.two_pow_pos 64)
    have o1 : ∀ i, i < 2 ^ 28 → ∀ b, InWord (π.y₀.word i) b → w.own b := fun i hi b hb =>
      (d.own b).mpr (slot₀ i hi b hb)
    have node : wordOf w.val (π.y₀.word (π.y₀.node π.l)) = 8 * π.m₀ := by
      refine (read64_congr fun b e1 e2 => d.val b (fun e3 => ?_) fun i hi e3 => ?_).trans c5.val
      · exact g.kid.2.1 (word_one (word_same e3 ⟨e1, e2⟩))
      · exact (g.status i hi).2.2 (word_one (word_same e3 ⟨e1, e2⟩))
    refine From.visit (Z := π.kid) (m := π.m₀) g.fits₀ h.sect₀ (by rw [d.at_, at₀])
      ⟨base, zero, ⟨o1 _ g.fits₀.node, node⟩, o1 _ g.fits₀.before, g.small.2.1, g.nodes.2.1, fun b hb => ?_,
        by rw [w1]; exact hl, fun l' m' n' e1 => ?_⟩ (fun b hb => ?_) fun n x e1 e2 e3 e4 e5 => ?_
    · refine (d.own b).mpr ⟨?_, by rw [c3]; exact ownNode (fun d2 => .inr (.inl (.inl d2))) g.nodes.2.1 g.differ.1 hb⟩
      rintro (e1 | e1 | e1 | e1)
      · exact g.differ.2.2 (word_same hb e1)
      · exact g.fits₁.clear _ g.fits₁.node (word_same hb e1 ▸ g.nodes.2.1)
      · exact g.fits₁.clear _ g.fits₁.before (word_same hb e1 ▸ g.nodes.2.1)
      · exact (g.own b e1).2.2.1 _ g.nodes.2.1 hb
    · rw [w1] at e1
      rcases hout l' with e2 | ⟨_, e2⟩ <;> cases e2.symm.trans e1
    · refine ⟨o1 _ g.kid.1 b hb, fun e1 => ?_, g.fits₀.keeps _ b g.kid.1 hb, fun e1 => ?_, fun e1 => ?_⟩
      · exact g.fits₀.clear _ g.kid.1 (word_same hb e1 ▸ g.nodes.2.1)
      · exact g.kid.2.1 (word_one (word_same hb e1))
      · exact g.kid.2.2 (word_one (word_same hb e1))
    · have x1 : x.deal = v.deal.started r ⟨(π.y₀.entry π.c, 0), π.leaves⟩ := e3.trans d.deal
      refine From.of (.joinI (y := π.y₀) (c := π.c) (j := r) (K := ⟨(π.y₀.entry π.c, 0), π.leaves⟩)
        g.fits₀.high g.serves
        (e1 ▸ h.waits) e4.base g.kid.1 g.number ⟨fun b hb => (e5 b hb).1, ?_⟩
        (Nat.lt_of_lt_of_le d.small (Nat.sub_le _ _)) ?_
            g.context fun got z f => ?_)
      · exact (read64_congr fun b f1 f2 => (e5 b ⟨f1, f2⟩).2).trans d.kid
      · rw [x1]
        exact Function.update_self ..
      · obtain ⟨f1, f2⟩ := f.brings
        refine h.rest k z (by rw [f.at_, e1]) (fun b hb => (f.own b).mpr (.inl (f1 b hb)))
          (g.local_ _ _ (fun b hb => mask_in (f1 b hb)) f2) fun z' i1 i2 i3 => ?_
        obtain ⟨m, i4, i5⟩ := h.end₀
        refine From.of (.endI g.serves i4 (i1 ▸ i5) (by rw [i2, f.stand, e2, w1]; exact hout) fun _ _ => ?_)
        rw [i3, f.deal, x1, c8, b7, a8, h5]
        trivial
  · obtain ⟨m, i4, i5⟩ := h.gone
    refine From.of (.endI g.serves i4 (d.at_ ▸ i5) (by rw [d.stand, c6]; exact hout) fun _ _ => ?_)
    rw [d.deal, c8, b7, a8, h5]
    trivial
  · refine h.second_safe g d.at_ d.own ?_ (fun l => ?_) (by rw [d.deal])
    · rw [d.stand, c6, hl]
      rfl
    · rw [d.stand, c6]
      rcases hout l with e1 | ⟨f, e1⟩
      · exact .inl (by rw [e1]; rfl)
      · exact .inr ⟨f, by rw [e1]; rfl⟩

end Gabbro.Core.S.Ledger
