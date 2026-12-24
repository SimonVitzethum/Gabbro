module

public import Core.Trusted.Axiomatic.Memory
public import Core.Trusted.Axiomatic.Thread.Base2
public import Core.Trusted.Proofs.Memory.Order.Forward
import Init.Omega

/-
  Litmus shapes machine B forbids, each over every execution of a well-formed event structure with the runtime of the
  language: message passing, store buffering and independent reads of independent writes with sequentially consistent
  accesses, load buffering at every order, the coherence of one place, two read-modify-writes, mixed widths, and a
  buffer handed over through a device. Contexts, places and values are free; a premise names only the events of the
  shape. What the weaker orders allow is in `AllowB`.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

variable {x : Execution}

/-- Event `i` is the access `e` through the handle `h`. -/
@[expose] def At (x : Execution) (i : Nat) (h : Handle) (e : Event) : Prop := ∃ a d, x.event i = some (.access h e a d)

/-- No crash is in the execution. -/
@[expose] def NoCrash (x : Execution) : Prop := ∀ k, ¬ (x.event k = some .crash ∨ x.event k = some .crashWarm)

/-- The read `r` finds the word as it was before the update `u`: it names no update, or one that happened before `u`. -/
@[expose] def Before (x : Execution) (r : Event) (u : Nat) : Prop := r.rf = none ∨ ∃ v, r.rf = some v ∧ Hb x v u

theorem At.updates {i l : Nat} {h : Handle} {e : Event} (hi : At x i h e) (hw : e.kind.writes = true) (hl : e.loc = l) :
    x.Updates i l := by
  obtain ⟨a, d, hi⟩ := hi
  exact .inl (.inl ⟨h, e, a, d, hi, hw, hl⟩)

theorem At.meets {i : Nat} {h : Handle} {e : Event} {p : Bytes} (hi : At x i h e) (hm : e.part.meets p = true) :
    x.Meets i p := by
  obtain ⟨a, d, hi⟩ := hi
  intro h' e' a' d' hi'
  cases hi.symm.trans hi'
  exact hm

/-- **A read misses no write that happens before it.** The four coherence shapes and message passing rest on this. -/
theorem sees (R : Runtime x) (hn : NoCrash x) {i j : Nat} {h h' : Handle} {w r : Event} (hi : At x i h w)
    (hj : At x j h' r) (hw : w.kind.writes = true) (hr : r.kind ≠ .write) (hl : w.loc = r.loc)
    (hm : w.part.meets r.part = true) (hb : Hb x i j) : ¬ Before x r i := by
  have hs : x.SurelySurvives i r.loc j := fun k hk => (hn k hk).elim
  obtain ⟨a, d, hj⟩ := hj
  rintro (h0 | ⟨v, h1, h2⟩)
  · exact R.fresh j h' r a d hj hr h0 i (hi.updates hw hl) (hi.meets hm) hb hs
  · exact (R.coherent j h' r a d v hj h1).2 i (hi.updates hw hl) (hi.meets hm) h2 hb hs

/-- A read stands behind the event it names, and does not happen before it. -/
theorem source_before (R : Runtime x) {j v : Nat} {h : Handle} {r : Event} (hj : At x j h r) (hv : r.rf = some v) :
    v < j ∧ ¬ Hb x j v := by
  obtain ⟨a, d, hj⟩ := hj
  rcases R.readsFrom j h r a d v hj hv with ⟨_, _, _, _, _, _, _, _, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, _, h1, h2, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1, h2, _⟩ | ⟨_, _, _, _, _, _, _, _, h1, h2, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;> exact ⟨h1, h2⟩

/-- A releasing write of normal memory synchronises with the acquiring read that names it. -/
theorem released {i j : Nat} {h h' : Handle} {w r : Event} (hi : At x i h w) (hj : At x j h' r)
    (hw : w.kind.writes = true) (ho : w.order.releases = true) (ho' : r.order.acquires = true) (hv : r.rf = some i)
    (hl : w.loc = r.loc) (hp : w.part = r.part) (hd : ¬ DeviceAt x.event i h) (hij : i < j) : Hb x i j := by
  obtain ⟨a, d, hi⟩ := hi
  obtain ⟨a', d', hj⟩ := hj
  exact .sw (.inl ⟨h, w, a, d, h', r, a', d', hi, hj, hw, ho, ho', hv, hl, hij, hp, hd⟩)

/-- **Message passing**: a context writes `X`, then releases the flag; whoever acquires the flag and then reads `X`
    finds no older word, whatever the order of the accesses to `X`. -/
theorem messagePassing (R : Runtime x) (hn : NoCrash x) {i₁ i₂ j₁ j₂ : Nat} {hX hF hF' hX' : Handle}
    {w f g r : Event} (h1 : At x i₁ hX w) (h2 : At x i₂ hF f) (h3 : At x j₁ hF' g) (h4 : At x j₂ hX' r)
    (p1 : x.po i₁ i₂) (p2 : x.po j₁ j₂) (hw : w.kind.writes = true) (hf : f.kind.writes = true) (hr : r.kind ≠ .write)
    (hrel : f.order.releases = true) (hacq : g.order.acquires = true) (hg : g.rf = some i₂) (hl : f.loc = g.loc)
    (hp : f.part = g.part) (hd : ¬ DeviceAt x.event i₂ hF) (hlX : w.loc = r.loc) (hm : w.part.meets r.part = true) :
    Hb x i₁ j₂ ∧ ¬ Before x r i₁ := by
  have hb : Hb x i₁ j₂ := .trans (.po p1) (.trans (released h2 h3 hf hrel hacq hg hl hp hd (source_before R h3 hg).1)
    (.po p2))
  exact ⟨hb, sees R hn h1 h4 hw hr hlX hm hb⟩

/-- **A buffer handed over through a device**: a context writes `X`, then a word of the device behind the order
    `beforeDevice` (a fence at `p`, or the write itself, `p = i₂`); whoever reads this word and holds back what follows
    by `afterDevice` finds no older word in `X`. The doorbell is the shape with the driver first, the status read and
    the raise of an interrupt that keeps the order of the writes before it (row 45, `raiseOrder`) with the device
    first. -/
theorem deviceHandover (R : Runtime x) (hn : NoCrash x) {i₁ p i₂ j₁ q j₂ : Nat} {hX hD hD' hX' : Handle}
    {w f g r : Event} (h1 : At x i₁ hX w) (h2 : At x i₂ hD f) (h3 : At x j₁ hD' g) (h4 : At x j₂ hX' r)
    (p1 : x.po i₁ p) (ha : x.Ahead p i₂ f) (hb : x.Behind j₁ q g) (p2 : x.po q j₂) (hw : w.kind.writes = true)
    (hf : f.kind.writes = true) (hr : r.kind ≠ .write) (hg : g.rf = some i₂) (hl : f.loc = g.loc) (hp : f.part = g.part)
    (hd : DeviceAt x.event i₂ hD) (hlX : w.loc = r.loc) (hm : w.part.meets r.part = true) :
    Hb x i₁ j₂ ∧ ¬ Before x r i₁ := by
  have hlt := (source_before R h3 hg).1
  obtain ⟨a, d, h2'⟩ := h2
  obtain ⟨a', d', h3'⟩ := h3
  have ht : x.ThroughDevice p q :=
    ⟨i₂, j₁, hD, f, a, d, hD', g, a', d', h2', h3', hf, hg, hl, hp, hlt, hd, ha, hb⟩
  have hh : Hb x i₁ j₂ := .trans (.po p1) (.trans (.sw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    (.inr (.inr ht))))))))))))) (.po p2))
  exact ⟨hh, sees R hn h1 h4 hw hr hlX hm hh⟩

/-- **Load buffering** at every order: two contexts that each read and then write the word the other reads do not both
    find what the other writes later. -/
theorem loadBuffering (W : x.WellFormed) (R : Runtime x) {i₁ i₂ j₁ j₂ : Nat} {h₁ h₂ : Handle} {r₁ r₂ : Event}
    (h1 : At x i₁ h₁ r₁) (h2 : At x j₁ h₂ r₂) (p1 : x.po i₁ i₂) (p2 : x.po j₁ j₂) :
    ¬ (r₁.rf = some j₂ ∧ r₂.rf = some i₂) := by
  rintro ⟨h3, h4⟩
  have a1 := (source_before R h1 h3).1
  have a2 := (source_before R h2 h4).1
  have a3 := W.hbForward _ _ (.po p1)
  have a4 := W.hbForward _ _ (.po p2)
  omega

/-- **Coherence, write then read** (CoWR): a read finds nothing older than an earlier write of its own context. -/
theorem coWR (R : Runtime x) (hn : NoCrash x) {i j : Nat} {h h' : Handle} {w r : Event} (hi : At x i h w)
    (hj : At x j h' r) (hp : x.po i j) (hw : w.kind.writes = true) (hr : r.kind ≠ .write) (hl : w.loc = r.loc)
    (hm : w.part.meets r.part = true) : ¬ Before x r i :=
  sees R hn hi hj hw hr hl hm (.po hp)

/-- **Coherence, two writes** (CoWW): who comes after the second write of a context finds not its first one. -/
theorem coWW (R : Runtime x) (hn : NoCrash x) {i₁ i₂ j : Nat} {h₂ h' : Handle} {w₂ r : Event} (h2 : At x i₂ h₂ w₂)
    (hj : At x j h' r) (hp : x.po i₁ i₂) (hw : w₂.kind.writes = true) (hr : r.kind ≠ .write) (hl : w₂.loc = r.loc)
    (hm : w₂.part.meets r.part = true) (hb : Hb x i₂ j) : r.rf ≠ some i₁ :=
  fun h => sees R hn h2 hj hw hr hl hm hb (.inr ⟨i₁, h, .po hp⟩)

/-- **Coherence, read then write** (CoRW): a read finds no write that comes after it, neither one of its own context nor
    one that happens after such a one. -/
theorem coRW (R : Runtime x) {i j v : Nat} {h : Handle} {r : Event} (hi : At x i h r) (hp : x.po i j)
    (hv : v = j ∨ Hb x j v) : r.rf ≠ some v := fun h1 =>
  (source_before R hi h1).2 (hv.elim (fun h => h ▸ .po hp) fun h => .trans (.po hp) h)

/-- **Coherence, two reads** (CoRR), where the first one synchronises with the write it names: the second one finds
    nothing older. For relaxed reads machine B promises less than the vendors (`AllowB`). -/
theorem coRR (R : Runtime x) (hn : NoCrash x) {i j₁ j₂ : Nat} {h h₁ h₂ : Handle} {w r₁ r₂ : Event} (hi : At x i h w)
    (h1 : At x j₁ h₁ r₁) (h2 : At x j₂ h₂ r₂) (hp : x.po j₁ j₂) (hw : w.kind.writes = true)
    (ho : w.order.releases = true) (ho' : r₁.order.acquires = true) (hv : r₁.rf = some i) (hl : w.loc = r₁.loc)
    (hp' : w.part = r₁.part) (hd : ¬ DeviceAt x.event i h) (hr : r₂.kind ≠ .write) (hl' : w.loc = r₂.loc)
    (hm : w.part.meets r₂.part = true) : ¬ Before x r₂ i :=
  sees R hn hi h2 hw hr hl' hm (.trans (released hi h1 hw ho ho' hv hl hp' hd (source_before R h1 hv).1) (.po hp))

/-- **Two read-modify-writes of one place** never take the same word: one of them takes what the other leaves, so no
    increment is lost. -/
theorem twoRmw (R : Runtime x) (hn : NoCrash x) {i j : Nat} {h h' : Handle} {u v : Event} (hi : At x i h u)
    (hj : At x j h' v) (hij : i ≠ j) (hu : u.kind = .rmw) (hv : v.kind = .rmw) (hl : u.loc = v.loc)
    (hm : u.part.meets v.part = true) : u.rf ≠ v.rf := by
  obtain ⟨a, d, hi⟩ := hi
  obtain ⟨a', d', hj⟩ := hj
  intro hs
  rcases R.rmwAtomic i j h u a d h' v a' d' hi hj hu hv hl hm hs with h1 | ⟨k, h1, -⟩ | ⟨k, h1, -⟩
  · exact hij h1
  · exact hn k h1
  · exact hn k h1

/-- **Mixed widths**: two accesses of contexts of the program to different ranges of one word that share a byte, one of
    them a write, are a race unless happens-before orders them, atomic or not. -/
theorem mixedWidths {i j : Nat} {h h' : Handle} {u v : Event} (hi : At x i h u) (hj : At x j h' v)
    (hc : u.ctx ≠ v.ctx) (hl : u.loc = v.loc) (hw : u.kind.writes = true ∨ v.kind.writes = true)
    (hm : u.part.meets v.part = true) (hp : u.part ≠ v.part) (hs : x.StartedAt u.ctx i) (hs' : x.StartedAt v.ctx j)
    (h1 : ¬ Hb x i j) (h2 : ¬ Hb x j i) : ¬ RaceFree x := fun hr => by
  obtain ⟨a, d, hi⟩ := hi
  obtain ⟨a', d', hj⟩ := hj
  exact (hr.1 i j h u a d h' v a' d' hi hj hc hl hw hm (.inr (.inr ⟨hp, hs, hs'⟩))).elim h1 h2

/-- A plain access and a conflicting one of another context are a race unless happens-before orders them: message
    passing over a relaxed flag, or with a plain flag, is one. -/
theorem plainRace {i j : Nat} {h h' : Handle} {u v : Event} (hi : At x i h u) (hj : At x j h' v) (hc : u.ctx ≠ v.ctx)
    (hl : u.loc = v.loc) (hw : u.kind.writes = true ∨ v.kind.writes = true) (hm : u.part.meets v.part = true)
    (hp : u.order = .na ∨ v.order = .na) (h1 : ¬ Hb x i j) (h2 : ¬ Hb x j i) : ¬ RaceFree x := fun hr => by
  obtain ⟨a, d, hi⟩ := hi
  obtain ⟨a', d', hj⟩ := hj
  refine (hr.1 i j h u a d h' v a' d' hi hj hc hl hw hm ?_).elim h1 h2
  rcases hp with hp | hp
  · exact .inl (by rw [hp]; rfl)
  · exact .inr (.inl (by rw [hp]; rfl))

end Gabbro.Core.Axiomatic.Litmus
