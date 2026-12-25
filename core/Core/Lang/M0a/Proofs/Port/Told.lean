module

public import Core.Trusted.Proofs.Ideal.MoveB.Synced

/-
  Two executions of machine B that differ in time (`Ported`): the second one leaves out the touches of the outside and
  the jumps of the clock, which moves the later events up, and has other durations and timing states. Only the events a
  program of the stage and its parties make are looked at (`Simple`). Happens-before is the same in both.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.Port

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

/-- An event of a program of the stage, of one of its parties or of its hardware. -/
def Simple : Ev → Prop
  | .access _ e a _ => a = none ∧ e.order.releases = false ∧ e.order ≠ .sc ∧ e.kind ≠ .rmw ∧
      e.part = {} ∧ e.base = none
  | .send _ _ _ _ a => a = none
  | .grant _ _ _ a _ => a = none
  | .alloc .. | .allocFail .. | .free .. | .recv .. | .ask .. | .clause .. | .endCtx .. | .crash | .tick .. | .touch ..
    | .spec .. | .writeBack .. | .share .. | .flushDev .. | .noise .. | .clockJump .. | .spawn .. | .spawnFail .. |
        .join ..
    | .lockWait .. | .lockAcquire .. | .lockRelease .. | .mark .. | .require .. => True
  | _ => False

/-- No such event orders anything through a device. -/
theorem Simple.heads {e : Ev} (h : Simple e) : heads e = false := by
  cases e with
  | access => exact h.2.1
  | fence => exact h.elim
  | _ => rfl

/-- An event the second execution leaves out. -/
def gone : Ev → Bool
  | .noise .. | .clockJump .. => true
  | _ => false

/-- The event as the second execution has it: at another time, a read naming its source at its new place. -/
inductive Told (r : Nat → Nat) : Ev → Ev → Prop
  | alloc (c : Ctx) (b s g o l : Nat) (k : CellKind) (p d d' : Nat) (ly : Nat → Option (Nat × Nat)) (shp : Nat) :
      Told r (.alloc c b s g o l k p d ly shp) (.alloc c b s g o l k p d' ly shp)
  | allocFail (c : Ctx) (s l : Nat) (k : CellKind) (p d d' : Nat) (ly : Nat → Option (Nat × Nat)) (ex : Bool)
      (o : Domain) (shp : Nat) : Told r (.allocFail c s l k p d ly ex o shp) (.allocFail c s l k p d' ly ex o shp)
  | free (c : Ctx) (h : Handle) (d d' shp : Nat) : Told r (.free c h d shp) (.free c h d' shp)
  | access (h : Handle) (e : Event) (d d' : Nat) :
      Told r (.access h e none d) (.access h { e with rf := e.rf.map r } none d')
  | send (c : Ctx) (m : Message) (ch : Nat) (rel : Bool) : Told r (.send c m ch rel none) (.send c m ch rel none)
  | recv (c : Ctx) (m : Message) : Told r (.recv c m) (.recv c m)
  | ask (c : Ctx) (q : Nat) : Told r (.ask c q) (.ask c q)
  | clause (c : Ctx) (b : Bool) : Told r (.clause c b) (.clause c b)
  | endCtx (c : Ctx) (shp : Nat) : Told r (.endCtx c shp) (.endCtx c shp)
  | crash : Told r .crash .crash
  | tick (c : Ctx) (d d' : Nat) (rd : Bool) : Told r (.tick c d rd) (.tick c d' rd)
  | touch (c : Ctx) (cell cell' w w' : Nat) : Told r (.touch c cell w) (.touch c cell' w')
  | spec (c : Ctx) (pc pc' n n' cell cell' w w' : Nat) (sc sc' : List TChoice) (ds ds' : Nat) :
      Told r (.spec c pc n cell w sc ds) (.spec c pc' n' cell' w' sc' ds')
  | writeBack (l : Nat) : Told r (.writeBack l) (.writeBack l)
  | grant (c d : Ctx) (h : Handle) (shp : Nat) : Told r (.grant c d h none shp) (.grant c d h none shp)
  | share (c d : Ctx) (h : Handle) (shp : Nat) : Told r (.share c d h shp) (.share c d h shp)
  | flushDev (c : Ctx) (l g : Nat) : Told r (.flushDev c l g) (.flushDev c l g)
  | spawn (c d dm : Nat) : Told r (.spawn c d dm) (.spawn c d dm)
  | spawnFail (c d dm : Nat) : Told r (.spawnFail c d dm) (.spawnFail c d dm)
  | join (c d : Ctx) : Told r (.join c d) (.join c d)
  | lockWait (c : Ctx) (l : Nat) : Told r (.lockWait c l) (.lockWait c l)
  | lockAcquire (c : Ctx) (l rank : Nat) : Told r (.lockAcquire c l rank) (.lockAcquire c l rank)
  | lockRelease (c : Ctx) (l : Nat) : Told r (.lockRelease c l) (.lockRelease c l)
  | mark (c : Ctx) (p : Nat) : Told r (.mark c p) (.mark c p)
  | require (c : Ctx) (p : Nat) : Told r (.require c p) (.require c p)

theorem Told.gone {r : Nat → Nat} {e e' : Ev} (h : Told r e e') : gone e = false := by cases h <;> rfl
theorem Told.ctx {r : Nat → Nat} {e e' : Ev} (h : Told r e e') : e'.ctx = e.ctx := by cases h <;> rfl
theorem Told.ofHw {r : Nat → Nat} {e e' : Ev} (h : Told r e e') : e'.ofHw = e.ofHw := by cases h <;> rfl
theorem Told.timing {r : Nat → Nat} {e e' : Ev} (h : Told r e e') : e'.timing = e.timing := by cases h <;> rfl
theorem Told.untimed {r : Nat → Nat} {e e' : Ev} (h : Told r e e') (ht : e.timing = false) :
    e'.untimed = e.untimed := by cases h <;> first | rfl | cases ht
theorem Told.simple {r : Nat → Nat} {e e' : Ev} (h : Told r e e') (hs : Simple e) : Simple e' := by
  cases h <;> exact hs

/-- An event that names no time and no source of a read: the second execution has the same one. -/
def kept : Ev → Bool
  | .recv .. | .ask .. | .endCtx .. | .crash | .share .. | .spawn .. | .spawnFail .. | .join .. | .lockWait ..
    | .lockAcquire .. | .lockRelease .. | .mark .. | .require .. => true
  | _ => false

theorem Told.fix {r : Nat → Nat} {e e' : Ev} (h : Told r e e') (hk : kept e = true ∨ kept e' = true) : e' = e := by
  cases h <;> first | rfl | exact hk.elim (fun h => nomatch h) fun h => nomatch h

theorem gone_of_kept {e : Ev} (h : kept e = true) : gone e = false := by cases e <;> first | rfl | cases h

/-- `y` is `x` at another time: `g` gives the place in `x` of an event of `y`, `f` the place in `y` of one of `x`. -/
structure Ported (x y : Execution) (f g : Nat → Nat) : Prop where
  fg : ∀ k, f (g k) = k
  mono : ∀ a b, g a < g b ↔ a < b
  gf : ∀ k, (∀ e, x.event k = some e → gone e = false) → g (f k) = k
  ev : ∀ k, (x.event (g k) = none ∧ y.event k = none) ∨
    ∃ e e', x.event (g k) = some e ∧ y.event k = some e' ∧ Told f e e'
  simple : ∀ k e, x.event k = some e → Simple e
  size : y.size = f x.size
  durx : x.durRegion = none
  dury : y.durRegion = none
  dom : y.domain0 = x.domain0
  free : ∀ k, y.free k = none
  po : ∀ a b, y.po a b ↔ x.po (g a) (g b)
  handx : x.handoff = canonicalHandoff x.event
  handy : y.handoff = canonicalHandoff y.event
  wf : x.WellFormed

/-- `a` starts the context of `b`. -/
def Starts (x : Execution) (a b : Nat) : Prop :=
  ∃ c c' d e, a < b ∧ x.event a = some (.spawn c c' d) ∧ x.event b = some e ∧ e.ctx = c' ∧ e.ofHw = false

/-- `b` waited for the end `a`. -/
def Joins (x : Execution) (a b : Nat) : Prop :=
  ∃ c c' shp, x.event a = some (.endCtx c' shp) ∧ x.event b = some (.join c c') ∧ a < b

/-- Only program order, hand-overs, starts and ends of contexts order the events of the stage. -/
theorem edge_simple {x : Execution} (hs : ∀ k e, x.event k = some e → Simple e) {a b : Nat} (h : Edge x a b) :
    x.po a b ∨ x.handoff a b ∨ Starts x a b ∨ Joins x a b := by
  refine h.imp_right fun h => ?_
  rcases h with ⟨_, _, _, _, _, _, _, _, h1, _, _, h2, _⟩ | h | h | h |
    ⟨_, ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, h, _⟩ |
    ⟨_, _, _, _, _, _, h, _⟩ | h
  · exact nomatch h2.symm.trans (hs _ _ h1).2.1
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  rotate_left 9
  · exact (noThrough (fun k e he => (hs k e he).heads) _ _ h).elim
  all_goals exact (hs _ _ h).elim

namespace Ported

variable {x y : Execution} {f g : Nat → Nat} (P : Ported x y f g)
include P

theorem back {k : Nat} {e : Ev} (h : x.event k = some e) (hg : gone e = false) : g (f k) = k :=
  P.gf k fun e' h' => by rw [Option.some.inj (h'.symm.trans h)]; exact hg

/-- An event of the first execution that stays is one of the second. -/
theorem into {k : Nat} {e : Ev} (h : x.event k = some e) (hg : gone e = false) :
    ∃ e', y.event (f k) = some e' ∧ Told f e e' := by
  have h1 := P.back h hg
  rcases P.ev (f k) with ⟨h2, -⟩ | ⟨e₁, e', h2, h3, h4⟩
  · rw [h1, h] at h2; cases h2
  · rw [h1, h] at h2; cases h2; exact ⟨e', h3, h4⟩

/-- An event of the second execution is one of the first. -/
theorem of {k : Nat} {e' : Ev} (h : y.event k = some e') : ∃ e, x.event (g k) = some e ∧ Told f e e' := by
  rcases P.ev k with ⟨-, h2⟩ | ⟨e, e₁, h2, h3, h4⟩
  · rw [h] at h2; cases h2
  · rw [h] at h3; cases h3; exact ⟨e, h2, h4⟩

/-- Where an event stands the same in both, on the way there and back. -/
theorem same_to {k : Nat} {e : Ev} (h : x.event k = some e) (he : kept e = true) :
    y.event (f k) = some e ∧ g (f k) = k := by
  obtain ⟨e', h1, h2⟩ := P.into h (gone_of_kept he)
  exact ⟨by rw [← h2.fix (.inl he)]; exact h1, P.back h (gone_of_kept he)⟩

theorem same_of {k : Nat} {e : Ev} (h : y.event k = some e) (he : kept e = true) : x.event (g k) = some e := by
  obtain ⟨e₀, h1, h2⟩ := P.of h
  rw [h2.fix (.inr he)]
  exact h1

theorem simple' (k : Nat) (e : Ev) (h : y.event k = some e) : Simple e := by
  obtain ⟨e₁, h1, h2⟩ := P.of h
  exact h2.simple (P.simple _ _ h1)

theorem lt {a b : Nat} (ha : g (f a) = a) (hb : g (f b) = b) : f a < f b ↔ a < b := by
  rw [← P.mono, ha, hb]

theorem lt_left {a b : Nat} (ha : g (f a) = a) : f a < b ↔ a < g b := by rw [← P.mono, ha]
theorem lt_right {a b : Nat} (hb : g (f b) = b) : a < f b ↔ g a < b := by rw [← P.mono, hb]

theorem crash_to {k : Nat} (h : x.event k = some .crash ∨ x.event k = some .crashWarm) :
    (y.event (f k) = some .crash ∨ y.event (f k) = some .crashWarm) ∧ g (f k) = k := by
  rcases h with h | h
  · obtain ⟨e', h1, h2⟩ := P.into h rfl
    cases h2
    exact ⟨.inl h1, P.back h rfl⟩
  · exact (P.simple _ _ h).elim

theorem crash_of {k : Nat} (h : y.event k = some .crash ∨ y.event k = some .crashWarm) :
    x.event (g k) = some .crash ∨ x.event (g k) = some .crashWarm := by
  rcases h with h | h
  · obtain ⟨e', h1, h2⟩ := P.of h
    cases h2
    exact .inl h1
  · exact (P.simple' _ _ h).elim

theorem alloc_to {k : Nat} {c b s gn o l : Nat} {kd : CellKind} {p d : Nat} {ly : Nat → Option (Nat × Nat)} {shp : Nat}
    (h : x.event k = some (.alloc c b s gn o l kd p d ly shp)) :
    ∃ d', y.event (f k) = some (.alloc c b s gn o l kd p d' ly shp) := by
  obtain ⟨_, h1, h2⟩ := P.into h rfl
  cases h2
  exact ⟨_, h1⟩

theorem alloc_of {k : Nat} {c b s gn o l : Nat} {kd : CellKind} {p d : Nat} {ly : Nat → Option (Nat × Nat)} {shp : Nat}
    (h : y.event k = some (.alloc c b s gn o l kd p d ly shp)) :
    ∃ d', x.event (g k) = some (.alloc c b s gn o l kd p d' ly shp) := by
  obtain ⟨_, h1, h2⟩ := P.of h
  cases h2
  exact ⟨_, h1⟩

theorem free_to {k : Nat} {c : Ctx} {h : Handle} {d shp : Nat} (h' : x.event k = some (.free c h d shp)) :
    ∃ d', y.event (f k) = some (.free c h d' shp) := by
  obtain ⟨_, h1, h2⟩ := P.into h' rfl
  cases h2
  exact ⟨_, h1⟩

theorem free_of {k : Nat} {c : Ctx} {h : Handle} {d shp : Nat} (h' : y.event k = some (.free c h d shp)) :
    ∃ d', x.event (g k) = some (.free c h d' shp) := by
  obtain ⟨_, h1, h2⟩ := P.of h'
  cases h2
  exact ⟨_, h1⟩

theorem recv_to {k : Nat} {c : Ctx} {m : Message} (h : x.event k = some (.recv c m)) :
    y.event (f k) = some (.recv c m) := by
  obtain ⟨_, h1, h2⟩ := P.into h rfl
  cases h2
  exact h1

theorem recv_of {k : Nat} {c : Ctx} {m : Message} (h : y.event k = some (.recv c m)) :
    x.event (g k) = some (.recv c m) := by
  obtain ⟨_, h1, h2⟩ := P.of h
  cases h2
  exact h1

theorem hand_to {a b : Nat} (h : canonicalHandoff x.event a b) (ha : g (f a) = a) (hb : g (f b) = b) :
    canonicalHandoff y.event (f a) (f b) := by
  have at_ : ∀ {k e}, x.event k = some e → g (f k) = k → ∃ e', y.event (f k) = some e' ∧ Told f e e' := by
    intro k e h1 h2
    rcases P.ev (f k) with ⟨h3, -⟩ | ⟨e₁, e', h3, h4, h5⟩
    · rw [h2, h1] at h3; cases h3
    · rw [h2, h1] at h3; cases h3; exact ⟨e', h4, h5⟩
  obtain ⟨h0, h⟩ := h
  refine ⟨(P.lt ha hb).mpr h0, ?_⟩
  rcases h with ⟨c, c', l, r, h1, h2, h3⟩ | ⟨c, d, h, au, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ |
    ⟨c, d, h, shp, e, h1, h2, h3⟩ |
    ⟨c, h, d, sz, a₀, shp, c2, b₀, s, gn, o, l, k, p, du, ly, h1, h2, ⟨c', o', l', k', p', d', shp', ly', h3, h4⟩, shp2,
      h5, h6⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
  · refine .inl ⟨c, c', l, r, (P.same_to h1 rfl).1, (P.same_to h2 rfl).1, fun k k1 k2 c'' r' => ?_⟩
    have h4 := h3 (g k) ((P.lt_left ha).mp k1) ((P.lt_right hb).mp k2) c'' r'
    exact ⟨fun h => h4.1 (P.same_of h rfl), fun h => h4.2 (P.same_of h rfl)⟩
  · obtain ⟨_, k1, k2⟩ := P.into h1 rfl
    obtain ⟨e', k3, k4⟩ := at_ h2 hb
    cases k2
    exact .inr (.inl ⟨c, d, h, _, shp, e', k1, k3, ⟨k4.ctx.trans h3.1, k4.ofHw.trans h3.2⟩⟩)
  · obtain ⟨e', k1, -⟩ := at_ h1 ha
    exact .inr (.inr (.inl ⟨⟨e', k1⟩, (P.crash_to h2).1⟩))
  · obtain ⟨_, k1, k2⟩ := P.into h1 rfl
    obtain ⟨e', k3, k4⟩ := at_ h2 hb
    cases k2
    exact .inr (.inr (.inr (.inl ⟨c, d, h, shp, e', k1, k3, ⟨k4.ctx.trans h3.1, k4.ofHw.trans h3.2⟩⟩)))
  · obtain ⟨d₁, k1⟩ := P.free_to h1
    have h3 := h3.resolve_right fun ⟨_, h⟩ => (P.simple _ _ h).elim
    have h5 := h5.resolve_right fun ⟨_, h⟩ => (P.simple _ _ h).elim
    obtain ⟨d₂, k2⟩ := P.alloc_to h3
    obtain ⟨d₃, k3⟩ := P.alloc_to h5
    refine .inr (.inr (.inr (.inr (.inl ⟨c, h, d₁, sz, f a₀, shp, c2, b₀, s, gn, o, l, k, p, d₃, ly, k1,
      (P.lt (P.back h3 rfl) ha).mpr h2, ⟨c', o', l', k', p', d₂, shp', ly', .inl k2,
        fun a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' g1 g2 => ⟨fun g3 => ?_, fun _ g3 => (P.simple' _ _ g3).elim⟩⟩,
      shp2, .inl k3, h6⟩))))
    obtain ⟨d₄, g4⟩ := P.alloc_of g3
    exact (h4 (g a') c'' sz'' o'' l'' k'' p'' d₄ shp'' ly'' ((P.lt_left (P.back h3 rfl)).mp g1)
      ((P.lt_right ha).mp g2)).1 g4
  · obtain ⟨_, k1, k2⟩ := P.into h1 rfl
    cases k2
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨c, q, m, k1, P.recv_to h2, h3⟩)))))
  · obtain ⟨e', k3, -⟩ := at_ h2 hb
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(P.crash_to h1).1, e', k3⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, c', l, (P.same_to h1 rfl).1, (P.same_to h2 rfl).1⟩))))))

theorem hand_of {a b : Nat} (h : canonicalHandoff y.event a b) : canonicalHandoff x.event (g a) (g b) := by
  obtain ⟨h0, h⟩ := h
  refine ⟨(P.mono _ _).mpr h0, ?_⟩
  rcases h with ⟨c, c', l, r, h1, h2, h3⟩ | ⟨c, d, h, au, shp, e, h1, h2, h3⟩ | ⟨⟨e, h1⟩, h2⟩ |
    ⟨c, d, h, shp, e, h1, h2, h3⟩ |
    ⟨c, h, d, sz, a₀, shp, c2, b₀, s, gn, o, l, k, p, du, ly, h1, h2, ⟨c', o', l', k', p', d', shp', ly', h3, h4⟩, shp2,
      h5, h6⟩ | ⟨c, q, m, h1, h2, h3⟩ | ⟨h1, e, h2⟩ | ⟨c, c', l, h1, h2⟩
  · refine .inl ⟨c, c', l, r, P.same_of h1 rfl, P.same_of h2 rfl, fun k k1 k2 c'' r' => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨k3, k4⟩ := P.same_to h rfl
      exact (h3 (f k) ((P.lt_right k4).mpr k1) ((P.lt_left k4).mpr k2) c'' r').1 k3
    · obtain ⟨k3, k4⟩ := P.same_to h rfl
      exact (h3 (f k) ((P.lt_right k4).mpr k1) ((P.lt_left k4).mpr k2) c'' r').2 k3
  · obtain ⟨_, k1, k2⟩ := P.of h1
    obtain ⟨e', k3, k4⟩ := P.of h2
    cases k2
    exact .inr (.inl ⟨c, d, h, _, shp, e', k1, k3, ⟨k4.ctx.symm.trans h3.1, k4.ofHw.symm.trans h3.2⟩⟩)
  · obtain ⟨e', k1, -⟩ := P.of h1
    exact .inr (.inr (.inl ⟨⟨e', k1⟩, P.crash_of h2⟩))
  · obtain ⟨_, k1, k2⟩ := P.of h1
    obtain ⟨e', k3, k4⟩ := P.of h2
    cases k2
    exact .inr (.inr (.inr (.inl ⟨c, d, h, shp, e', k1, k3, ⟨k4.ctx.symm.trans h3.1, k4.ofHw.symm.trans h3.2⟩⟩)))
  · obtain ⟨d₁, k1⟩ := P.free_of h1
    have h3 := h3.resolve_right fun ⟨_, h⟩ => (P.simple' _ _ h).elim
    have h5 := h5.resolve_right fun ⟨_, h⟩ => (P.simple' _ _ h).elim
    obtain ⟨d₂, k2⟩ := P.alloc_of h3
    obtain ⟨d₃, k3⟩ := P.alloc_of h5
    refine .inr (.inr (.inr (.inr (.inl ⟨c, h, d₁, sz, g a₀, shp, c2, b₀, s, gn, o, l, k, p, d₃, ly, k1,
      (P.mono _ _).mpr h2, ⟨c', o', l', k', p', d₂, shp', ly', .inl k2,
        fun a' c'' sz'' o'' l'' k'' p'' d'' shp'' ly'' g1 g2 => ⟨fun g3 => ?_, fun _ g3 => (P.simple _ _ g3).elim⟩⟩,
      shp2, .inl k3, h6⟩))))
    obtain ⟨d₄, g4⟩ := P.alloc_to g3
    exact (h4 (f a') c'' sz'' o'' l'' k'' p'' d₄ shp'' ly'' ((P.lt_right (P.back g3 rfl)).mpr g1)
      ((P.lt_left (P.back g3 rfl)).mpr g2)).1 g4
  · obtain ⟨_, k1, k2⟩ := P.of h1
    cases k2
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨c, q, m, k1, P.recv_of h2, h3⟩)))))
  · obtain ⟨e', k3, -⟩ := P.of h2
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨P.crash_of h1, e', k3⟩))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, c', l, P.same_of h1 rfl, P.same_of h2 rfl⟩))))))

theorem starts_of {a b : Nat} (h : Starts y a b) : Starts x (g a) (g b) := by
  obtain ⟨c, c', d, e, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨e₀, h5, h6⟩ := P.of h2
  exact ⟨c, c', d, e₀, (P.mono _ _).mpr h0, P.same_of h1 rfl, h5, h6.ctx.symm.trans h3, h6.ofHw.symm.trans h4⟩

theorem joins_of {a b : Nat} (h : Joins y a b) : Joins x (g a) (g b) :=
  let ⟨c, c', shp, h1, h2, h3⟩ := h
  ⟨c, c', shp, P.same_of h1 rfl, P.same_of h2 rfl, (P.mono _ _).mpr h3⟩

theorem starts_to {a b : Nat} (h : Starts x a b) (hb : g (f b) = b) : Starts y (f a) (f b) := by
  obtain ⟨c, c', d, e, h0, h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := P.same_to h1 rfl
  obtain ⟨e', h7, h8⟩ := P.into h2 (by cases e <;> first | rfl | cases h4)
  exact ⟨c, c', d, e', (P.lt h6 hb).mpr h0, h5, h7, h8.ctx.trans h3, h8.ofHw.trans h4⟩

theorem joins_to {a b : Nat} (h : Joins x a b) : Joins y (f a) (f b) := by
  obtain ⟨c, c', shp, h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := P.same_to h1 rfl
  obtain ⟨h6, h7⟩ := P.same_to h2 rfl
  exact ⟨c, c', shp, h4, h6, (P.lt h5 h7).mpr h3⟩

/-- What happens before in the second execution did so in the first. -/
theorem hb_of {a b : Nat} (h : Hb y a b) : Hb x (g a) (g b) := by
  induction h with
  | po h => exact .po ((P.po _ _).mp h)
  | sw h =>
    rcases edge_simple P.simple' (.inr h) with h | h | h | h
    · exact .po ((P.po _ _).mp h)
    · rw [P.handy] at h
      exact .sw (.inr (.inl (by rw [P.handx]; exact P.hand_of h)))
    · exact .sw (.inr (.inr (.inl (P.starts_of h))))
    · exact .sw (.inr (.inr (.inr (.inl (P.joins_of h)))))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- What happens before in the first execution does so in the second. -/
theorem hb_to {a b : Nat} (ha : g (f a) = a) (hb : g (f b) = b) (h : Hb x a b) : Hb y (f a) (f b) := by
  have edge : ∀ {a b}, Edge x a b → g (f a) = a → g (f b) = b → Hb y (f a) (f b) := by
    intro a b h h1 h2
    rcases edge_simple P.simple h with h | h | h | h
    · exact .po ((P.po _ _).mpr (by rw [h1, h2]; exact h))
    · rw [P.handx] at h
      exact .sw (.inr (.inl (by rw [P.handy]; exact P.hand_to h h1 h2)))
    · exact .sw (.inr (.inr (.inl (P.starts_to h h2))))
    · exact .sw (.inr (.inr (.inr (.inl (P.joins_to h)))))
  have there : ∃ e, x.event a = some e := by
    have h1 : ∀ {a b}, Hb x a b → ∃ e, x.event a = some e := by
      intro a b h
      induction h with
      | po h => exact Option.isSome_iff_exists.mp ((P.wf.domain _).mpr (P.wf.poIn _ _ h).1)
      | sw h =>
        rcases edge_simple P.simple (.inr h) with h | h | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
        · exact Option.isSome_iff_exists.mp ((P.wf.domain _).mpr (P.wf.poIn _ _ h).1)
        · rw [P.handx] at h
          rcases h.2 with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, _, h, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h | h, _⟩ | ⟨_, _, _, h, _⟩ <;>
            first | exact h | exact ⟨_, h⟩
        · exact ⟨_, h⟩
        · exact ⟨_, h⟩
      | trans _ _ ih _ => exact ih
    exact h1 h
  have key : ∀ {b}, Relation.TransGen (Edge x) a b → g (f b) = b → Hb y (f a) (f b) := by
    intro b h
    induction h with
    | single h => exact edge h ha
    | @tail k b h1 h2 ih =>
      intro hb
      by_cases hk : ∀ e, x.event k = some e → gone e = false
      · exact (ih (P.gf k hk)).trans (edge h2 (P.gf k hk) hb)
      · obtain ⟨e, h3, h4⟩ : ∃ e, x.event k = some e ∧ gone e = true := by
          by_contra hn
          exact hk fun e he => by
            cases hg : gone e with
            | false => rfl
            | true => exact (hn ⟨e, he, hg⟩).elim
        have hw : e.ofHw = true := by cases e <;> first | rfl | cases h4
        have hcr : x.event b = some .crash ∨ x.event b = some .crashWarm := by
          rcases edge_simple P.simple h2 with h | h | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
          · obtain ⟨e₂, h5⟩ := Option.isSome_iff_exists.mp ((P.wf.domain _).mpr (P.wf.poIn _ _ h).2)
            exact nomatch hw.symm.trans (P.wf.poProgram _ _ _ _ h h3 h5).1
          · rw [P.handx] at h
            rcases h.2 with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ | ⟨_, h⟩ | ⟨_, _, _, _, _, h, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨h | h, _⟩ |
              ⟨_, _, _, h, _⟩ <;> first | exact h | (cases h3.symm.trans h; cases h4)
          · cases h3.symm.trans h; cases h4
          · cases h3.symm.trans h; cases h4
        have h5 : a < b := P.wf.hbForward _ _ (hb_edges.mpr (h1.tail h2))
        refine edge (.inr (.inr (.inl ?_))) ha hb
        rw [P.handx]
        exact ⟨h5, .inr (.inr (.inl ⟨there, hcr⟩))⟩
  exact key (hb_edges.mp h) hb

theorem hb {a b : Nat} (ha : g (f a) = a) (hb : g (f b) = b) : Hb y (f a) (f b) ↔ Hb x a b :=
  ⟨fun h => by have := P.hb_of h; rwa [ha, hb] at this, P.hb_to ha hb⟩

theorem gfg (k : Nat) : g (f (g k)) = g k := by rw [P.fg]

theorem hb_iff {a b : Nat} : Hb y a b ↔ Hb x (g a) (g b) := by
  have := P.hb (P.gfg a) (P.gfg b)
  rwa [P.fg, P.fg] at this

end Ported

end Gabbro.Core.Lang.M0a.Port
