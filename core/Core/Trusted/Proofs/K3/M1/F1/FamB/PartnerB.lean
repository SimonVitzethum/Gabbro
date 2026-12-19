module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Partner executions over machine B for a family program (assignment K3-W1c, part 4):
  changing only the payloads of answers (keeping context, question, label and the
  word bound) does not change synchronisation, happens-before, domains, timing
  cells, timelines, wall times, the canonical hand-over or well-formedness, because
  every notion there reads only the shape of an event, its context, question or
  label. The partner of an execution under such a map `φ` is `recvMap φ x`.
-/

/-- A map on events that changes only answer payloads, keeping the context, question
    and label of the answer and the word bound. -/
def recvOnly (φ : Nat → Ev → Ev) : Prop :=
  ∀ i e, φ i e = e ∨ ∃ c m m', e = .recv c m ∧ φ i e = .recv c m' ∧ m'.qid = m.qid ∧
    m'.label = m.label ∧ m'.payload < 2 ^ 64

/-- The partner execution: the same execution with every event mapped by `φ`. -/
def recvMap (φ : Nat → Ev → Ev) (x : Execution) : Execution :=
  { x with event := fun i => (x.event i).map (φ i) }

/-- A `recvOnly` map fixes every event that is no answer. -/
theorem recvOnly_of_ne_recv {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {i : Nat} {e : Ev}
    (h : ∀ c m, e ≠ .recv c m) : φ i e = e := by
  rcases hφ i e with h1 | ⟨c, m, m', he, -, -, -, -⟩
  · exact h1
  · exact (h c m he).elim

/-- A `recvOnly` map keeps the context of every event. -/
theorem recvOnly_ctx {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (i : Nat) (e : Ev) :
    (φ i e).ctx = e.ctx := by
  rcases hφ i e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
  · rw [h1]
  · rw [h2, he]
    rfl

/-- A `recvOnly` map keeps whether an event is a hardware event. -/
theorem recvOnly_ofHw {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (i : Nat) (e : Ev) :
    (φ i e).ofHw = e.ofHw := by
  rcases hφ i e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
  · rw [h1]
  · rw [h2, he]
    rfl

/-- A `recvOnly` map keeps whether an event carries a tick. -/
theorem recvOnly_hasTick {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (i : Nat) (e : Ev) :
    (φ i e).hasTick = e.hasTick := by
  rcases hφ i e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
  · rw [h1]
  · rw [h2, he]
    rfl

/-- A `recvOnly` map keeps which timing cell an event sets. -/
theorem recvOnly_setsCell {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (i : Nat) (e : Ev) :
    (φ i e).setsCell = e.setsCell := by
  rcases hφ i e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
  · rw [h1]
  · rw [h2, he]
    rfl

/-- A `recvOnly` map keeps the tick an event carries. -/
theorem recvOnly_tickOf {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (i : Nat) (e : Ev) :
    (φ i e).tickOf = e.tickOf := by
  rcases hφ i e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
  · rw [h1]
  · rw [h2, he]
    rfl

/-- Every event of a partner execution is the image of an event of the original. -/
theorem recvMap_event_preimage {φ : Nat → Ev → Ev} {x : Execution} {i : Nat} {e' : Ev}
    (hi : (recvMap φ x).event i = some e') :
    ∃ e, x.event i = some e ∧ e' = φ i e := by
  cases hxi : x.event i with
  | none =>
    simp only [recvMap, hxi, Option.map_none] at hi
    cases hi
  | some e =>
    simp only [recvMap, hxi, Option.map_some, Option.some.injEq] at hi
    exact ⟨e, rfl, hi.symm⟩

theorem allocOrd_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) (i c : Nat) :
    (recvMap φ x).allocOrd i c = x.allocOrd i c := by
  unfold Execution.allocOrd
  congr 2
  funext j
  cases hj : x.event j with
  | none => simp only [recvMap, hj, Option.map_none]
  | some e =>
    have hev : (recvMap φ x).event j = some (φ j e) := by
      show (x.event j).map (φ j) = some (φ j e)
      rw [hj]
      rfl
    rcases hφ j e with h1 | ⟨c0, m, m', he, h2, -, -, -⟩
    · rw [h1] at hev
      rw [hev]
    · subst he
      rw [h2] at hev
      rw [hev]

theorem shapeAt_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) (k : Nat) :
    (recvMap φ x).shapeAt k = x.shapeAt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases hk : x.event k with
    | none =>
      have hev : (recvMap φ x).event k = none := by simp [recvMap, hk]
      simp only [Execution.shapeAt, hev, hk, ih]
    | some e =>
      have hev : (recvMap φ x).event k = some (φ k e) := by
        show (x.event k).map (φ k) = some (φ k e)
        rw [hk]
        rfl
      rcases hφ k e with h1 | ⟨c, m, m', he, h2, -, -, -⟩
      · rw [h1] at hev
        simp only [Execution.shapeAt, hev, hk, ih]
      · subst he
        rw [h2] at hev
        simp only [Execution.shapeAt, hev, hk, h2, ih]

/-- The allocation requests of a partner execution are those of the original: a `recvOnly` map
    fixes every allocation event and sends answers to answers. -/
theorem allocRequests_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) :
    (recvMap φ x).allocRequests = x.allocRequests := by
  unfold Execution.allocRequests
  have hcong : ∀ (l : List Nat) (f g : Nat → Option ((Ctx × Nat × Nat × Nat × Nat × Nat × Bool × Nat × Nat × Nat) × (Bool × Nat × Nat))),
      (∀ k ∈ l, f k = g k) → l.filterMap f = l.filterMap g := by
    intro l f g h
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
  apply hcong
  intro k _
  cases hk : x.event k with
  | none => simp only [recvMap, hk, Option.map_none]
  | some e =>
    have hev : (recvMap φ x).event k = some (φ k e) := by
      show (x.event k).map (φ k) = some (φ k e)
      rw [hk]
      rfl
    rw [hev]
    rcases hφ k e with h1 | ⟨c, m, m', rfl, h2, -, -, -⟩
    · simp only [h1, allocOrd_recvMap hφ, shapeAt_recvMap hφ]
    · rw [h2]

/-- A non-answer event of a partner is the same event of the original, and conversely. -/
theorem recvMap_event_eq_of_not_recv {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {x : Execution}
    {i : Nat} {e : Ev} (h : ∀ c m, e ≠ .recv c m) :
    (recvMap φ x).event i = some e ↔ x.event i = some e := by
  constructor
  · intro hi
    obtain ⟨e0, hxi, he⟩ := recvMap_event_preimage hi
    rcases hφ i e0 with h1 | ⟨c, m, m', he0, h2, -, -, -⟩
    · rw [he, h1]
      exact hxi
    · exact (h c m' (he.trans h2)).elim
  · intro hi
    show (x.event i).map (φ i) = some e
    rw [hi]
    simp only [Option.map_some]
    congr 1
    exact recvOnly_of_ne_recv hφ (fun c m hc => h c m hc)

/-- An answer of the original maps to an answer of the partner with the same question
    and label. -/
theorem recvMap_event_of_recv {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {x : Execution} {i c : Nat}
    {m : Message} (hi : x.event i = some (.recv c m)) :
    ∃ m', (recvMap φ x).event i = some (.recv c m') ∧ m'.qid = m.qid ∧ m'.label = m.label := by
  show ∃ m', (x.event i).map (φ i) = some (.recv c m') ∧ m'.qid = m.qid ∧ m'.label = m.label
  rw [hi]
  simp only [Option.map_some]
  rcases hφ i (.recv c m) with h1 | ⟨c0, m0, m', he, h2, hqid, hlab, -⟩
  · rw [h1]
    exact ⟨m, rfl, rfl, rfl⟩
  · cases he
    rw [h2]
    exact ⟨m', rfl, hqid, hlab⟩

/-- An answer of a partner comes from an answer of the original with the same question
    and label. -/
theorem recvMap_event_recv_elim {φ : Nat → Ev → Ev} (hφ : recvOnly φ) {x : Execution}
    {i c : Nat} {m' : Message} (hi : (recvMap φ x).event i = some (.recv c m')) :
    ∃ m, x.event i = some (.recv c m) ∧ m'.qid = m.qid ∧ m'.label = m.label := by
  obtain ⟨e0, hxi, hie⟩ := recvMap_event_preimage hi
  rcases hφ i e0 with h1 | ⟨c0, m, m'', he, h2, hqid, hlab, -⟩
  · rw [h1] at hie
    exact ⟨m', by rw [hie]; exact hxi, rfl, rfl⟩
  · subst he
    rw [h2] at hie
    cases hie
    exact ⟨m, hxi, hqid, hlab⟩

/-- Synchronisation `Sw` is the same for a partner execution: it reads only event
    shapes other than answers, the hand-over field and contexts. -/
theorem sw_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) {i j : Nat} :
    Gabbro.Core.Axiomatic.Sw (recvMap φ x) i j ↔ Gabbro.Core.Axiomatic.Sw x i j := by
  have hacc : ∀ (k : Nat) (hh : Handle) (e : Event) (a : Option Nat) (d : Nat),
      (recvMap φ x).event k = some (.access hh e a d) ↔ x.event k = some (.access hh e a d) :=
    fun k hh e a d => recvMap_event_eq_of_not_recv hφ (fun c m hc => by cases hc)
  have hspawn : ∀ k c c' d, (recvMap φ x).event k = some (.spawn c c' d) ↔
      x.event k = some (.spawn c c' d) :=
    fun k c c' d => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hend : ∀ k c shp, (recvMap φ x).event k = some (.endCtx c shp) ↔ x.event k = some (.endCtx c shp) :=
    fun k c _shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hjoin : ∀ k c c', (recvMap φ x).event k = some (.join c c') ↔
      x.event k = some (.join c c') :=
    fun k c c' => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hpre : ∀ k c c' hs shp, (recvMap φ x).event k = some (.preempt c c' hs shp) ↔
      x.event k = some (.preempt c c' hs shp) :=
    fun k c c' hs _shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hgrant : ∀ k c d hh a shp, (recvMap φ x).event k = some (.grant c d hh a shp) ↔
      x.event k = some (.grant c d hh a shp) :=
    fun k c d hh a shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hshare : ∀ k c d hh shp, (recvMap φ x).event k = some (.share c d hh shp) ↔
      x.event k = some (.share c d hh shp) :=
    fun k c d hh shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hdev : ∀ (k : Nat) (hh : Handle) (e : Event),
      (recvMap φ x).event k = some (.devWrite hh e) ↔ x.event k = some (.devWrite hh e) :=
    fun k hh e => recvMap_event_eq_of_not_recv hφ (fun c m hc => by cases hc)
  have hrev : ∀ (k : Nat) (c : Ctx) (hh : Handle) shp,
      (recvMap φ x).event k = some (.revoke c hh shp) ↔ x.event k = some (.revoke c hh shp) :=
    fun k c hh _shp => recvMap_event_eq_of_not_recv hφ (fun c0 m hc => by cases hc)
  have hcr : ∀ k : Nat,
      (recvMap φ x).event k = some .crash ↔ x.event k = some .crash :=
    fun k => recvMap_event_eq_of_not_recv hφ (fun c m hc => by cases hc)
  simp only [Gabbro.Core.Axiomatic.Sw]
  constructor <;> intro h
  · rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi1, hi2, hw, hr, ha, hrf, hloc, hlt⟩ |
      h | ⟨c, c', d, e, hlt, hi1, hi2, hctx, hof⟩ | ⟨c, c', _shp, hi1, hi2, hlt⟩ |
      ⟨hlt, (⟨c, c', hs, e, _shp, hjpre, hi2, hcases⟩ | ⟨c0, c1, hs, c2, _shp, hi1, hi2⟩)⟩ |
      ⟨hh, e, a, d, c, h2, _shp, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩ |
      ⟨hh, e, c, h2, _shp, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩ |
      ⟨hh, cg, ddg, ag, shpg, c, h2, _shp2, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩ |
      ⟨hh, csh, ddsh, shpsh, c, h2, _shp2, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩
    · exact Or.inl ⟨h1, e1, a1, d1, h2, e2, a2, d2, (hacc i h1 e1 a1 d1).mp hi1,
        (hacc j h2 e2 a2 d2).mp hi2, hw, hr, ha, hrf, hloc, hlt⟩
    · exact Or.inr (Or.inl h)
    · obtain ⟨e0, hj, rfl⟩ := recvMap_event_preimage hi2
      refine Or.inr (Or.inr (Or.inl ⟨c, c', d, e0, hlt, (hspawn i c c' d).mp hi1, hj, ?_, ?_⟩))
      · rw [recvOnly_ctx hφ] at hctx
        exact hctx
      · rw [recvOnly_ofHw hφ] at hof
        exact hof
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', _shp, (hend i c' _shp).mp hi1, (hjoin j c c').mp hi2, hlt⟩)))
    · obtain ⟨e0, hj, rfl⟩ := recvMap_event_preimage hi2
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inl ⟨c, c', hs, e0, _,
        (hpre j c c' hs _).mp hjpre, hj, ?_⟩⟩))))
      rcases hcases with ⟨hctx, hof⟩ | ⟨c1, hh, a, shp, hge⟩ | ⟨c1, hh, shp, hge⟩
      · refine Or.inl ⟨?_, ?_⟩
        · rw [recvOnly_ctx hφ] at hctx
          exact hctx
        · rw [recvOnly_ofHw hφ] at hof
          exact hof
      · refine Or.inr (Or.inl ⟨c1, hh, a, shp, ?_⟩)
        have hfix : φ i e0 = e0 :=
          recvOnly_of_ne_recv hφ (fun c0 m hc => by
            rw [hc] at hge
            rcases hφ i (.recv c0 m) with h1 | ⟨c1, m1, m2, -, h2, -, -, -⟩
            · rw [h1] at hge; cases hge
            · rw [h2] at hge; cases hge)
        rw [hfix] at hge
        exact hge
      · refine Or.inr (Or.inr ⟨c1, hh, shp, ?_⟩)
        have hfix : φ i e0 = e0 :=
          recvOnly_of_ne_recv hφ (fun c0 m hc => by
            rw [hc] at hge
            rcases hφ i (.recv c0 m) with h1 | ⟨c1, m1, m2, -, h2, -, -, -⟩
            · rw [h1] at hge; cases hge
            · rw [h2] at hge; cases hge)
        rw [hfix] at hge
        exact hge
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inr ⟨c0, c1, hs, c2,
        _, (hpre i c0 c1 hs _).mp hi1, (hjoin j c2 c1).mp hi2⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, e, a, d, c, h2, _,
        (hacc i hh e a d).mp hi1, (hrev j c h2 _).mp hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mpr hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 e.ctx d0).mpr hev⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, e, c, h2, _,
        (hdev i hh e).mp hi1, (hrev j c h2 _).mp hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mpr hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 e.ctx d0).mpr hev⟩⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, cg, ddg, ag, shpg, c, h2, _,
        (hgrant i cg ddg hh ag shpg).mp hi1, (hrev j c h2 _).mp hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mpr hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 cg d0).mpr hev⟩⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hh, csh, ddsh, shpsh, c, h2, _,
        (hshare i csh ddsh hh shpsh).mp hi1, (hrev j c h2 _).mp hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mpr hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 csh d0).mpr hev⟩⟩)))))))
  · rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi1, hi2, hw, hr, ha, hrf, hloc, hlt⟩ |
      h | ⟨c, c', d, e, hlt, hi1, hi2, hctx, hof⟩ | ⟨c, c', _shp, hi1, hi2, hlt⟩ |
      ⟨hlt, (⟨c, c', hs, e, _shp, hjpre, hi2, hcases⟩ | ⟨c0, c1, hs, c2, _shp, hi1, hi2⟩)⟩ |
      ⟨hh, e, a, d, c, h2, _shp, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩ |
      ⟨hh, e, c, h2, _shp, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩ |
      ⟨hh, cg, ddg, ag, shpg, c, h2, _shp2, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩ |
      ⟨hh, csh, ddsh, shpsh, c, h2, _shp2, hi1, hi2, hb, hg, hlt, hncrash, hctxne, hnospawn⟩
    · exact Or.inl ⟨h1, e1, a1, d1, h2, e2, a2, d2, (hacc i h1 e1 a1 d1).mpr hi1,
        (hacc j h2 e2 a2 d2).mpr hi2, hw, hr, ha, hrf, hloc, hlt⟩
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr (Or.inl ⟨c, c', d, φ j e, hlt, (hspawn i c c' d).mpr hi1, ?_, ?_, ?_⟩))
      · show (x.event j).map (φ j) = some (φ j e)
        rw [hi2]
        rfl
      · rw [recvOnly_ctx hφ]
        exact hctx
      · rw [recvOnly_ofHw hφ]
        exact hof
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, c', _shp, (hend i c' _shp).mpr hi1, (hjoin j c c').mpr hi2, hlt⟩)))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inl ⟨c, c', hs, φ i e, _,
        (hpre j c c' hs _).mpr hjpre, ?_, ?_⟩⟩))))
      · show (x.event i).map (φ i) = some (φ i e)
        rw [hi2]
        rfl
      · rcases hcases with ⟨hctx, hof⟩ | ⟨c1, hh, a, shp, hge⟩ | ⟨c1, hh, shp, hge⟩
        · refine Or.inl ⟨?_, ?_⟩
          · rw [recvOnly_ctx hφ]
            exact hctx
          · rw [recvOnly_ofHw hφ]
            exact hof
        · refine Or.inr (Or.inl ⟨c1, hh, a, shp, ?_⟩)
          have hfix : φ i e = e :=
            recvOnly_of_ne_recv hφ (fun c0 m hc => by rw [hc] at hge; cases hge)
          rw [hfix]
          exact hge
        · refine Or.inr (Or.inr ⟨c1, hh, shp, ?_⟩)
          have hfix : φ i e = e :=
            recvOnly_of_ne_recv hφ (fun c0 m hc => by rw [hc] at hge; cases hge)
          rw [hfix]
          exact hge
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hlt, Or.inr ⟨c0, c1, hs, c2,
        _, (hpre i c0 c1 hs _).mpr hi1, (hjoin j c2 c1).mpr hi2⟩⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, e, a, d, c, h2, _,
        (hacc i hh e a d).mpr hi1, (hrev j c h2 _).mpr hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mp hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 e.ctx d0).mp hev⟩⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, e, c, h2, _,
        (hdev i hh e).mpr hi1, (hrev j c h2 _).mpr hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mp hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 e.ctx d0).mp hev⟩⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh, cg, ddg, ag, shpg, c, h2, _,
        (hgrant i cg ddg hh ag shpg).mpr hi1, (hrev j c h2 _).mpr hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mp hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 cg d0).mp hev⟩⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hh, csh, ddsh, shpsh, c, h2, _,
        (hshare i csh ddsh hh shpsh).mpr hi1, (hrev j c h2 _).mpr hi2, hb, hg, hlt,
        fun k k1 k2 hev => hncrash k k1 k2 ((hcr k).mp hev), hctxne,
        fun ⟨s, c0, d0, hsj, hev⟩ => hnospawn ⟨s, c0, d0, hsj, (hspawn s c0 csh d0).mp hev⟩⟩)))))))

/-- Happens-before is the same for a partner execution. -/
theorem hb_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) {i j : Nat} :
    Hb (recvMap φ x) i j ↔ Hb x i j := by
  constructor
  · intro h
    induction h with
    | po h => exact Hb.po h
    | sw h => exact Hb.sw ((sw_recvMap hφ x).mp h)
    | trans _ _ ih1 ih2 => exact Hb.trans ih1 ih2
  · intro h
    induction h with
    | po h => exact Hb.po h
    | sw h => exact Hb.sw ((sw_recvMap hφ x).mpr h)
    | trans _ _ ih1 ih2 => exact Hb.trans ih1 ih2

/-- A crash lies between the same events in a partner execution. -/
theorem crashBetween_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) {a b : Nat} :
    (recvMap φ x).CrashBetween a b ↔ x.CrashBetween a b := by
  have hcrash : ∀ k, (recvMap φ x).event k = some .crash ↔ x.event k = some .crash :=
    fun k => recvMap_event_eq_of_not_recv hφ (fun c m hc => by cases hc)
  simp only [Execution.CrashBetween]
  constructor <;> rintro ⟨k, hk, h1, h2⟩
  · exact ⟨k, (hcrash k).mp hk, (hb_recvMap hφ x).mp h1, (hb_recvMap hφ x).mp h2⟩
  · exact ⟨k, (hcrash k).mpr hk, (hb_recvMap hφ x).mpr h1, (hb_recvMap hφ x).mpr h2⟩

/-- The start domain is the same for a partner execution. -/
theorem startDomainAt_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution)
    {c i d : Nat} : (recvMap φ x).StartDomainAt c i d ↔ x.StartDomainAt c i d := by
  have hspawn : ∀ k c0 d', (recvMap φ x).event k = some (.spawn c0 c d') ↔
      x.event k = some (.spawn c0 c d') :=
    fun k c0 d' => recvMap_event_eq_of_not_recv hφ (fun c1 m hc => by cases hc)
  simp only [Execution.StartDomainAt]
  constructor <;> intro h
  · rcases h with ⟨s, c0, hs, hhb, hmax⟩ | ⟨hno, hdom⟩
    · refine Or.inl ⟨s, c0, (hspawn s c0 d).mp hs, (hb_recvMap hφ x).mp hhb, ?_⟩
      intro t c1 d' ht h1 h2
      exact hmax t c1 d' ((hspawn t c1 d').mpr ht) ((hb_recvMap hφ x).mpr h1)
        ((hb_recvMap hφ x).mpr h2)
    · refine Or.inr ⟨?_, hdom⟩
      intro s c0 d' hs hhb
      exact hno s c0 d' ((hspawn s c0 d').mpr hs) ((hb_recvMap hφ x).mpr hhb)
  · rcases h with ⟨s, c0, hs, hhb, hmax⟩ | ⟨hno, hdom⟩
    · refine Or.inl ⟨s, c0, (hspawn s c0 d).mpr hs, (hb_recvMap hφ x).mpr hhb, ?_⟩
      intro t c1 d' ht h1 h2
      exact hmax t c1 d' ((hspawn t c1 d').mp ht) ((hb_recvMap hφ x).mp h1)
        ((hb_recvMap hφ x).mp h2)
    · refine Or.inr ⟨?_, hdom⟩
      intro s c0 d' hs hhb
      exact hno s c0 d' ((hspawn s c0 d').mp hs) ((hb_recvMap hφ x).mp hhb)

/-- The domain of a context at an event is the same for a partner execution. -/
theorem domainAt_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution)
    {c i d : Nat} : (recvMap φ x).DomainAt c i d ↔ x.DomainAt c i d := by
  have hsw : ∀ k d' shp, (recvMap φ x).event k = some (.switchDomain c d' shp) ↔
      x.event k = some (.switchDomain c d' shp) :=
    fun k d' shp => recvMap_event_eq_of_not_recv hφ (fun c1 m hc => by cases hc)
  simp only [Execution.DomainAt]
  constructor <;> intro h
  · rcases h with ⟨s, _shp, hs1, hs2, hs3, hs4⟩ | ⟨hno, hstart⟩
    · exact Or.inl ⟨s, _shp, hs1, (hsw s d _shp).mp hs2, fun hc => hs3 ((crashBetween_recvMap hφ x).mpr hc),
        fun t d' _shp2 ht1 ht2 ht3 => hs4 t d' _shp2 ht1 ht2 ((hsw t d' _shp2).mpr ht3)⟩
    · refine Or.inr ⟨?_, (startDomainAt_recvMap hφ x).mp hstart⟩
      intro s d' shp hs1 hs2
      exact (crashBetween_recvMap hφ x).mp (hno s d' shp hs1 ((hsw s d' shp).mpr hs2))
  · rcases h with ⟨s, _shp, hs1, hs2, hs3, hs4⟩ | ⟨hno, hstart⟩
    · exact Or.inl ⟨s, _shp, hs1, (hsw s d _shp).mpr hs2, fun hc => hs3 ((crashBetween_recvMap hφ x).mp hc),
        fun t d' _shp2 ht1 ht2 ht3 => hs4 t d' _shp2 ht1 ht2 ((hsw t d' _shp2).mp ht3)⟩
    · refine Or.inr ⟨?_, (startDomainAt_recvMap hφ x).mpr hstart⟩
      intro s d' shp hs1 hs2
      exact (crashBetween_recvMap hφ x).mpr (hno s d' shp hs1 ((hsw s d' shp).mp hs2))

/-- Timing-cell states are the same for a partner execution. -/
theorem uarchAt_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) :
    ∀ j cell, (recvMap φ x).uarchAt j cell = x.uarchAt j cell := by
  have key : ∀ (l : List Nat) (w : Nat) (cell : Nat),
      (∀ k ∈ l, ((x.event k).map (φ k)).bind Ev.setsCell = (x.event k).bind Ev.setsCell) →
      l.foldl (fun w i => (((x.event i).map (φ i)).bind Ev.setsCell).elim w
          fun p => if p.1 = cell then p.2 else w) w =
        l.foldl (fun w i => ((x.event i).bind Ev.setsCell).elim w
          fun p => if p.1 = cell then p.2 else w) w := by
    intro l
    induction l with
    | nil => intro w cell _; rfl
    | cons a l ih =>
      intro w cell hmem
      have ha := hmem a List.mem_cons_self
      have hl : ∀ k ∈ l, ((x.event k).map (φ k)).bind Ev.setsCell =
          (x.event k).bind Ev.setsCell :=
        fun k hk => hmem k (List.mem_cons_of_mem _ hk)
      simp only [List.foldl_cons, ha]
      exact ih _ cell hl
  intro j cell
  simp only [Execution.uarchAt, recvMap]
  apply key
  intro k _
  cases hxi : x.event k with
  | none => rfl
  | some e =>
    simp only [hxi, Option.map_some, Option.bind_some]
    rw [recvOnly_setsCell hφ k e]

/-- Two functions agreeing on a list agree in `filterMap` over it. -/
theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} (l : List α)
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The timeline before an index is the same for a partner execution. -/
theorem timelineBefore_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution) (j : Nat) :
    (recvMap φ x).timelineBefore j = x.timelineBefore j := by
  simp only [Execution.timelineBefore, recvMap]
  apply filterMap_congr_mem
  intro i _
  cases hxi : x.event i with
  | none => rfl
  | some e =>
    simp only [hxi, Option.map_some, Option.bind_some]
    rw [recvOnly_tickOf hφ i e]

/-- The wall time of an event is the same for a partner execution. -/
theorem wallAt_recvMap {φ : Nat → Ev → Ev} (hφ : recvOnly φ) (x : Execution)
    (wall : List (Ctx × Nat) → Nat) (i : Nat) :
    (recvMap φ x).wallAt wall i = x.wallAt wall i := by
  have htick : ∀ k, ((recvMap φ x).event k).bind Ev.tickOf = (x.event k).bind Ev.tickOf := by
    intro k
    cases hxi : x.event k with
    | none => simp only [recvMap, hxi, Option.map_none, Option.bind_none]
    | some e =>
      simp only [recvMap, hxi, Option.map_some, Option.bind_some]
      rw [recvOnly_tickOf hφ k e]
  have hctxi : ((recvMap φ x).event i).elim 0 Ev.ctx = (x.event i).elim 0 Ev.ctx := by
    cases hxi : x.event i with
    | none => simp only [recvMap, hxi, Option.map_none, Option.elim_none]
    | some e =>
      simp only [recvMap, hxi, Option.map_some, Option.elim_some]
      rw [recvOnly_ctx hφ i e]
  have hhas : ((recvMap φ x).event i).any Ev.hasTick = (x.event i).any Ev.hasTick := by
    cases hxi : x.event i with
    | none => simp only [recvMap, hxi, Option.map_none, Option.any_none]
    | some e =>
      simp only [recvMap, hxi, Option.map_some, Option.any_some]
      rw [recvOnly_hasTick hφ i e]
  have hfilter : (List.range (recvMap φ x).size).filter (fun j => i ≤ j ∧
        (((recvMap φ x).event j).bind Ev.tickOf).any
          fun p => p.1 = ((recvMap φ x).event i).elim 0 Ev.ctx) =
      (List.range x.size).filter (fun j => i ≤ j ∧
        ((x.event j).bind Ev.tickOf).any fun p => p.1 = (x.event i).elim 0 Ev.ctx) := by
    apply List.filter_congr
    intro k _
    rw [htick k, hctxi]
  show wall ((recvMap φ x).timelineBefore
      (if ((recvMap φ x).event i).any Ev.hasTick then
        ((((List.range (recvMap φ x).size).filter fun j => i ≤ j ∧
          (((recvMap φ x).event j).bind Ev.tickOf).any
            fun p => p.1 = ((recvMap φ x).event i).elim 0 Ev.ctx).head?.map (· + 1)).getD i)
      else i)) =
    wall (x.timelineBefore
      (if (x.event i).any Ev.hasTick then
        ((((List.range x.size).filter fun j => i ≤ j ∧
          ((x.event j).bind Ev.tickOf).any
            fun p => p.1 = (x.event i).elim 0 Ev.ctx).head?.map (· + 1)).getD i)
      else i))
  rw [hhas, hfilter, timelineBefore_recvMap hφ x]


end Gabbro.Core.Goal.M1.FamB
