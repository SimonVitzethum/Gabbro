module

public import Core.Lang.M0a.Proofs.Live.Next
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Trusted.Proofs.Solo.Next.Progress

/-
  Progress of an accepted text on machine B, from the canonical and from every free start (`goal_progressB`,
  `goal_progressBFree`): the program context can always go on, and in one start it goes on at most so many times.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

/-- Where no context is an interrupt controller, progress rests on no delivery of lines. -/
theorem _root_.Gabbro.Core.Axiomatic.ProgressesB.mute {E : Execution → Prop} {code : Code} {hw : Hw}
    {outside device delivers : Ctx → Bool} {delivered : Bool} (hd : ∀ c, delivers c = false)
    (h : ProgressesB E code hw outside device) : ProgressesB E code hw outside device delivers delivered :=
  ⟨h.1, fun xs hx hf => h.2 xs hx ⟨fun _ _ _ _ _ _ h => absurd h Bool.false_ne_true,
    fun c _ => hf.2 c (.inl (hd c))⟩⟩

/-- Progress of a set of executions of the text that is closed under the next event of the program context. -/
theorem Prog.Accepted.progressesB {p : Prog} {hw : Hw} (hp : p.Accepted) (hs : Selected p.text hw)
    {E : Execution → Prop}
    {outside device delivers : Ctx → Bool} {delivered : Bool} (hd : ∀ c, delivers c = false) (ran : ∀ x, E x → ∃ t0,
        Ran p hw t0 x)
    (canon : ∀ x, E x → x.handoff = canonicalHandoff x.event)
    (next : ∀ x, E x → x.NotEnded 0 → ∃ e : Ev, e.Adds ∧ E (x.snoc 0 e)) :
    ProgressesB E (elaborateText p.text) hw outside device delivers delivered := by
  refine .mute hd ?_
  obtain ⟨K, hK⟩ := hp.pathBound
  refine progresses_of (B := 3 * K) (fun x hx => ?_) (fun x hx i c c' d h => ?_)
      (fun x hx i c c' s s' h => ?_) canon next
    fun x hx hn s h => ?_
  · obtain ⟨_, R⟩ := ran x hx; exact R.wf
  · obtain ⟨_, R⟩ := ran x hx
    rcases (R.solo hp hs).ev _ _ h with h | h | h <;> cases h
  · obtain ⟨_, R⟩ := ran x hx
    rcases (R.solo hp hs).ev _ _ h with h | h | h <;> cases h
  · obtain ⟨_, R⟩ := ran x hx
    obtain ⟨_, u, -, ⟨z, len, M0, M, tr, J, h1⟩, -⟩ := R.paced hp hs hn
    have hz : z ≤ s := by
      refine Nat.le_of_not_lt fun hz => ?_
      rcases J.first with h2 | h2
      · exact Nat.not_lt_zero _ (h2 ▸ hz)
      · have := h (z - 1) (Nat.le_sub_one_of_lt hz)
        exact h2.elim this.1 this.2
    exact Nat.le_trans (work_mono hz) (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) h1)
      (Nat.mul_le_mul_left 3 (hK J.reset J.path)))

/-- What an execution of B takes from outside, as `execsB` and `execsBFrom` say it. -/
def Arrives (M : CodeModel) (p : String) (h : Hw) (x : Execution) : Prop :=
  (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64) ∧
  (h.freshRandom = true → ∀ i c m, x.event i = some (.recv c m) → (M.decl p).random m.qid ≠ [] →
    x.recvCount i c m.qid < x.askCount i c m.qid) ∧
  (∀ i h e a d, x.event i = some (.access h e a d) → (M.decl p).outside e.ctx = true → e.value < 2 ^ 64) ∧
  (∀ i l v, x.event i = some (.fault l v) → v < 2 ^ 64) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp, x.event i = some (.alloc c base size gen owner label kind
    purpose dur ly shp) →
    (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp content,
    x.event i = some (.allocFresh c base size gen owner label kind
    purpose dur ly shp content) →
    (M.decl p).outside c = true → label = (M.decl p).clearance c ∧ owner = M.initDom p c ∧ h.zeroesFresh = false) ∧
  (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → (M.decl p).outside c = true →
    shp = (M.decl p).clearance c) ∧
  ∀ i c d h shp, x.event i = some (.share c d h shp) → (M.decl p).outside c = true →
    shp = (M.decl p).clearance c

/-- An event of the program context takes nothing from outside. -/
theorem Arrives.snoc {M : CodeModel} {t : String} {h : Hw} {x : Execution} {e : Ev} (A : Arrives M t h x)
    (S : Solo x h) (hh : x.handoff = canonicalHandoff x.event) (ha : e.Adds) (ho : (M.decl t).outside 0 = false) :
    Arrives M t h (x.snoc 0 e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := A
  have T := S.twin hh ha
  refine ⟨fun i c m he => ?_, fun hf i c m he hr => ?_, fun i a b c d he ho' => ?_, fun i l v he => ?_,
    fun i c b s g o l k p d ly shp he => ?_, fun i c b s g o l k p d ly shp ct he => ?_, fun i c d a b shp he => ?_,
    fun i c d a shp he => ?_⟩ <;> rcases snoc_cases S.wf he with ⟨hi, h'⟩ | ⟨-, rfl⟩
  · exact h1 _ _ _ h'
  · exact ha.elim
  · rw [(T.count hi _ _).1, (T.count hi _ _).2]
    exact h2 hf _ _ _ h' hr
  · exact ha.elim
  · exact h3 _ _ _ _ _ h' ho'
  · rw [show b.ctx = 0 from ha, ho] at ho'
    cases ho'
  · exact h4 _ _ _ h'
  · exact ha.elim
  · exact h5 _ _ _ _ _ _ _ _ _ _ _ _ h'
  · exact ha.elim
  · exact h6 _ _ _ _ _ _ _ _ _ _ _ _ _ h'
  · exact ha.elim
  · exact h7 _ _ _ _ _ _ h'
  · exact ha.elim
  · exact h8 _ _ _ _ _ h'
  · exact ha.elim

/-- An event of the program context is no fault of the memory. -/
theorem within_snoc {d : Decl} {x : Execution} {e : Ev} (hx : x.WellFormed) (ha : e.Adds) (h : WithinEnvelopeB d x) :
    WithinEnvelopeB d (x.snoc 0 e) := fun k pt hf => by
  obtain ⟨ls, h1, h2⟩ := h k pt hf
  refine ⟨ls, h1, fun i l v he => ?_⟩
  rcases snoc_cases hx he with ⟨-, h'⟩ | ⟨-, rfl⟩
  · exact h2 i l v h'
  · exact ha.elim

section goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
include ha he

/-- Progress on B, from the canonical start. -/
theorem goal_progressB : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ProgressesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c) (deviceCtx p) (M.decl p).delivers h.lineDelivered := by
  intro t h hac hr _
  obtain ⟨p, hp, rfl, hs, hcode, h1, -⟩ := on_text M ha he hac hr
  have ho : (M.decl p.text).outside 0 = false := (hp.calm hs).main
  rw [hcode]
  refine hp.progressesB hs (fun c => congrFun (hp.calm hs).delivers c) (fun x hx => h1 x hx.1) (fun x hx =>
      hx.1.1.parts.2.2.2.2.2) fun x hx hn => ?_
  obtain ⟨⟨h2, h3, h4⟩, h5⟩ := hx
  obtain ⟨q, hq, h6, hs', R⟩ := ran_init M ha he hac hr ⟨h2, h3, h4⟩
  rw [← h6] at hcode
  have hh := h2.parts.2.2.2.2.2
  have S := R.solo hq hs'
  rw [← h6, hcode] at h2
  obtain ⟨e, h7, h8⟩ := R.next hq hs' h2 rfl hn
  refine ⟨e, h7, ⟨?_, h3, Arrives.snoc h4 S hh h7 ho⟩, within_snoc S.wf h7 h5⟩
  rw [← h6, hcode]
  exact h8

/-- Progress on B, from every free start. -/
theorem goal_progressBFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
    ProgressesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c) (deviceCtx p) (M.decl p).delivers h.lineDelivered := by
  intro t h hac hr _ t0 img ua0 _
  obtain ⟨p, hp, rfl, hs, hcode, -, h1⟩ := on_text M ha he hac hr
  have ho : (M.decl p.text).outside 0 = false := (hp.calm hs).main
  rw [hcode]
  refine hp.progressesB hs (fun c => congrFun (hp.calm hs).delivers c) (fun x hx => h1 _ _ _ x hx.1) (fun x hx =>
      hx.1.1.parts.2.2.2.2.2) fun x hx hn => ?_
  obtain ⟨⟨h2, h3, h0, h4⟩, h5⟩ := hx
  obtain ⟨q, hq, h6, hs', R⟩ := ran_from M ha he hac hr ⟨h2, h3, h0, h4⟩
  rw [← h6] at hcode
  have hh := h2.parts.2.2.2.2.2
  have S := R.solo hq hs'
  rw [← h6, hcode] at h2
  obtain ⟨e, h7, h8⟩ := R.next hq hs' h2 rfl hn
  refine ⟨e, h7, ⟨?_, h3, h0, Arrives.snoc h4 S hh h7 ho⟩, within_snoc S.wf h7 h5⟩
  rw [← h6, hcode]
  exact h8

end goal

end Gabbro.Core.Lang.M0a
