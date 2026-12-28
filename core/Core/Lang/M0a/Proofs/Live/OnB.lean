module

public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.Live.Crew.Within
public import Core.Trusted.Proofs.AB.Several.Next.Follows
public import Core.Trusted.Proofs.AB.Several.Next.Progress

/-
  Progress of a program in order on machine B, with all its contexts, from the canonical and from every free start
  (`Prog.Ok.progressB`, `Prog.Ok.progressBFree`; `goal_progressB` and `goal_progressBFree` for accepted texts): as long
  as a context has not ended some context can go on, and in one start each of them goes on at most so many times.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal Gabbro.Core.AB

/-- Where no context is an interrupt controller, progress rests on no delivery of lines. -/
theorem _root_.Gabbro.Core.Axiomatic.ProgressesB.mute {E : Execution → Prop} {code : Code} {hw : Hw}
    {outside device delivers : Ctx → Bool} {delivered : Bool} (hd : ∀ c, delivers c = false)
    (h : ProgressesB E code hw outside device) : ProgressesB E code hw outside device delivers delivered :=
  ⟨h.1, fun xs hx hf => h.2 xs hx ⟨fun _ _ _ _ _ _ h => absurd h Bool.false_ne_true,
    hf.2.1, fun c _ => hf.2.2 c (.inl (hd c))⟩⟩

/-- A context that can go on in a program of several contexts is free. -/
theorem Able.free {code : Code} {u : CSys} {c : Ctx} (h : Able code u c) : u.Free code c :=
  have ⟨i, h1, _, h2, h3⟩ := h.can
  ⟨h.started, h.ended, i, h1, h2, h3⟩

/-- An instruction ticks and touches at most three times, and what a party outside does is no work of the contexts. -/
theorem paces_acts (c : Ctx) : ∀ {es : List (Option CEv)}, (∀ o ∈ es, CEv.Acts o) →
    (emitted CEv.emit es).countP (·.paceOf c) ≤ 3 * es.countP isAct
  | [], _ => Nat.le_refl _
  | o :: es, h => by
    have h1 := paces_acts c fun o ho => h o (List.mem_cons_of_mem _ ho)
    have h2 := h o List.mem_cons_self
    have h3 : (CEv.emit o).countP (·.paceOf c) ≤ 3 * if isAct o then 1 else 0 := by
      cases o with
      | none => exact h2.elim
      | some e =>
        cases e with
        | act c r _ d cell w rd =>
          refine Nat.le_trans List.countP_le_length ?_
          cases r with
          | none => exact Nat.le_succ 2
          | some r => exact Nat.le_refl 3
        | env st => cases st <;> first | exact h2.elim | exact Nat.le_refl _
        | _ => exact h2.elim
    rw [show emitted CEv.emit (o :: es) = CEv.emit o ++ emitted CEv.emit es from List.flatMap_cons,
      List.countP_append, List.countP_cons, Nat.add_comm, Nat.mul_add]
    exact Nat.add_le_add h1 h3

/-- What the program can do on A goes on, and is bounded: the two facts progress on B rests on. -/
theorem Prog.Ok.lively {p : Prog} {hw : Hw} (hp : p.Ok) (hs : Selected p.text hw) :
    (∀ R u run L, Rooted (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) R →
      Reached (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) R u run L → ∀ c,
      u.ref.started c = true → u.ref.ended c = false →
        ∃ d, d ∈ p.rig.crew ∧ (Decl.ofText p.text).outside d = false ∧ u.Free (elaborateText p.text) d) ∧
    ∃ B, ∀ R u run L, Rooted (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) R →
      Reached (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) R u run L →
        ∀ c, 2 * run.countP (·.paceOf c) ≤ B := by
  have hG := hp.rig hs
  obtain ⟨K, hK⟩ := hG.within
  have root : ∀ {R}, Rooted (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) R →
      ∃ see, p.rig.Alive (elaborateText p.text) (Decl.ofText p.text) hw see R.sys := fun hR =>
    hG.rooted (p.rig_dom ▸ hR)
  refine ⟨fun R u run L hR hr c hc he => ?_, 2 * (3 * K), fun R u run L hR hr c => ?_⟩
  · obtain ⟨_, h⟩ := root hR
    obtain ⟨es, h1, -⟩ := hr.by_
    obtain ⟨_, h⟩ := (Rig.Alive.run hG h1 h).1
    obtain ⟨d, hd⟩ := h.able hG hc he
    obtain ⟨_, _, h2, _⟩ := h.seg
    have hm := h2.member d hd.started
    exact ⟨d, hm, hG.ok.inside d hm, hd.free⟩
  · obtain ⟨_, h⟩ := root hR
    obtain ⟨es, h1, h2, rfl⟩ := hr.by_
    refine Nat.mul_le_mul_left 2 (Nat.le_trans (paces_acts c h2) (Nat.mul_le_mul_left 3 (hK h h1 fun e he hx => ?_)))
    rcases hx with rfl | rfl <;> exact h2 _ he

/-- A set of executions of the program that is closed under the next event of its contexts. -/
structure OpenEnded (p : Prog) (hw : Hw) (t0 : Ctx → TCtl) (img ua : Nat → Nat) (E : Execution → Prop) : Prop where
  ran : ∀ x, E x → Ran p hw t0 x ∧ ExecutionOfFrom (elaborateText p.text) hw (Decl.ofText p.text).outside
    (Decl.ofText p.text).device (Decl.ofText p.text).clearance (domainsOfText p.text) t0 img ua x
  next : ∀ x, E x → ∀ d e, (Decl.ofText p.text).outside d = false → e.AddsOf d →
    ExecutionOfFrom (elaborateText p.text)
      hw (Decl.ofText p.text).outside (Decl.ofText p.text).device (Decl.ofText p.text).clearance (domainsOfText p.text)
        t0 img ua (x.snoc d e) → E (x.snoc d e)

/-- In such a set some context goes on while one has not ended, and each of them goes on at most so many times. -/
theorem OpenEnded.lively {p : Prog} {hw : Hw} {t0 : Ctx → TCtl} {img ua : Nat → Nat} {E : Execution → Prop}
    (C : OpenEnded p hw t0 img ua E) (hp : p.Ok) (hs : Selected p.text hw) :
    (∀ x, E x → x.WellFormed) ∧ (∀ x, E x → x.handoff = canonicalHandoff x.event) ∧
      (∀ x, E x → ∀ c, (Decl.ofText p.text).outside c = false → x.StartedThisStart c → x.NotEnded c →
        ∃ d ∈ p.rig.crew, x.NotEnded d ∧ ∃ e : Ev, e.AddsOf d ∧ E (x.snoc d e)) ∧
      ∃ B, ∀ x, E x → ∀ d ∈ p.rig.crew, x.NotEnded d → ∀ s, (∀ i, s ≤ i → x.event i ≠ some .crash ∧
        x.event i ≠ some .crashWarm) → x.toil d s x.size ≤ B := by
  have W := fun x hx => (C.ran x hx).1.watchFrom hp hs (C.ran x hx).2
  obtain ⟨live, B, short⟩ := hp.lively hs
  have hG := hp.rig hs
  refine ⟨fun x hx => (W x hx).several.wf, fun x hx => (W x hx).several.handoff, fun x hx c hc h1 h2 => ?_,
    B, fun x hx d hm hn s h => ?_⟩
  · obtain ⟨d, h3, h4, h5, e, h6, h7, h8⟩ := (W x hx).follows (crew := (· ∈ p.rig.crew)) hc h1 h2
      fun R u run L hR hr => live R u run L hR hr c
    exact ⟨d, h3, h5, e, h6, C.next x hx d e h4 h6 h8⟩
  · exact (W x hx).toiled (hG.ok.inside d hm) hn h fun R u run L hR hr => short R u run L hR hr d

/-- Progress of such a set. -/
theorem OpenEnded.progresses {p : Prog} {hw : Hw} {t0 : Ctx → TCtl} {img ua : Nat → Nat} {E : Execution → Prop}
    (C : OpenEnded p hw t0 img ua E) (hp : p.Ok) (hs : Selected p.text hw) {outside device delivers : Ctx → Bool}
    {delivered : Bool} (hd : ∀ c, delivers c = false)
    (ho : ∀ c, outside c = false → (Decl.ofText p.text).outside c = false) :
    ProgressesB E (elaborateText p.text) hw outside device delivers delivered := by
  obtain ⟨h1, h2, h3, B, h4⟩ := C.lively hp hs
  exact .mute hd (progresses_crew h1 h2 (fun x hx c hc => h3 x hx c (ho c hc)) h4)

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

section snoc

variable {d : Ctx} {x : Execution} {e : Ev}

/-- An event of a context of the program takes nothing from outside. -/
theorem Arrives.snoc {M : CodeModel} {t : String} {h : Hw} (A : Arrives M t h x) (hx : x.WellFormed)
    (hr : ∀ q, (M.decl t).random q = []) (ha : e.AddsOf d) (ho : (M.decl t).outside d = false) :
    Arrives M t h (x.snoc d e) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := A
  have no : ∀ {c : Ctx} {P : Prop}, c = d → (M.decl t).outside c = true → P := fun h h' => by
    rw [h, ho] at h'
    cases h'
  refine ⟨fun i c m he => ?_, fun hf i c m he hq => absurd (hr _) hq, fun i a b c d he ho' => ?_, fun i l v he => ?_,
    fun i c b s g o l k p d ly shp he => ?_, fun i c b s g o l k p d ly shp ct he => ?_, fun i c d a b shp he ho' => ?_,
    fun i c d a shp he ho' => ?_⟩ <;> rcases snoc_cases hx he with ⟨-, h'⟩ | ⟨-, rfl⟩
  · exact h1 _ _ _ h'
  · exact ha.elim
  · exact h3 _ _ _ _ _ h' ho'
  · exact no ha.1 ho'
  · exact h4 _ _ _ h'
  · exact ha.elim
  · exact h5 _ _ _ _ _ _ _ _ _ _ _ _ h'
  · exact ha.elim
  · exact h6 _ _ _ _ _ _ _ _ _ _ _ _ _ h'
  · exact ha.elim
  · exact h7 _ _ _ _ _ _ h' ho'
  · exact no ha.1 ho'
  · exact h8 _ _ _ _ _ h' ho'
  · exact no ha ho'

/-- An event of a context of the program is no fault of the memory. -/
theorem within_snoc {D : Decl} (hx : x.WellFormed) (ha : e.AddsOf d) (h : WithinEnvelopeB D x) :
    WithinEnvelopeB D (x.snoc d e) := fun k pt hf => by
  obtain ⟨ls, h1, h2⟩ := h k pt hf
  refine ⟨ls, h1, fun i l v he => ?_⟩
  rcases snoc_cases hx he with ⟨-, h'⟩ | ⟨-, rfl⟩
  · exact h2 i l v h'
  · exact ha.elim

end snoc

section ordered

variable (M : CodeModel) (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include he

/-- The executions of a program in order from the canonical start are closed under the next event. -/
theorem Prog.Ok.openEndedB {p : Prog} {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h) :
    OpenEnded p h (TCtl.init (elaborateText p.text)) (fun _ => 0) (fun _ => 0)
      (InEnvelopeB (M.decl p.text) (M.execsB p.text h)) := by
  have hs : Selected p.text h := selected he hr
  have hc := hp.model_code M he
  refine ⟨fun x hx => ⟨hp.ranInit M he hr hx.1, hc ▸ hx.1.1⟩, fun x hx d e hd ha h1 => ?_⟩
  have hw := (hp.ranInit M he hr hx.1).wf
  obtain ⟨⟨-, h3, h4⟩, h5⟩ := hx
  exact ⟨⟨hc.symm ▸ h1, h3, Arrives.snoc h4 hw (hp.calm hs).random ha hd⟩, within_snoc hw ha h5⟩

/-- Progress on B of a program in order, from the canonical start. -/
theorem Prog.Ok.progressB {p : Prog} {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h) :
    ProgressesB (InEnvelopeB (M.decl p.text) (M.execsB p.text h)) (M.code p.text) h
      (fun c => (M.decl p.text).outside c || deviceCtx p.text c) (deviceCtx p.text) (M.decl p.text).delivers
        h.lineDelivered := by
  have hs : Selected p.text h := selected he hr
  rw [hp.model_code M he]
  exact (hp.openEndedB M he hr).progresses hp hs (fun c => congrFun (hp.calm hs).delivers c)
    fun c h => (Bool.or_eq_false_iff.mp h).1

/-- The executions of a program in order from a free start are closed under the next event. -/
theorem Prog.Ok.openEndedBFree {p : Prog} {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h) (t0 : Ctx → TCtl)
    (img ua0 : Nat → Nat) : OpenEnded p h t0 img ua0 (InEnvelopeB (M.decl p.text) (M.execsBFrom p.text h t0 img ua0))
        := by
  have hs : Selected p.text h := selected he hr
  have hc := hp.model_code M he
  refine ⟨fun x hx => ⟨hp.ranFrom M he hr hx.1, hc ▸ hx.1.1⟩, fun x hx d e hd ha h1 => ?_⟩
  have hw := (hp.ranFrom M he hr hx.1).wf
  obtain ⟨⟨-, h3, h0, h4⟩, h5⟩ := hx
  exact ⟨⟨hc.symm ▸ h1, h3, h0, Arrives.snoc h4 hw (hp.calm hs).random ha hd⟩, within_snoc hw ha h5⟩

/-- Progress on B of a program in order, from every free start. -/
theorem Prog.Ok.progressBFree {p : Prog} {h : Hw} (hp : p.Ok) (hr : M.rowsHold p.text h) (t0 : Ctx → TCtl)
    (img ua0 : Nat → Nat) : ProgressesB (InEnvelopeB (M.decl p.text) (M.execsBFrom p.text h t0 img ua0))
      (M.code p.text) h (fun c => (M.decl p.text).outside c || deviceCtx p.text c) (deviceCtx p.text)
        (M.decl p.text).delivers h.lineDelivered := by
  have hs : Selected p.text h := selected he hr
  rw [hp.model_code M he]
  exact (hp.openEndedBFree M he hr t0 img ua0).progresses hp hs (fun c => congrFun (hp.calm hs).delivers c)
    fun c h => (Bool.or_eq_false_iff.mp h).1

end ordered

section goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
include ha he

/-- Progress on B, from the canonical start. -/
theorem goal_progressB : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ProgressesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c) (deviceCtx p) (M.decl p).delivers h.lineDelivered := by
  intro t h hac hr _
  obtain ⟨p, hp, rfl, -⟩ := on_text M ha he hac hr
  exact hp.progressB M he hr

/-- Progress on B, from every free start. -/
theorem goal_progressBFree : ∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
    ProgressesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c) (deviceCtx p) (M.decl p).delivers h.lineDelivered := by
  intro t h hac hr _ t0 img ua0 _
  obtain ⟨p, hp, rfl, -⟩ := on_text M ha he hac hr
  exact hp.progressBFree M he hr t0 img ua0

end goal

end Gabbro.Core.Lang.M0a
