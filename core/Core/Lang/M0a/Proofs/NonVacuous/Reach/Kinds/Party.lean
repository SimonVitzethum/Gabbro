module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Kinds.Rough
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Answer
public import Core.Lang.M0a.Proofs.NonVacuous.Reach.ChoicesB

/-
  Steps of A that occur in runs of accepted texts: those of a declared party, which allocates a cell of its own, reads
  it and gives its handle to the program, and those of the hardware and of the program itself.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- A step of the kind of `r` occurs in a run of an accepted text on A. -/
def StepSeen (r : Step) : Prop :=
  ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧ ∃ s e t r', Reaches (stage.step p h) (stage.init p) s ∧
    stage.step p h s e t ∧ r' ∈ CEv.emit e ∧ r'.ctorIdx = r.ctorIdx

/-- What a run emits, a step of it emits. -/
theorem emitted_seen {p : String} {h : Hw} {es : List (Option CEv)} {u : CSys} (ha : stage.accepts p)
    (hr : stage.rowsHold p h) {s : CSys} {es₀ : List (Option CEv)}
    (h0 : ReachesBy (stage.step p h) (stage.init p) es₀ s)
    (H : ReachesBy (stage.step p h) s es u) {r' r : Step} (hm : r' ∈ emitted CEv.emit es)
    (he : r'.ctorIdx = r.ctorIdx) : StepSeen r := by
  induction H generalizing es₀ with
  | refl => cases hm
  | cons e h1 _ ih =>
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨_, h, ha, hr, _, e, _, _, reaches_of_by h0, h1, hm, he⟩
    · exact ih (reachesBy_append h0 (.cons e h1 (.refl _))) hm

/-- The first party a program names is outside. -/
theorem names_party (p : Prog) (h : 0 < p.parties.length) : (stage.decl p.text).outside 1 = true := by
  have go : ∀ t, DeclLine.outside 1 0 ∈ declLines t → (stage.decl t).outside 1 = true := fun t ht =>
    List.any_eq_true.mpr ⟨_, ht, beq_self_eq_true _⟩
  refine go _ (p.declared (l := .outside 1 0) ?_)
  rw [Prog.headLines, Prog.headAt, headerWith, headerLines]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_flatMap.mpr ⟨1, List.mem_map.mpr ⟨0, List.mem_range.mpr h, rfl⟩, .head _⟩

/-- The label the party speaks at. -/
abbrev partyLabel : Nat := (stage.decl Prog.asker.text).clearance 1

/-- The party allocates a page. -/
def pageAlloc : Step := .alloc 1 0 512 partyLabel .data 0 0 (rawLayout 512) false partyLabel

/-- The handle of the page. -/
def partyCap : Cap := ⟨0, 0, true⟩

/-- The party reads the first word of the page. -/
def partyRead : Event := ⟨1, .read, 0, .rlx, 0, none, 1, 0, 0, {}, none, none⟩

/-- **What a declared party may do from the start of an accepted text**: it allocates, and reads, gives and shares what
    it allocated. -/
theorem party_steps {h : Hw} (hd : h.dmaCoherent = true) (hg : h.pageWords = 512)
    (hp : h.pool = none) : ∃ s,
    stage.step Prog.asker.text h (stage.init Prog.asker.text) (some (.env pageAlloc)) s ∧
    ∀ r ∈ [Step.access 1 partyCap partyRead none 0, .grant 1 0 partyCap none partyLabel, .share 1 0 partyCap
        partyLabel],
      ∃ t, stage.step Prog.asker.text h s (some (.env r)) t := by
  have ho : (stage.decl Prog.asker.text).outside 1 = true := names_party _ Nat.one_pos
  have hv : (stage.decl Prog.asker.text).device 0 = false := Prog.asker.headed.device 0
  have hn : durableOfText Prog.asker.text = none := Prog.asker.headed.durable
  have h1 : (1 : Nat) < 2 ^ 64 := Nat.one_lt_two_pow (by omega)
  have hu : Usable (Step.apply (stage.start Prog.asker.text) pageAlloc) 1 partyCap := ⟨.head _, _, rfl, rfl, rfl⟩
  refine ⟨_, .env (r := pageAlloc) ⟨ho, rfl, rfl, .inl rfl, Nat.le_of_ble_eq_true rfl,
    rfl, rfl, fun b n hb => ?_, nofun, nofun, rfl, Nat.zero_mod _, by rw [hg], Nat.le_of_ble_eq_true rfl, h1,
    fun _ h => by rw [hp] at h; cases h⟩
    ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩, List.forall_mem_cons.mpr ⟨⟨_, .env ⟨ho, nofun, fun _ => .inl ⟨.head _,
      nofun, .inl ⟨nofun, _, rfl, rfl, nofun, ?_, fun _ _ => .inr rfl⟩⟩, rfl, .inr rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩,
      rfl, rfl, Nat.two_pow_pos 64, fun _ => ⟨fun _ => (ite_self (0 : Nat)).symm, fun h => ?_⟩⟩
      ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩⟩, List.forall_mem_cons.mpr ⟨⟨_, .env ⟨ho, hv, hu, rfl, rfl, h1⟩
        ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩⟩, List.forall_mem_singleton.mpr ⟨_, .env ⟨ho, hv, hu, rfl, h1⟩
          ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩⟩⟩⟩⟩
  · exact nomatch hn.symm.trans hb
  · rw [OnPages, hg]
    exact ⟨Nat.le_refl _, Nat.le_of_ble_eq_true rfl⟩
  · exact nomatch hd.symm.trans h

/-- What the party may do after its allocation. -/
theorem party_does {h : Hw} (hd : h.dmaCoherent = true) (hg : h.pageWords = 512)
    (hp : h.pool = none) {r : Step}
    (hm : r ∈ [Step.access 1 partyCap partyRead none 0, .grant 1 0 partyCap none partyLabel,
      .share 1 0 partyCap partyLabel]) :
    ∃ t, ReachesBy (stage.step Prog.asker.text h) (stage.init Prog.asker.text) [some (.env pageAlloc), some (.env r)]
        t := by
  obtain ⟨s, h1, h2⟩ := party_steps hd hg hp
  obtain ⟨t, h3⟩ := h2 r hm
  exact ⟨t, .cons _ h1 (.cons _ h3 (.refl _))⟩

/-- **A run of an accepted text that sends and asks**, of the program's own steps. -/
theorem asker_speaks : ∃ h es u, stage.rowsHold Prog.asker.text h ∧ h.dmaCoherent = true ∧
    ReachesBy (stage.step Prog.asker.text h) (stage.init Prog.asker.text) es u ∧ (∀ o ∈ es, CEv.Asked o) ∧
    (∃ q, Step.ask 0 q ∈ emitted CEv.emit es) ∧ ∃ c m ch b a, Step.send c m ch b a ∈ emitted CEv.emit es := by
  have hp := Prog.asker_ok
  obtain ⟨h, hr, H⟩ := accepted_calm hp.accepts
  obtain ⟨p, -, ht, hs, hc, -⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) hp.accepts hr
  rw [ht] at hs
  obtain ⟨es, w, m, r, q, h1, h2, -, -, -, h3, -, -, -, -, h4⟩ := asker_looks hs H
  have hn : durableOfText Prog.asker.text = none := hp.headed.durable
  refine ⟨h, es, w, hr, H.dma, ?_, h2, ⟨q, h3⟩, h4⟩
  unfold CodeModel.init CodeModel.step
  rw [hc, hn]
  exact h1

/-- The kinds of steps the forms of the stage do not make, and those that stand open here. -/
def stepLater : Step → Bool
  | .recv .. | .crash | .writeBack .. | .flushDev .. | .alloc .. | .access .. | .grant .. | .share .. | .tick ..
  | .touch .. | .endCtx .. | .spec .. | .noise .. | .ask .. | .send .. => false
  | _ => true

/-- **Kinds of steps that occur in a run of an accepted text on A.** -/
theorem steps_seen (r : Step) (hl : stepLater r = false) : StepSeen r := by
  have ha := Prog.asker_ok.accepts
  have hi : (stage.decl Prog.asker.text).outside 0 = false := Prog.asker_ok.1.home_inside
  have ho : (stage.decl Prog.asker.text).outside 1 = true := names_party _ Nat.one_pos
  have hn : (stage.decl Prog.asker.text).random 0 = [] := Prog.asker.headed.random 0
  obtain ⟨h, hr, hc, ht, hd, hg⟩ := accepted_rough ha
  obtain ⟨es, w, sh, v, d, cell, x, rd, u, h1, h2, h3, -⟩ := ending_run ha hr
  have hall : ∀ r' ∈ CEv.emit (some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)), r'.ctorIdx = r.ctorIdx →
      StepSeen r := fun r' hm he => ⟨_, h, ha, hr, w, _, u, r', reaches_of_by h3, h2, hm, he⟩
  have env : ∀ {r' : Step} {t : CSys}, stage.step Prog.asker.text h (stage.init Prog.asker.text) (some (.env r')) t →
      r'.ctorIdx = r.ctorIdx → StepSeen r := fun k he => ⟨_, h, ha, hr, _, _, _, _, .refl _, k, .head _, he⟩
  have two : ∀ {r' : Step}, r' ∈ [Step.access 1 partyCap partyRead none 0, .grant 1 0 partyCap none partyLabel,
      .share 1 0 partyCap partyLabel] → r'.ctorIdx = r.ctorIdx → StepSeen r := fun hm he =>
    have ⟨_, k⟩ := party_does hd hg hr.2.2.2.2.2.2 hm
    emitted_seen ha hr (.refl _) k (.tail _ (.head _)) he
  cases r with
  | recv => exact env (.env (r := .recv 0 ⟨0, (stage.decl Prog.asker.text).qlabel 0, 0⟩) ⟨rfl, rfl, Nat.two_pow_pos 64,
      fun h => absurd hn h⟩
      ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) rfl
  | crash => exact env (.env (r := .crash) (.inl hc) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩) rfl
  | writeBack => exact env (.env (r := .writeBack 0) (.inl hc) ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) rfl
  | flushDev => exact env (.env (r := .flushDev 1 0 0) ho ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) rfl
  | alloc => exact have ⟨_, k, _⟩ := party_steps hd hg hr.2.2.2.2.2.2; env k rfl
  | access => exact two (.head _) rfl
  | grant => exact two (.tail _ (.head _)) rfl
  | share => exact two (.tail _ (.tail _ (.head _))) rfl
  | endCtx => exact hall _ (.head _) rfl
  | tick => exact hall _ (.tail _ (.head _)) rfl
  | touch => exact hall _ (.tail _ (.tail _ (.head _))) rfl
  | spec =>
    exact ⟨_, h, ha, hr, _, _, _, _, .refl _, .spec (c := 0) (fun hf => absurd (hf 0 rfl hi) Bool.false_ne_true) hi rfl
      rfl rfl (Nat.zero_le _) (.inl .stop), .head _, rfl⟩
  | noise => exact ⟨_, h, ha, hr, _, _, _, _, .refl _, .noise (cell := 0) (w := 0) (.inl (ht 0)), .head _, rfl⟩
  | ask =>
    obtain ⟨h, es, u, hr, -, h1, -, ⟨q, h2⟩, -⟩ := asker_speaks
    exact emitted_seen ha hr (.refl _) h1 h2 rfl
  | send =>
    obtain ⟨h, es, u, hr, -, h1, -, -, c, m, ch, b, a, h2⟩ := asker_speaks
    exact emitted_seen ha hr (.refl _) h1 h2 rfl
  | _ => cases hl

/-- An event of the kind of `e` occurs in an execution of an accepted text on B. -/
def EvSeen (e : Axiomatic.Ev) : Prop :=
  ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧ ∃ x i e', stage.execsB p h x ∧ x.event i = some e' ∧
    e'.ctorIdx = e.ctorIdx

/-- What the program does in a run of A, or is answered, an execution of B has. -/
theorem asked_seenB {p : String} {h : Hw} {es : List (Option CEv)} {u : CSys} (ha : stage.accepts p)
    (hr : stage.rowsHold p h) (hd : h.dmaCoherent = true) (H : ReachesBy (stage.step p h) (stage.init p) es u)
    (hq : ∀ o ∈ es, CEv.Asked o) {r : Step} (hm : r ∈ emitted CEv.emit es) {e : Axiomatic.Ev}
    (he : ∀ s evs, (AB.readStep s evs r).ctorIdx = e.ctorIdx) : EvSeen e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
  exact ⟨p, h, ha, hr, _, k, _, asked_execB ha hr hd H hq, AB.readRun_get _ _ k hk, he _ _⟩

/-- What the outside says in an event of B is what the text declares. -/
def Declared (p : String) : Axiomatic.Ev → Prop
  | .recv _ m => m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64 ∧ (stage.decl p).random m.qid = []
  | .access _ e _ _ => (stage.decl p).outside e.ctx = true → e.value < 2 ^ 64
  | .fault _ v => v < 2 ^ 64
  | .alloc c _ _ _ owner label .. => (stage.decl p).outside c = true →
      label = (stage.decl p).clearance c ∧ owner = stage.initDom p c
  | .allocFresh c .. => (stage.decl p).outside c = true → False
  | .grant c _ _ _ shp | .share c _ _ shp => (stage.decl p).outside c = true → shp = (stage.decl p).clearance c
  | _ => True

/-- An execution of the text whose events are as declared is one of B. -/
theorem declared_execB {t : String} {h : Hw} {x : Axiomatic.Execution}
    (h1 : Axiomatic.ExecutionOf (stage.code t) h (stage.decl t).outside (stage.decl t).device (stage.decl t).clearance
      (stage.initDom t) x) (h2 : x.durRegion = durableOfText t) (h3 : ∀ i e, x.event i = some e → Declared t e) :
    stage.execsB t h x :=
  ⟨h1, h2, fun _ _ _ h => ⟨(h3 _ _ h).1, (h3 _ _ h).2.1⟩, fun _ _ _ _ h h' => absurd (h3 _ _ h).2.2 h',
    fun _ _ _ _ _ h => h3 _ _ h, fun _ _ _ h => h3 _ _ h, fun _ _ _ _ _ _ _ _ _ _ _ _ h => h3 _ _ h,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h h' => (h3 _ _ h h').elim, fun _ _ _ _ _ _ h => h3 _ _ h,
    fun _ _ _ _ _ h => h3 _ _ h⟩

/-- A run that keeps the guarantees and whose events are as declared is, read as events, an execution of B. -/
theorem run_reads {t : String} {h : Hw} (hd : h.dmaCoherent = true) {es : List (Option CEv)} {u : CSys}
    (H : ReachesBy (stage.step t h) (stage.init t) es u)
    (hg : RunGuarantees (stage.decl t) (stage.start t) (emitted CEv.emit es) h)
    (hq : ∀ e ∈ AB.readRun (stage.start t) [] (emitted CEv.emit es), Declared t e) :
    stage.execsB t h (Axiomatic.Execution.ofList (AB.readRun (stage.start t) [] (emitted CEv.emit es))
      (stage.initDom t) (durableOfText t)) := by
  have hR := (AB.reaches_origin H (fun _ h => absurd h List.not_mem_nil)
    (AB.not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2
  exact declared_execB (AB.readX_executionOf H (AB.keeps_of_guarantees hg) hd (AB.agree_confined ⟨hR, hg, hd⟩)
    (AB.agree_sharesConfined ⟨hR, hg, hd⟩)) rfl fun i e he => hq e (List.mem_of_getElem? he)

/-- **A run of an accepted text whose events are as declared is an execution of B.** -/
theorem run_execB {p : String} {h : Hw} (ha : stage.accepts p) (hr : stage.rowsHold p h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {u : CSys} (H : ReachesBy (stage.step p h) (stage.init p) es u)
    (hq : ∀ e ∈ AB.readRun (stage.start p) [] (emitted CEv.emit es), Declared p e) :
    stage.execsB p h (Axiomatic.Execution.ofList (AB.readRun (stage.start p) [] (emitted CEv.emit es))
      (stage.initDom p) (durableOfText p)) := by
  refine run_reads hd H ?_ hq
  obtain ⟨p, hp, rfl, hs, hc, h0⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hr
  rw [CodeModel.step, hc] at H
  exact (h0.guarantees hp hs H).2.1

/-- The kinds of events the forms of the stage do not make, and those that stand open here. -/
def evLater : Axiomatic.Ev → Bool
  | .recv .. | .tick .. | .touch .. | .endCtx .. | .ask .. | .send .. | .crash | .writeBack .. | .flushDev .. | .alloc
      ..
  | .access .. | .grant .. | .share .. | .noise .. | .spec .. => false
  | _ => true

/-- **Kinds of events that occur in an execution of an accepted text on B.** -/
theorem evs_seen (e : Axiomatic.Ev) (hl : evLater e = false) : EvSeen e := by
  have ha := Prog.asker_ok.accepts
  obtain ⟨h, es, u, hr, hd, h1, h2, ⟨q, h3⟩, c, m, ch, b, a, h4⟩ := asker_speaks
  obtain ⟨g, gr, gc, gt, gd, gg⟩ := accepted_rough ha
  have hi : (stage.decl Prog.asker.text).outside 0 = false := Prog.asker_ok.1.home_inside
  have ho : (stage.decl Prog.asker.text).outside 1 = true := names_party _ Nat.one_pos
  have one : ∀ {o : Option CEv} {r : Step} {t : CSys},
      stage.step Prog.asker.text g (stage.init Prog.asker.text) o t → CEv.emit o = [r] →
      Declared Prog.asker.text (AB.readStep (stage.start Prog.asker.text) [] r) →
      (AB.readStep (stage.start Prog.asker.text) [] r).ctorIdx = e.ctorIdx → EvSeen e := fun {o r t} H ho hq he => by
    have hl : AB.readRun (stage.start Prog.asker.text) [] (emitted CEv.emit [o]) =
        [AB.readStep (stage.start Prog.asker.text) [] r] := by
      rw [show emitted CEv.emit [o] = CEv.emit o ++ [] from rfl, ho]; rfl
    refine ⟨_, g, ha, gr, _, 0, _, run_execB ha gr gd (.cons _ H (.refl _)) ?_, ?_, he⟩
    · rw [hl]; exact List.forall_mem_singleton.mpr hq
    · show (AB.readRun _ _ _)[0]? = _
      rw [hl]; rfl
  have two : ∀ {r : Step} {t : CSys}, ReachesBy (stage.step Prog.asker.text g) (stage.init Prog.asker.text)
      [some (.env pageAlloc), some (.env r)] t → (∀ s evs, Declared Prog.asker.text (AB.readStep s evs r) ∧
      (AB.readStep s evs r).ctorIdx = e.ctorIdx) → EvSeen e := fun H hq =>
    ⟨_, g, ha, gr, _, 1, _, run_execB ha gr gd H (List.forall_mem_cons.mpr
      ⟨fun _ => ⟨rfl, rfl⟩, List.forall_mem_singleton.mpr (hq _ _).1⟩), rfl, (hq _ _).2⟩
  obtain ⟨es', w, sh, v, d, cell, x, rd, u', h5, -, -, h6⟩ := ending_run ha hr
  have hall : ∀ r ∈ CEv.emit (some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)),
      (∀ s evs, (AB.readStep s evs r).ctorIdx = e.ctorIdx) → EvSeen e := fun r hm he =>
    asked_seenB ha hr hd h5 h6 (List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), hm⟩) he
  cases e with
  | ask => exact asked_seenB ha hr hd h1 h2 h3 fun _ _ => rfl
  | send => exact asked_seenB ha hr hd h1 h2 h4 fun _ _ => rfl
  | endCtx => exact hall _ (.head _) fun _ _ => rfl
  | tick => exact hall _ (.tail _ (.head _)) fun _ _ => rfl
  | touch => exact hall _ (.tail _ (.tail _ (.head _))) fun _ _ => rfl
  | recv =>
    exact asked_seenB (es := [some (.env (.recv 0 ⟨0, (stage.decl Prog.asker.text).qlabel 0, 0⟩))]) ha hr hd
      (.cons _ (.env ⟨rfl, rfl, Nat.two_pow_pos 64, fun h => absurd (Prog.asker.headed.random 0) h⟩
        ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) (.refl _))
      (fun o ho => .inr ⟨_, _, List.mem_singleton.mp ho⟩) (.head _) fun _ _ => rfl
  | crash =>
    exact one (.env (r := .crash) (.inl gc) ⟨fun _ _ => .inr rfl, fun h => absurd rfl h.1⟩) rfl trivial rfl
  | writeBack =>
    exact one (.env (r := .writeBack 0) (.inl gc) ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) rfl trivial rfl
  | flushDev =>
    exact one (.env (r := .flushDev 1 0 0) ho ⟨fun h => h.elim nofun nofun, fun _ => rfl⟩) rfl trivial rfl
  | noise => exact one (.noise (cell := 0) (w := 0) (.inl (gt 0))) rfl trivial rfl
  | spec =>
    exact one (.spec (c := 0) (fun hf => absurd (hf 0 rfl hi) Bool.false_ne_true) hi rfl rfl rfl (Nat.zero_le _)
      (.inl .stop)) rfl trivial rfl
  | alloc =>
    obtain ⟨_, k, -⟩ := party_steps gd gg gr.2.2.2.2.2.2
    exact one k rfl (fun _ => ⟨rfl, rfl⟩) rfl
  | access =>
    obtain ⟨_, k⟩ := party_does gd gg gr.2.2.2.2.2.2 (.head _)
    exact two k fun _ _ => ⟨fun _ => Nat.two_pow_pos 64, rfl⟩
  | grant =>
    obtain ⟨_, k⟩ := party_does gd gg gr.2.2.2.2.2.2 (.tail _ (.head _))
    exact two k fun _ _ => ⟨fun _ => rfl, rfl⟩
  | share =>
    obtain ⟨_, k⟩ := party_does gd gg gr.2.2.2.2.2.2 (.tail _ (.tail _ (.head _)))
    exact two k fun _ _ => ⟨fun _ => rfl, rfl⟩
  | _ => cases hl

end Gabbro.Core.Lang.M0a
