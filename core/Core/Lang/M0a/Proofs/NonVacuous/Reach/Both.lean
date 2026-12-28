module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Rest
public import Core.Trusted.Proofs.AB.Several.Goal
public import Core.Lang.M0a.Proofs.Crew.Beside
public import Core.Lang.M0a.Proofs.Live.OnA
public import Core.Lang.M0a.Proofs.Live.Crew.Ends

/-
  Runs of accepted texts on both machines: a run of A by the text's own steps and by answers, read event by event, is
  one the goal speaks of on B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic
open Gabbro.Core

/-- A step of a context of the program or an answer. -/
def CEv.Asked (o : Option CEv) : Prop :=
  (∃ c r v d cell w rd, o = some (.act c r v d cell w rd)) ∨ ∃ c m, o = some (.env (.recv c m))

/-- What an outside party does in such a run is nothing: only an answer may name one. -/
theorem asked_inside {code : Code} {decl : Decl} {hw : Hw} (hc : ∀ pc ins, code.instr pc = some ins → ins.Threaded)
    {u u' : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es u') : (∀ o ∈ es, CEv.Asked o) →
      ∀ st ∈ emitted CEv.emit es, ∀ s evs,
        (∃ c m, AB.readStep s evs st = .recv c m) ∨ decl.outside (AB.readStep s evs st).ctx = false ∧
          ∀ l v, AB.readStep s evs st ≠ .fault l v := by
  induction h with
  | refl => exact fun _ _ h => by cases h
  | cons e h1 _ ih =>
    intro h2 st hst s evs
    rcases List.mem_append.mp (show st ∈ CEv.emit e ++ emitted CEv.emit _ from hst) with h3 | h3
    swap
    · exact ih (fun o ho => h2 o (List.mem_cons_of_mem _ ho)) st h3 s evs
    rcases h2 _ List.mem_cons_self with ⟨c, r, v, d, cell, w, rd, rfl⟩ | ⟨c, m, rfl⟩
    · cases h1 with
      | act _ ho _ _ hi hx =>
        refine .inr ?_
        rcases List.mem_append.mp (show st ∈ r.toList ++ _ from h3) with h4 | h4
        · cases r with
          | none => cases h4
          | some r =>
            cases List.mem_singleton.mp h4
            obtain ⟨h5, h6, h7⟩ := hx.own (hc _ _ hi) s evs
            exact ⟨h5 ▸ ho, fun l v h8 => by rw [h8] at h6; cases h6⟩
        · rcases List.mem_cons.mp h4 with rfl | h4
          · exact ⟨ho, nofun⟩
          · cases List.mem_singleton.mp h4
            exact ⟨ho, nofun⟩
    · cases List.mem_singleton.mp h3
      exact .inl ⟨_, _, rfl⟩

/-- What a run by the steps of the text and answers reads as on B, and what stands in it. -/
theorem asked_reads {p : Prog} {h : Hw} (hp : p.Ok) (hs : Selected p.text h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {u : CSys}
    (H : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (codeInit (elaborateText p.text) (domainsOfText p.text) none) es u) (hq : ∀ o ∈ es, CEv.Asked o) :
    let x := Execution.ofList (AB.readRun (State.empty (domainsOfText p.text) none) [] (emitted CEv.emit es))
      (domainsOfText p.text) none
    ExecutionOf (elaborateText p.text) h (Decl.ofText p.text).outside (Decl.ofText p.text).device
        (Decl.ofText p.text).clearance (domainsOfText p.text) x ∧
      (∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p.text m.qid ∧ m.payload < 2 ^ 64) ∧
      ∀ i e, x.event i = some e → (∃ c m, e = .recv c m) ∨
        (Decl.ofText p.text).outside e.ctx = false ∧ ∀ l v, e ≠ .fault l v := by
  have hT : ∀ pc ins, (elaborateText p.text).instr pc = some ins → ins.Threaded := fun pc ins hi =>
    ((hp.rig hs).ok.form hi).threaded
  have h0 := hp.init h
  rw [hp.headed.durable] at h0
  have hacts : ∀ o ∈ es, CEv.Acts o := fun o ho => by
    rcases hq o ho with ⟨c, r, v, d, cell, w, rd, rfl⟩ | ⟨c, m, rfl⟩ <;> trivial
  obtain ⟨h1, -⟩ := serialised_of_run hT H hacts
    (h0.guarantees hp hs H).2.1 hd hp.headed.random
  exact ⟨h1, fun i c m he => readRun_all (P := fun e => ∀ c m, e = .recv c m → m.label = labelOfText p.text m.qid ∧
      m.payload < 2 ^ 64) _ _ _ (fun _ h => absurd h List.not_mem_nil)
      (fun st hst s evs c m h => have h5 := acts_heed hT hp.headed.random H hacts st hst s evs c m h; ⟨h5.1, h5.2.1⟩) _
      (List.mem_of_getElem? he) c m rfl, fun i e he =>
    readRun_all (P := fun e => (∃ c m, e = .recv c m) ∨ (Decl.ofText p.text).outside e.ctx = false ∧
        ∀ l v, e ≠ .fault l v)
      _ _ _ (fun _ h => absurd h List.not_mem_nil) (asked_inside hT H hq) e (List.mem_of_getElem? he)⟩

/-- An execution of a text's code in which nothing comes from outside but answers is one of the goal's. -/
theorem quiet_execB (M : CodeModel) {p : String} {h : Hw} {x : Execution} (hr : ∀ q, (M.decl p).random q = [])
    (h1 : ExecutionOf (M.code p) h (M.decl p).outside (M.decl p).device (M.decl p).clearance (M.initDom p) x)
    (hn : x.durRegion = durableOfText p)
    (h2 : ∀ i c m, x.event i = some (.recv c m) → m.label = labelOfText p m.qid ∧ m.payload < 2 ^ 64)
    (h3 : ∀ i e, x.event i = some e → (∃ c m, e = .recv c m) ∨
      (M.decl p).outside e.ctx = false ∧ ∀ l v, e ≠ .fault l v) :
    M.execsB p h x := by
  have own : ∀ {i e}, x.event i = some e → (∀ c m, e ≠ .recv c m) → (M.decl p).outside e.ctx = true → False :=
    fun he hne ho => by
      rcases h3 _ _ he with ⟨c, m, h5⟩ | ⟨h5, _⟩
      · exact hne c m h5
      · cases h5.symm.trans ho
  refine ⟨h1, hn, h2, fun _ i c m _ hx => absurd (hr _) hx, fun i hh e a d he ho => (own he nofun ho).elim,
    fun i l v he => ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ he ho => (own he nofun ho).elim,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ he ho => (own he nofun ho).elim,
    fun _ _ _ _ _ _ he ho => (own he nofun ho).elim, fun _ _ _ _ _ he ho => (own he nofun ho).elim⟩
  rcases h3 _ _ he with ⟨c, m, h5⟩ | ⟨_, h5⟩
  · cases h5
  · exact (h5 l v rfl).elim

/-- A run of A of an accepted text by its own steps and answers is, read as events, an execution of B. -/
theorem asked_execB_of (M : CodeModel) (hM : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none)
    {p : String} {h : Hw} (ha : M.accepts p) (hr : M.rowsHold p h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {u : CSys} (H : ReachesBy (M.step p h) (M.init p) es u) (hq : ∀ o ∈ es, CEv.Asked o) :
    M.execsB p h (Execution.ofList (AB.readRun (M.start p) [] (emitted CEv.emit es)) (M.initDom p)
      (durableOfText p)) := by
  obtain ⟨p, hp, rfl, hs, hc, hn⟩ := model_text M hM he ha hr
  rw [CodeModel.init, CodeModel.step, hc, hn] at H
  rw [CodeModel.start, hn]
  obtain ⟨h1, h2, h3⟩ := asked_reads hp hs hd H hq
  rw [← hc] at h1
  exact quiet_execB M hp.headed.random h1 hn.symm h2 h3

/-- **The runs of A the goal speaks of are executions of B it speaks of.** -/
theorem asked_execB {p : String} {h : Hw} (ha : stage.accepts p) (hr : stage.rowsHold p h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {u : CSys} (H : ReachesBy (stage.step p h) (stage.init p) es u)
    (hq : ∀ o ∈ es, CEv.Asked o) :
    stage.execsB p h (Execution.ofList (AB.readRun (stage.start p) [] (emitted CEv.emit es)) (stage.initDom p)
      (durableOfText p)) :=
  asked_execB_of stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hr hd H hq

/-- **Every accepted text has a run by its own steps in which its first context comes to its end.** -/
theorem ending_run {p : String} {h : Hw} (ha : stage.accepts p) (hr : stage.rowsHold p h) :
    ∃ es w sh v d cell x rd u, ReachesBy (stage.step p h) (stage.init p)
        (es ++ [some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)]) u ∧
      stage.step p h w (some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)) u ∧
      ReachesBy (stage.step p h) (stage.init p) es w ∧
      ∀ o ∈ es ++ [some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)], CEv.Asked o := by
  obtain ⟨p, hp, rfl, hs, hc, h0⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hr
  have hA := h0.rig hp hs
  obtain ⟨es, w, sh, v, d, cell, x, rd, t, h1, h2, h3⟩ := hA.goesOn (hp.rig hs) (c := 0) rfl rfl
  rw [CodeModel.step, hc]
  refine ⟨es, w, sh, v, d, cell, x, rd, t, reachesBy_append h1 (.cons _ h3 (.refl _)), h3, h1, fun o ho => .inl ?_⟩
  rcases List.mem_append.mp ho with ho | ho
  · obtain ⟨c, r, v, d, cell, w, rd, rfl⟩ := h2 o ho
    exact ⟨_, _, _, _, _, _, _, rfl⟩
  · rw [List.mem_singleton.mp ho]
    exact ⟨_, _, _, _, _, _, _, rfl⟩

/-- **An execution of an accepted text that is one of A and one of B.** -/
theorem open_both : ∃ p h x, stage.accepts p ∧ stage.rowsHold p h ∧ stage.execsA p h x ∧ stage.execsB p h x ∧
    ∃ i e, x.event i = some e := by
  have ha := Prog.asker_ok.1.accepts
  obtain ⟨h, hr, H⟩ := accepted_calm ha
  obtain ⟨es, w, sh, v, d, cell, x, rd, u, h1, -, -, h2⟩ := ending_run ha hr
  refine ⟨_, h, _, ha, hr, ⟨_, _, h1, rfl⟩, asked_execB ha hr H.dma h1 h2, 0, ?_⟩
  have hl : 0 < (AB.readRun (stage.start Prog.asker.text) [] (emitted CEv.emit
      (es ++ [some (.act 0 (some (.endCtx 0 sh)) v d cell x rd)]))).length := by
    rw [AB.readRun_length]
    refine Nat.lt_add_left _ (List.length_pos_of_mem (a := .endCtx 0 sh) ?_)
    exact List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), .head _⟩
  exact ⟨_, List.getElem?_eq_getElem hl⟩

end Gabbro.Core.Lang.M0a
