module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Both
public import Core.Lang.M0a.Proofs.Image.OnA.Back

/-
  A small accepted text that writes: its run on machine A up to its store, and what that run is on machine B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal OnS
open Gabbro.Core.Axiomatic (Code.ScOnly Code.ClockFree Execution.NoOutsideWrites Execution.ofList)

/-- Takes an array of one word, writes it, reads it back, divides, gives it back and sends. -/
def Prog.storer : Prog :=
  ⟨[(['d'], 512)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .alloc ['a'] true (.lit 1) .ret <| .store ['a'] (.lit 0) (.lit 1) <| .letLoad ['x'] false ['a'] (.lit 0) <|
    .letNum ['y'] false none (.bin .div (.var ['x']) (.lit 1)) <| .free ['a'] <| .send ['c'] (.var ['y']) .done, []⟩

theorem Prog.storer_ok : Prog.storer.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- The lines of the program up to its store. -/
theorem storer_story : ∃ b n R B L a i v k, Story (.first Prog.storer.code) [some (.room b n)]
    ⟨R, B, L, .atom (.store a i v) k, [], false⟩ := by
  refine ⟨ownWord, 1, _, _, _, _, _, _, _, .step (.step (.step (.step (.deed (l := []) (.step (.step .nil .set) .set)
    (.room (b := ownWord) ?_ ?_ ?_)) .set) (.skip ?_)) .set) .set⟩
  · exact Nat.one_ne_zero
  · exact fun _ h => absurd h List.not_mem_nil
  · exact ⟨Nat.le_refl _, rfl, Nat.le_of_ble_eq_true rfl⟩
  · exact rfl

/-- On hardware that does not crash a run has no crash. -/
theorem steady_run {code : Code} {decl : Decl} {hw : Hw} (hc : hw.crashes = false) (hs : hw.stableHw = true)
    {u v : CSys} {es : List (Option CEv)} (h : ReachesBy (CStep code decl hw) u es v) :
    ∀ o ∈ es, o ≠ some (.env .crash) ∧ o ≠ some (.env .crashWarm) := by
  induction h with
  | refl => exact fun _ h => absurd h List.not_mem_nil
  | cons e h1 _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | ho
    swap
    · exact ih o ho
    have no : ¬ (hw.crashes = true ∨ hw.stableHw = false) := fun h => by
      rcases h with h | h
      · exact Bool.noConfusion (hc.symm.trans h)
      · exact Bool.noConfusion (hs.symm.trans h)
    constructor <;> rintro rfl <;> cases h1 with
      | env h2 => first | exact no h2 | exact no h2.1

/-- A run without strange steps and without crashes is one by the steps of the text and by answers. -/
theorem asked_of {es : List (Option CEv)} (h : ∀ o ∈ es, isAlien o = false)
    (h' : ∀ o ∈ es, o ≠ some (.env .crash) ∧ o ≠ some (.env .crashWarm)) : ∀ o ∈ es, Lang.M0a.CEv.Asked o := by
  intro o ho
  have h1 := h o ho
  have h2 := h' o ho
  unfold isAlien at h1
  split at h1
  · exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact absurd rfl h2.1
  · exact absurd rfl h2.2
  · cases h1

/-- On calm hardware the program comes to its store by its own steps. -/
theorem storer_comes {h : Hw} (hs : Selected Prog.storer.text h) (H : CalmHw h) :
    ∃ es w v d cell x rd u cap ev e,
      ReachesBy (CStep (elaborateText Prog.storer.text) (Decl.ofText Prog.storer.text) h) 
        (codeInit (elaborateText Prog.storer.text) (domainsOfText Prog.storer.text) none) es w ∧
      CStep (elaborateText Prog.storer.text) (Decl.ofText Prog.storer.text) h w
        (some (.act 0 (some (.access 0 cap ev none e)) v d cell x rd)) u ∧
      ev.kind = .write ∧ ev.ctx = 0 ∧ (∀ o ∈ es, Lang.M0a.CEv.Asked o) ∧ w.ref.ended 0 = false := by
  have hp := Prog.storer_ok
  obtain ⟨b, n, R, B, L, a, i, v, k, st⟩ := storer_story
  have hk := hp.calm hs
  have short : ∀ l₁, l₁ <+: [some (Deed.room b n)] → exs l₁ = [] ∨ exs l₁ = [.room n true] := fun l₁ h => by
    rcases List.prefix_cons_iff.mp h with rfl | ⟨t, rfl, h'⟩
    · exact .inl rfl
    · rw [List.prefix_nil.mp h']
      exact .inr rfl
  obtain ⟨es, w, h1, h2, h3, -⟩ := story_onA hk Prog.Ok.names H.page rfl (prog_lies hp)
    (start_stands (w := fun _ => 0) (dom := domainsOfText Prog.storer.text) hp.meek.main (prog_lies hp)) st
    (fun h => by rcases List.mem_singleton.mp h with h; cases h)
    (fun l₁ _ _ q h _ _ => by rcases short l₁ h with h | h <;> rw [h] <;> exact List.not_mem_nil)
    (fun l₁ _ _ q h _ _ => by rcases short l₁ h with h | h <;> rw [h] <;> exact List.not_mem_nil)
  have ho := h3.on rfl
  have hi := ho.lies.atom.1
  have h0 : w.ref.started 0 = true := by rw [ho.carries.world.started]; rfl
  have he := ho.carries.ended
  have hx := CStep.act (decl := Decl.ofText Prog.storer.text) (hw := h) (fun hf => by
    have := hf 0 h0 hk.main
    rw [he] at this
    cases this) hk.main h0 he hi (.store ..)
  exact ⟨es, w, _, _, _, _, _, _, _, _, _, h1, hx, rfl, rfl,
    asked_of h2.sound (steady_run H.crashes H.stable h1), he⟩

/-- **On calm hardware the program comes to its store by its own steps**, in the terms of the goal. -/
theorem storer_stores {h : Hw} (hr : stage.rowsHold Prog.storer.text h) (H : CalmHw h) :
    ∃ es w v d cell x rd u cap ev e,
      ReachesBy (stage.step Prog.storer.text h) (stage.init Prog.storer.text) es w ∧
      stage.step Prog.storer.text h w
        (some (.act 0 (some (.access 0 cap ev none e)) v d cell x rd)) u ∧
      ev.kind = .write ∧ ev.ctx = 0 ∧ (∀ o ∈ es, Lang.M0a.CEv.Asked o) ∧ w.ref.ended 0 = false := by
  obtain ⟨p, -, ht, hs, hc, -⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) Prog.storer_ok.accepts hr
  rw [ht] at hs
  have hn : durableOfText Prog.storer.text = none := Prog.storer_ok.headed.durable
  rw [CodeModel.init, CodeModel.step, hc, hn]
  exact storer_comes hs H

/-- The code of a text has no atomic access, no fence and no clock. -/
theorem form_plain {i : Instr} (h : TeamForm i) : Axiomatic.Instr.scOnly i = true ∧ ∀ r, i ≠ .clock r := by
  have h1 : ∀ r, i ≠ .clock r := fun r h' => by subst h'; exact h
  refine ⟨?_, h1⟩
  cases i <;> first
    | exact rfl
    | exact False.elim h
    | (obtain ⟨rfl, -⟩ := h; exact rfl)

/-- In such a run nobody but the contexts of the text writes. -/
theorem asked_writes {p : String} {h : Hw} (ha : stage.accepts p) {es : List (Option CEv)} {u : CSys}
    (H : ReachesBy (stage.step p h) (stage.init p) es u) (hq : ∀ o ∈ es, Lang.M0a.CEv.Asked o) :
    Axiomatic.Execution.NoOutsideWrites (Execution.ofList (AB.readRun (stage.start p) [] (emitted CEv.emit es))
      (stage.initDom p) (durableOfText p)) (stage.decl p).outside := by
  intro i hh e a d he _
  rcases Axiomatic.readRun_all (P := fun e => (∃ c m, e = .recv c m) ∨ (stage.decl p).outside e.ctx = false ∧
      ∀ l v, e ≠ .fault l v) _ _ _ (fun _ h => absurd h List.not_mem_nil) (asked_inside (fun pc ins hi =>
        (model_instr stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hi).threaded) H hq) _ (List.mem_of_getElem? he) with
    ⟨_, _, h⟩ | ⟨h, -⟩
  · cases h
  · exact h

/-- **A context of an accepted text without locks, fences and clocks writes on B where no outside party does.** -/
theorem open_writeB : ∃ p h x, stage.accepts p ∧ stage.rowsHold p h ∧ Code.ScOnly (stage.code p) ∧
    Code.ClockFree (stage.code p) ∧ stage.execsB p h x ∧ x.NoOutsideWrites (stage.decl p).outside ∧
    ∃ i hh e a d, x.event i = some (.access hh e a d) ∧ e.kind.writes = true ∧
      (stage.decl p).outside e.ctx = false := by
  have ha := Prog.storer_ok.accepts
  obtain ⟨h, hr, H⟩ := accepted_calm ha
  obtain ⟨es, w, v, d, cell, x, rd, u, cap, ev, e, h1, h2, h3, h4, h5, -⟩ := storer_stores hr H
  have h6 := reachesBy_append h1 (.cons _ h2 (.refl _))
  have h7 : ∀ o ∈ es ++ [some (.act 0 (some (.access 0 cap ev none e)) v d cell x rd)], Lang.M0a.CEv.Asked o :=
    fun o ho => by
      rcases List.mem_append.mp ho with ho | ho
      · exact h5 o ho
      · rw [List.mem_singleton.mp ho]
        exact .inl ⟨_, _, _, _, _, _, _, rfl⟩
  refine ⟨_, h, _, ha, hr, ?_, ?_, asked_execB ha hr H.dma h6 h7, asked_writes ha h6 h7,
    (emitted CEv.emit es).length, ?_⟩
  · exact fun pc i hi => (form_plain (model_instr stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hi)).1
  · exact fun pc r hi => (form_plain (model_instr stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) ha hi)).2 r rfl
  · obtain ⟨tl, h8⟩ : ∃ tl, emitted CEv.emit (es ++ [some (.act 0 (some (.access 0 cap ev none e)) v d cell x rd)]) =
        emitted CEv.emit es ++ .access 0 cap ev none e :: tl :=
      ⟨_, List.flatMap_append.trans (congrArg _ (List.append_nil _))⟩
    have h9 := AB.readRun_get (stage.start Prog.storer.text) (emitted CEv.emit es ++ .access 0 cap ev none e :: tl)
      (emitted CEv.emit es).length (by rw [List.length_append]; exact Nat.lt_add_of_pos_right (Nat.succ_pos _))
    rw [List.getElem_append_right (Nat.le_refl _)] at h9
    simp only [Nat.sub_self, List.getElem_cons_zero] at h9
    rw [h8]
    exact ⟨_, _, _, _, h9, congrArg AccessKind.writes h3, (congrArg _ h4).trans Prog.storer_ok.home_inside⟩

end Gabbro.Core.Lang.M0a
