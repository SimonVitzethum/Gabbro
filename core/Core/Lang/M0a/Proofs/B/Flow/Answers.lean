module

public import Core.Trusted.Proofs.AB.Several.Kept.Current
public import Core.Lang.M0a.Proofs.A.Shadow.Current
public import Core.Lang.M0a.Proofs.B.Kept
public import Core.Lang.M0a.Proofs.Crew.Beside

/-
  The answer leg of B for a program of several contexts: every effect depends only on answers that are the last their
  question got (`goal_answersB`, `goal_answersBFrom`). A run of A beside the execution keeps what each context found
  since the last start (`Rig.Ok.tells`), and no text looks for an answer it has found.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic Gabbro.Core.Goal

section rig

variable {G : Rig} {code : Code} {decl : Decl} {hw : Hw} {ρ : Nat → Reg} {t : Reg} {W : List Nat} {c : Ctx}
  {u u' : CSys}

/-- The context `c` found an answer to the question `q` since the last start. -/
def Rig.Found (G : Rig) (code : Code) (decl : Decl) (hw : Hw) (c : Ctx) (q : Nat) (u : CSys) : Prop :=
  ∃ w tr see, Crew G.toTeam (· ∈ G.crew) code decl hw w u tr see ∧ q ∈ answered [] (tr c)

variable (hG : G.Ok code decl hw ρ t W)
include hG

theorem Rig.Ok.onA (h : OnA code decl hw G.dom u) : ∃ see, G.Alive code decl hw see u := by
  obtain ⟨R, run, L, h1, h2⟩ := h
  obtain ⟨see, h3⟩ := hG.rooted h1
  obtain ⟨es, h4, -⟩ := h2.by_
  exact (Rig.Alive.run hG h4 h3).1

/-- What a run of A keeps of the answers each context found. -/
theorem Rig.Ok.tells (hq : G.Looks) (c : Ctx) : Recalls code decl hw G.dom c (G.Found code decl hw c) where
  keep q u u' _ h hs := by
    rcases hs with rfl | ⟨o, h1, h2⟩
    · exact h
    obtain ⟨w, tr, see, h3, h4⟩ := h
    obtain ⟨tr', h5, h6⟩ := h3.step hG.ok hG.calm h2 fun h => by rcases h with rfl | rfl <;> exact h1.elim
    refine ⟨w, tr', _, h5, ?_⟩
    rcases h6 with ⟨rfl, _⟩ | ⟨d, _, ev, _, _, _, _, rfl, _⟩
    · exact h4
    · rw [upd]
      split
      · rename_i h7
        rw [h7] at h4
        rw [answered_append]
        exact answered_sub h4
      · exact h4
  tell m z u u' hu hi hs hw' := by
    obtain ⟨r, b, d, cell, y, rd, h1⟩ := hw'
    obtain ⟨see, hA⟩ := hG.onA hu
    obtain ⟨_, i, _, _, _, _, h2, _, _, h3, _⟩ := hA.wrote hG h1
    rw [hi] at h2
    cases h2
    obtain ⟨w, tr, h4, _⟩ := hA.seg
    obtain ⟨tr', h5, h6⟩ := h4.step hG.ok hG.calm h1 (by rintro (h | h) <;> cases h)
    refine ⟨w, tr', _, h5, ?_⟩
    rcases h6 with ⟨_, _, _, h6⟩ | ⟨d', i', ev, _, _, k1, _, rfl, _, _, _, _, _, _, k2, rfl⟩
    · exfalso
      have h7 : (u'.ctl c).pc = (u.ctl c).pc + 1 := by
        generalize u'.ctl c = l at h3
        cases h3
        rfl
      exact Nat.ne_of_lt (Nat.lt_succ_self _) ((h6 c).symm.trans h7)
    · cases k2
      rw [hi] at k1
      cases k1
      have h7 : upd tr c (tr c ++ shown u.ref (u.ctl c) r (.take m z) c) c =
        tr c ++ [.look ((u.ctl c).reg z) ((shownAnswer u.ref c ((u.ctl c).reg z)).map Msg.payload)] := ite_eq_left rfl
      rw [h7, answered_append]
      cases ha : shownAnswer u.ref c ((u.ctl c).reg z) with
      | none => exact absurd ha hs
      | some a => exact List.mem_cons_self
  quiet m z u hu he hi h := by
    obtain ⟨w, tr, see, h1, h2⟩ := h
    have h3 := h1.lined hG.ok hG.calm (c := c) fun hn => by rw [hn] at h2; cases h2
    exact hq.unanswered hG h1 h3.1 he hi h2

end rig

variable {p : Prog} {hw : Hw}

/-- The text of a program in order keeps what it knows of its answers. -/
theorem Prog.Ok.program (hp : p.Ok) (hs : Selected p.text hw) :
    Program (elaborateText p.text) (Decl.ofText p.text) hw (domainsOfText p.text) :=
  ⟨hp.writesFirst, (hp.calm hs).stable, fun c _ => ⟨_, p.rig_dom ▸ (hp.rig hs).tells hp.looks c⟩⟩

/-- The answer leg over the executions of a program in order, from any start. -/
theorem answers_current (hp : p.Ok) (hs : Selected p.text hw) {E : Execution → Prop}
    (hE : ∀ x, E x → ∃ t0, Ran p hw t0 x) :
    AnswersCurrentB E (elaborateText p.text) hw (Decl.ofText p.text).outside :=
  answersCurrent_of (hp.program hs) fun x hx =>
    have ⟨t0, R⟩ := hE x hx
    have ⟨img, ua, W⟩ := R.watch hp hs
    ⟨t0, img, ua, W⟩

section Goal

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (he : ∀ t, M.elaborate t = elaborateText t)
include ha he

/-- Current answers in B, from the canonical start. -/
theorem goal_answersB : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside := by
  intro t h hac hr _ _
  obtain ⟨p, hp, rfl, hs, hc, h1, -⟩ := on_text M ha he hac hr
  rw [hc]
  exact answers_current hp.toOk hs fun x hx => h1 x hx

/-- Current answers in B, from every free start. -/
theorem goal_answersBFrom : ∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
      AnswersCurrentB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside := by
  intro t h hac hr _ _ t0 img ua0 _
  obtain ⟨p, hp, rfl, hs, hc, -, h1⟩ := on_text M ha he hac hr
  rw [hc]
  exact answers_current hp.toOk hs fun x hx => h1 t0 img ua0 x hx

end Goal

end Gabbro.Core.Lang.M0a
