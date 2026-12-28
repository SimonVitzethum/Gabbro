module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Choices

/-
  Every choice of a transient run on B is one an accepted text sees (`open_choicesB`): a run of A by the text's own
  steps with a transient run at its end is, read as events, an execution of B.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic Gabbro.Core.AB
open Gabbro.Core

theorem read_spec (s : State) (es : List (Option CEv)) (c pc n cell w ds : Nat) (sc : List TChoice) :
    readRun s [] (emitted CEv.emit (es ++ [some (.spec c pc n cell w sc ds)])) =
      readRun s [] (emitted CEv.emit es) ++ [.spec c pc n cell w sc ds] := by
  rw [show emitted CEv.emit (es ++ [some (.spec c pc n cell w sc ds)]) = emitted CEv.emit es ++
    [.spec c pc n cell w sc ds] from List.flatMap_append.trans rfl, AB.readRun_append]
  rfl

/-- A run of A with a transient run at its end is, read as events, an execution of B. -/
theorem spec_reads {code : Code} {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {es : List (Option CEv)} {u : CSys}
    {c pc n cell w ds : Nat} {sc : List TChoice} (hd : hw.dmaCoherent = true)
    (H : ReachesBy (CStep code decl hw) (codeInit code dom none) (es ++ [some (.spec c pc n cell w sc ds)]) u)
    (hg : RunGuarantees decl (State.empty dom none) (emitted CEv.emit (es ++ [some (.spec c pc n cell w sc ds)])) hw) :
    ExecutionOf code hw decl.outside decl.device decl.clearance dom (Execution.ofList
      (readRun (State.empty dom none) [] (emitted CEv.emit es) ++ [.spec c pc n cell w sc ds]) dom none) ∧
      decl.outside c = false := by
  have hR : RunOk decl hw dom none (emitted CEv.emit (es ++ [some (.spec c pc n cell w sc ds)])) :=
    ⟨(reaches_origin H (fun _ h => absurd h List.not_mem_nil)
      (AB.not_mem_restore_of_cryptoHygienic hg.cryptoHygienic)).2, hg, hd⟩
  have h5 := readX_executionOf H (keeps_of_guarantees hg) hd (agree_confined hR) (agree_sharesConfined hR)
  rw [read_spec] at h5
  obtain ⟨v, -, h2⟩ := OnS.reaches_snoc H
  exact ⟨h5, by cases h2; assumption⟩

theorem last_event {L : List Axiomatic.Ev} {a e : Axiomatic.Ev} {i : Nat} (h : (L ++ [a])[i]? = some e) :
    L[i]? = some e ∨ e = a := by
  rcases Nat.lt_or_ge i L.length with h1 | h1
  · rw [List.getElem?_append_left h1] at h; exact .inl h
  · rw [List.getElem?_append_right h1] at h
    exact .inr (List.mem_singleton.mp (List.mem_of_getElem? h))

/-- **A run of an accepted text by its own steps and answers, with a transient run at its end, is an execution of B the
    goal speaks of.** -/
theorem spec_execB {p : Prog} {h : Hw} (hp : p.Ok) (hr : stage.rowsHold p.text h) (hd : h.dmaCoherent = true)
    {es : List (Option CEv)} {u : CSys} {c pc n cell w ds : Nat} {sc : List TChoice}
    (H : ReachesBy (CStep (elaborateText p.text) (Decl.ofText p.text) h)
      (codeInit (elaborateText p.text) (domainsOfText p.text) none) (es ++ [some (.spec c pc n cell w sc ds)]) u)
    (hq : ∀ o ∈ es, Lang.M0a.CEv.Asked o) :
    ∃ L, stage.execsB p.text h (Execution.ofList (L ++ [.spec c pc n cell w sc ds]) (domainsOfText p.text) none) := by
  have hs : Selected p.text h := ⟨hr.1, hr.2.1, hr.2.2.2.2.2.2⟩
  obtain ⟨v, h1, -⟩ := OnS.reaches_snoc H
  obtain ⟨-, h3, h4⟩ := asked_reads hp hs hd h1 hq
  have h0 := hp.init h
  rw [hp.headed.durable] at h0
  obtain ⟨h5, h6⟩ := spec_reads hd H (h0.guarantees hp hs H).2.1
  have hc : stage.code p.text = elaborateText p.text := Prog.Ok.model_code stage (fun _ => ⟨rfl, rfl⟩) hp
  refine ⟨_, quiet_execB stage hp.headed.random (hc ▸ h5) hp.headed.durable.symm (fun i c m he => ?_) fun i e he => ?_⟩
  · rcases last_event he with h | h
    · exact h3 i c m h
    · cases h
  · rcases last_event he with h | rfl
    · exact h4 i e h
    · exact .inr ⟨h6, nofun⟩

/-- **Every choice of a transient run on B is one an accepted text sees.** -/
theorem open_choicesB : ∀ ch : TChoice, ∃ p h, stage.accepts p ∧ stage.rowsHold p h ∧
    ∃ x i c pc n cell w ch' sc ds, stage.execsB p h x ∧ x.event i = some (.spec c pc n cell w sc ds) ∧ ch' ∈ sc ∧
      ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc := by
  intro ch
  obtain ⟨h, es, u, c, pc, n, cell, w, ch', sc, ds, hr, H, h1, hq, h2, h3, h4⟩ := choice_runs ch
  obtain ⟨L, hL⟩ := spec_execB Prog.storer_ok.toOk hr H.dma h1 hq
  exact ⟨_, h, Prog.storer_ok.accepts, hr, _, L.length, c, pc, n, cell, w, ch', sc, ds, hL,
    List.getElem?_concat_length, h2, h3, h4⟩

end Gabbro.Core.Lang.M0a
