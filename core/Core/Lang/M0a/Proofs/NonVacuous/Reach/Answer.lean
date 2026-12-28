module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Store

/-
  A run of A of an accepted text with an answer that was asked for (`open_answered`): the program sends, asks, and is
  answered while it looks.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal OnS

/-- The lines of the program up to its first look for the answer. -/
theorem asker_story : ∃ c v q R B L m p k K, Story (.first Prog.asker.code) [some (.send c v), some (.ask q)]
    ⟨R, B, L, .atom (.take m p) k, K, false⟩ ∧ R.num p = q ∧ q < 2 := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, .step (.step (.step (.step (.deed (l := [_]) (.deed (l := [])
    (.step (.step .nil .set) .set) (.send ?_)) .ask) .set) .set) .set) (.again ?_), ?_, ?_⟩
  · exact rfl
  · exact Nat.one_ne_zero
  · exact rfl
  · exact Nat.le_of_ble_eq_true rfl

/-- A question counted without a crash was asked. -/
theorem asked_index {q : Nat} : ∀ {r : Ref.Run}, 0 < r.foldl (askStep q) 0 → Step.ask 0 q ∈ r := by
  have go : ∀ (r : Ref.Run) n, Step.ask 0 q ∉ r → r.foldl (askStep q) n ≤ n := by
    intro r
    induction r with
    | nil => exact fun _ _ => Nat.le_refl _
    | cons x r ih =>
      intro n h
      refine Nat.le_trans (ih _ fun h' => h (.tail _ h')) ?_
      unfold askStep
      split
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · split
        · next h' => obtain ⟨rfl, rfl⟩ := h'; exact absurd (.head _) h
        · exact Nat.le_refl _
      · exact Nat.le_refl _
  intro r h
  exact Classical.byContradiction fun h' => absurd (go r 0 h') (Nat.not_le_of_lt h)

/-- A run that shows no answer has none. -/
theorem no_answer {r : Ref.Run} {l : List (Option OnS.Deed)} (h : Says r l) (hl : ∀ d ∈ l, ∀ q w, d ≠ some (.look q w))
    (c : Ctx) (m : Msg) : Step.recv c m ∉ r := by
  intro hm
  have h1 : (c, false, 0, m.qid, m.payload, []) ∈ aExchangesAll r := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
  rw [h.ex] at h1
  obtain ⟨d, h2, h3⟩ := List.mem_filterMap.mp h1
  rcases d with _ | d
  · cases h3
  · cases d <;> first | cases h3 | exact hl _ h2 _ _ rfl

/-- A run that shows no crash has none. -/
theorem no_crash_of {r : Ref.Run} {l : List (Option OnS.Deed)} (h : Says r l)
    (hl : ∀ d ∈ l, Deed.shown d ≠ some crashExchange) : Step.crash ∉ r ∧ Step.crashWarm ∉ r := by
  constructor <;>
    (intro hm
     have h1 : crashExchange ∈ aExchangesAll r := List.mem_filterMap.mpr ⟨_, hm, rfl⟩
     rw [h.ex] at h1
     obtain ⟨d, h2, h3⟩ := List.mem_filterMap.mp h1
     exact hl d h2 h3)

/-- The program comes to its look by steps of its own, with the question asked and no answer. -/
theorem asker_looks {h : Hw} (hs : Selected Prog.asker.text h) (H : CalmHw h) :
    ∃ es w m r q, ReachesBy (CStep (elaborateText Prog.asker.text) (Decl.ofText Prog.asker.text) h)
        (codeInit (elaborateText Prog.asker.text) (domainsOfText Prog.asker.text) none) es w ∧
      (∀ o ∈ es, Lang.M0a.CEv.Asked o) ∧ (∀ c m, Step.recv c m ∉ emitted CEv.emit es) ∧
      Step.crash ∉ emitted CEv.emit es ∧ Step.crashWarm ∉ emitted CEv.emit es ∧
      Step.ask 0 q ∈ emitted CEv.emit es ∧
      (elaborateText Prog.asker.text).instr (w.ctl 0).pc = some (.take m r) ∧ (w.ctl 0).reg r = q ∧
      w.ref.started 0 = true ∧ w.ref.ended 0 = false ∧
      ∃ c m ch b a, Step.send c m ch b a ∈ emitted CEv.emit es := by
  have hp := Prog.asker_ok
  obtain ⟨c, v, q, R, B, L, m, r, k, K, st, hq, hq2⟩ := asker_story
  have hk := hp.calm hs
  have mem : ∀ d ∈ [some (OnS.Deed.send c v), some (.ask q)], d = some (.send c v) ∨ d = some (.ask q) := fun d hd =>
    (List.mem_cons.mp hd).imp id List.mem_singleton.mp
  obtain ⟨es, w, h1, h2, h3, -⟩ := story_onA hk Prog.Ok.names H.page rfl (prog_lies hp)
    (start_stands (w := fun _ => 0) (dom := domainsOfText Prog.asker.text) hp.meek.main (prog_lies hp)) st
    (fun h => by rcases mem _ h with h | h <;> cases h)
    (fun l₁ u v q _ hu hs => (hu.look hp hs).1) fun l₁ u v q _ hu hs => hu.first hp hs
  have ho := h3.on rfl
  obtain ⟨hi, hw, -⟩ := ho.lies.atom
  have hc := no_crash_of h2.shows fun d hd he => by
    rcases mem _ hd with rfl | rfl <;> cases he
  refine ⟨es, w, _, _, q, h1, asked_of h2.sound (steady_run H.crashes H.stable h1),
    no_answer h2.shows fun d hd q w he => ?_, hc.1, hc.2, asked_index (q := q) ?_, hi, ?_,
    by rw [ho.carries.world.started]; rfl, ho.carries.ended, ?_⟩
  · rcases mem _ hd with rfl | rfl <;> cases he
  · rw [h2.shows.asks]
    show 0 < askNum q (askNum q 0 (some (.send c v))) (some (.ask q))
    exact Nat.lt_of_lt_of_eq Nat.zero_lt_one (if_pos rfl).symm
  · rw [ho.carries.num r (hw r (List.mem_append_right _ (.head _)))]
    exact hq
  · have h1 : ((0, true, c, c, v, []) : Nat × Bool × Nat × Nat × Nat × List Nat) ∈ aExchangesAll (emitted CEv.emit es)
      := by
      rw [h2.shows.ex]
      exact .head _
    obtain ⟨x, h4, h5⟩ := List.mem_filterMap.mp h1
    cases x with
    | send c' m ch b a => exact ⟨c', m, ch, b, a, h4⟩
    | preempt => dsimp only at h5; split at h5 <;> cases h5
    | _ => cases h5

/-- An answer after a run that has none. -/
theorem only_last {es es₁ es₂ : List (Option CEv)} {a b : Option CEv} (h : es ++ [a] = es₁ ++ b :: es₂) (hb : b ∉ es) :
    es₁ = es ∧ b = a ∧ es₂ = [] := by
  rcases List.eq_nil_or_concat es₂ with rfl | ⟨L, x, rfl⟩
  · obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    exact ⟨h1.symm, (List.cons.inj h2).1.symm, rfl⟩
  · have h1 : es ++ [a] = (es₁ ++ b :: L) ++ [x] := by rw [h, List.append_assoc, List.concat_eq_append]; rfl
    exact absurd (by rw [(List.append_inj' h1 rfl).1]; exact List.mem_append_right _ (.head _)) hb

/-- **An accepted text is answered what it asked.** -/
theorem open_answered : ∃ p h es u, stage.accepts p ∧ stage.rowsHold p h ∧ h.cpuFaults = false ∧
    ReachesBy (stage.step p h) (stage.init p) es u ∧ stage.AnswersAsked p h (stage.init p) es u ∧
    (∃ (i : Nat) (c : Ctx) (m : Msg), (emitted CEv.emit es)[i]? = some (Step.recv c m)) ∧
    (∀ c d cap a shp, (stage.decl p).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) ∧
    (∀ c d cap shp, (stage.decl p).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) := by
  have hp := Prog.asker_ok
  obtain ⟨h, hr, H⟩ := accepted_calm hp.accepts
  obtain ⟨p, -, ht, hs, hc, -⟩ := starts_init stage (fun _ => rfl) (fun _ => ⟨rfl, rfl⟩) hp.accepts hr
  rw [ht] at hs
  obtain ⟨es, w, m, r, q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := asker_looks hs H
  have hn : durableOfText Prog.asker.text = none := hp.headed.durable
  obtain ⟨a, ha⟩ : ∃ a : Msg, a = ⟨q, (Decl.ofText Prog.asker.text).qlabel q, 0⟩ := ⟨_, rfl⟩
  have hq : a.qid = q := by rw [ha]
  have hx := CStep.env (code := elaborateText Prog.asker.text) (decl := Decl.ofText Prog.asker.text) (hw := h) (u := w)
    (r := .recv 0 a) (ctl' := w.ctl)
    ⟨h9, by rw [ha], by rw [ha]; exact Nat.two_pow_pos 64, fun h' => absurd (hp.headed.random _) h'⟩
    ⟨fun h => by (rcases h with h | h <;> cases h), fun _ => rfl⟩
  have hall : ∀ o ∈ es ++ [some (.env (.recv 0 a))], Lang.M0a.CEv.Asked o :=
    fun o ho => (List.mem_append.mp ho).elim (h2 o) fun h => .inr ⟨_, _, List.mem_singleton.mp h⟩
  have hrun := reachesBy_append h1 (.cons _ hx (.refl _))
  have hin := asked_inside (fun pc ins hi => ((hp.rig hs).ok.form hi).threaded) hrun hall
  refine ⟨Prog.asker.text, h, es ++ [some (.env (.recv 0 a))], ⟨(Step.recv 0 a).apply w.ref, w.ctl, w.uarch,
    w.timeline⟩, hp.accepts, hr, H.cpuFaults, ?_, ?_, ?_, fun c d cap a shp ho hm => ?_,
    fun c d cap shp ho hm => ?_⟩
  · unfold CodeModel.init CodeModel.step
    rw [hc, hn]
    exact hrun
  · unfold CodeModel.AnswersAsked CodeModel.init CodeModel.step
    rw [hc, hn]
    intro es₁ c m' es₂ he
    obtain ⟨rfl, h11, rfl⟩ := only_last he fun hm => h3 c m' (List.mem_flatMap.mpr ⟨_, hm, .head _⟩)
    cases h11
    obtain ⟨j, hj⟩ := List.getElem?_of_mem h6
    refine ⟨j, by rw [hq]; exact hj, fun k st _ hk => ?_, w, _, _, h1, .cons _ hx (.refl _), h7, rfl,
      by rw [hq]; exact h8, h10⟩
    have hk := List.mem_of_getElem? hk
    exact ⟨fun h => h4 (h ▸ hk), fun h => h5 (h ▸ hk), fun m' h => absurd (h ▸ hk) (h3 0 m')⟩
  · have : Step.recv 0 a ∈ emitted CEv.emit
        (es ++ [some (.env (.recv 0 a))]) :=
      List.mem_flatMap.mpr ⟨_, List.mem_append_right _ (.head _), .head _⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem this
    exact ⟨i, _, _, hi⟩
  · rcases hin _ hm (stage.start Prog.asker.text) [] with ⟨_, _, h⟩ | ⟨h, -⟩
    · cases h
    · exact Bool.noConfusion (h.symm.trans ho)
  · rcases hin _ hm (stage.start Prog.asker.text) [] with ⟨_, _, h⟩ | ⟨h, -⟩
    · cases h
    · exact Bool.noConfusion (h.symm.trans ho)

end Gabbro.Core.Lang.M0a
