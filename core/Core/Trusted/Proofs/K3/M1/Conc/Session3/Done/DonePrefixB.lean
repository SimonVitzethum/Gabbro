module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneAskJumpB
public import Core.Trusted.Proofs.K3.PG.CtrlRelB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-- Prefixing an unticked owed instruction's tick and touch to a continuation
    from the control with nothing owed. -/
theorem sess_thread_done_prefix_tick {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} {y : Execution} (hL : ∀ e ∈ evList y, SessBEventForm base e)
    {t : TCtl} {p : Pending} (ht : SessBInv base t) (h0 : t.owed = some p)
    (htk : p.ticked = false) {P : List Ev → Prop}
    (hshift : ∀ {tail : List Ev}, P tail →
      P ([Ev.tick 0 (hw.dur p.ins (cellFold p.cell (evList y)) p.view) p.ins.readsArrival,
        Ev.touch 0 p.cell (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)] ++ tail))
    (hcont : ∃ tail, Thread (Execution.ofList
        ((evList y ++ [Ev.tick 0 (hw.dur p.ins (cellFold p.cell (evList y)) p.view)
            p.ins.readsArrival,
          Ev.touch 0 p.cell (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)]) ++ tail)
          (M.initDom txt) none) (M.code txt) hw 0 { t with owed := none }
        (idxList (evList y ++ [Ev.tick 0 (hw.dur p.ins (cellFold p.cell (evList y)) p.view)
            p.ins.readsArrival,
          Ev.touch 0 p.cell (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)]).length
          tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ P tail) :
    ∃ (tu : TCtl) (tail' : List Ev),
      CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
        (M.code txt) hw 0 tu (idxList (evList y).length tail') ∧
      (∀ e ∈ tail', SessYEvForm e) ∧ P tail' := by
  obtain ⟨tail, hcont0, hY, hP⟩ := hcont
  set tickEv : Ev := Ev.tick 0 (hw.dur p.ins (cellFold p.cell (evList y)) p.view)
    p.ins.readsArrival with htickdef
  set touchEv : Ev := Ev.touch 0 p.cell (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)
    with htouchdef
  set p' : Pending := { p with w := cellFold p.cell (evList y) } with hp'def
  set tu : TCtl := { t with owed := some p' } with htudef
  have hList : (evList y ++ [tickEv, touchEv]) ++ tail =
      evList y ++ ([tickEv, touchEv] ++ tail) :=
    List.append_assoc _ _ _
  have hLen : (evList y ++ [tickEv, touchEv]).length = (evList y).length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have huarch1 : (Execution.ofList (evList y ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt ((evList y).length + 1) p.cell =
      cellFold p.cell (evList y) := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := evList y)
      (tail := [tickEv, touchEv] ++ tail) 1 p.cell
    rw [h1']
    exact cellFold_append_single_none rfl
  have hderTouch : Thread (Execution.ofList (evList y ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0
      { tu with owed := some ⟨p.ins, p.view, p.touch, p.cell,
        cellFold p.cell (evList y), true⟩ }
      ((((evList y).length + 1), .touch 0 p.cell (hw.touch
        ((Execution.ofList (evList y ++ ([tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt ((evList y).length + 1) p.cell) p.ins p.touch)) ::
        idxList ((evList y).length + 2) tail) :=
    Thread.touch (t := { tu with owed := some ⟨p.ins, p.view, p.touch, p.cell,
      cellFold p.cell (evList y), true⟩ })
      (p := ⟨p.ins, p.view, p.touch, p.cell, cellFold p.cell (evList y), true⟩)
      rfl rfl hcont0
  have hevEqTouch : ((((evList y).length + 1), .touch 0 p.cell (hw.touch
        ((Execution.ofList (evList y ++ ([tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt ((evList y).length + 1) p.cell) p.ins p.touch)) ::
        idxList ((evList y).length + 2) tail) =
      ((((evList y).length + 1), touchEv) ::
        idxList ((evList y).length + 2) tail) := by
    rw [huarch1, htouchdef]
  rw [hevEqTouch] at hderTouch
  have huarch0 : (Execution.ofList (evList y ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt (evList y).length p.cell =
      cellFold p.cell (evList y) :=
    sess_uarchAt_append_take
  have hderTick : Thread (Execution.ofList (evList y ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0 tu
      ((((evList y).length), tickEv) :: (((evList y).length + 1), touchEv) ::
        idxList ((evList y).length + 2) tail) :=
    Thread.tick (t := tu) (p := p') rfl htk huarch0 hderTouch
  refine ⟨tu, [tickEv, touchEv] ++ tail,
    Or.inr ⟨p, p', h0, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun ht' => by rw [htk] at ht'; cases ht'⟩, hderTick, ?_, hshift hP⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  · exact hY e h

/-- Prefixing a ticked owed instruction's touch to a continuation from the
    control with nothing owed. -/
theorem sess_thread_done_prefix_touch {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} {y : Execution} (hL : ∀ e ∈ evList y, SessBEventForm base e)
    {t : TCtl} {p : Pending} (ht : SessBInv base t) (h0 : t.owed = some p)
    (htk : p.ticked = true) {P : List Ev → Prop}
    (hshift : ∀ {tail : List Ev}, P tail →
      P ([Ev.touch 0 p.cell (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)] ++ tail))
    (hcont : ∃ tail, Thread (Execution.ofList
        ((evList y ++ [Ev.touch 0 p.cell
            (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)]) ++ tail)
          (M.initDom txt) none) (M.code txt) hw 0 { t with owed := none }
        (idxList (evList y ++ [Ev.touch 0 p.cell
            (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)]).length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ P tail) :
    ∃ (tu : TCtl) (tail' : List Ev),
      CtrlRel t tu ∧
      Thread (Execution.ofList (evList y ++ tail') (M.initDom txt) none)
        (M.code txt) hw 0 tu (idxList (evList y).length tail') ∧
      (∀ e ∈ tail', SessYEvForm e) ∧ P tail' := by
  obtain ⟨tail, hcont0, hY, hP⟩ := hcont
  set touchEv : Ev := Ev.touch 0 p.cell (hw.touch (cellFold p.cell (evList y)) p.ins p.touch)
    with htouchdef
  have hList : (evList y ++ [touchEv]) ++ tail =
      evList y ++ ([touchEv] ++ tail) :=
    List.append_assoc _ _ _
  have hLen : (evList y ++ [touchEv]).length = (evList y).length + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have huarch0 : (Execution.ofList (evList y ++ ([touchEv] ++ tail))
      (M.initDom txt) none).uarchAt (evList y).length p.cell =
      cellFold p.cell (evList y) :=
    sess_uarchAt_append_take
  have hderTouch : Thread (Execution.ofList (evList y ++ ([touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0 t
      ((((evList y).length), touchEv) ::
        idxList ((evList y).length + 1) tail) := by
    have h := Thread.touch (t := t) (p := p) (i := (evList y).length) h0 htk hcont0
    rwa [huarch0, htouchdef] at h
  refine ⟨t, [touchEv] ++ tail, Or.inl rfl, hderTouch, ?_, hshift hP⟩
  intro e he
  rcases List.mem_append.mp he with h | h
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    subst h
    rw [htouchdef]
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  · exact hY e h


end Gabbro.Core.Goal.M1.Session
