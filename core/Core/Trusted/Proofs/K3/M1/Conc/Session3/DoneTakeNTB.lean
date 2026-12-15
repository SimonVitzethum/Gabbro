module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneAppendB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending an empty or consuming take of the session body over machine B to
  the next send (assignment K3-W5b r2, tasks 1–2): from a control standing at
  the take owing nothing, when every answer on question `0` in the prefix has
  a crash after it, or when a latest answer without a crash after it is named,
  the take's tick and touch, the payload read's tick and touch and the send
  extend the thread.
-/

/-- From a control standing at the take owing nothing, when every answer on
    question `0` in the prefix has a crash after it, the empty take's tick and
    touch, the payload read's tick and touch and the next send extend the
    thread. -/
theorem sess_thread_append_takeNone {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm e) {u : TCtl}
    (hu : SessBInv u) (h0 : u.owed = none) (hpc : u.pc = 2)
    (hnone : ∀ j msg, L[j]? = some (.recv 0 msg) → msg.qid = 0 →
      ∃ k, j < k ∧ L[k]? = some .crash) :
    ∃ (t' : TCtl) (tickEv touchEv tick2Ev touch2Ev : Ev) (vv2 : Nat),
      t' = { u.atJoin (M.code txt).joinAt with
        msg := fun r => if r = 1 then none
          else (u.atJoin (M.code txt).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel ((u.atJoin (M.code txt).joinAt).lab 0)
            ((u.atJoin (M.code txt).joinAt).ctlLab)
          else (u.atJoin (M.code txt).joinAt).msgLab r,
        pc := (u.atJoin (M.code txt).joinAt).pc + 1 } ∧
      tickEv = .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.take 1 0) (u.touchOf t' (Instr.take 1 0))) ∧
      vv2 < 2 ^ 64 ∧
      (∀ e ∈ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none], SessYEvForm e) ∧
      Thread (Execution.ofList
          (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
        (M.code txt) hw 0 u
        (idxList L.length [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) := by
  set t' : TCtl := { u.atJoin (M.code txt).joinAt with
    msg := fun r => if r = 1 then none
      else (u.atJoin (M.code txt).joinAt).msg r,
    msgLab := fun r => if r = 1 then
      joinLabel ((u.atJoin (M.code txt).joinAt).lab 0)
        ((u.atJoin (M.code txt).joinAt).ctlLab)
      else (u.atJoin (M.code txt).joinAt).msgLab r,
    pc := (u.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
  set u1 : TCtl := { t' with owed := none } with hu1def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.take 1 0) (u.touchOf t' (Instr.take 1 0))) with htouchdef
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := hu
  have hctl' : (u.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := u) hctl
  have hlab0' : (u.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
  have hreg0 : (u.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  have hu1 : SessBInv u1 := by
    refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
      Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ?_))⟩⟩
    · intro r
      by_cases hr1 : r = 1
      · subst hr1
        show joinLabel ((u.atJoin (M.code txt).joinAt).lab 0)
          ((u.atJoin (M.code txt).joinAt).ctlLab) = 0
        rw [hlab0', hctlLab]
        exact joinLabel_zero_zero
      · simp only [hu1def, ht'def, hr1, ↓reduceIte]
        exact hmsgLab r
    · intro r hr
      simp only [hu1def, ht'def, hr, ↓reduceIte]
      exact hmsg r hr
    · intro pp mm h
      have h2 : (none : Option (Nat × Message)) = some (pp, mm) := h
      cases h2
    · show u.pc + 1 = 3
      rw [hpc]
  have hpc1 : u1.pc = 3 := by
    show u.pc + 1 = 3
    rw [hpc]
  have hL' : ∀ e ∈ L ++ [tickEv, touchEv], SessBEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  obtain ⟨t2', tick2Ev, touch2Ev, vv2, -, htick2eq, htouch2eq, hvv2, hcont0⟩ :=
    sess_thread_append_msg (hw := hw) F hL' hu1 rfl hpc1
  have hList : (L ++ [tickEv, touchEv]) ++
      [tick2Ev, touch2Ev, .send 0 ⟨0, 0, vv2⟩ 0 false none] =
      L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none] :=
    List.append_assoc _ _ _
  have hLen : (L ++ [tickEv, touchEv]).length = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have hevN : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none])[L.length]? = some tickEv := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hs : Silent (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      hw.hash 0 L.length (u.atJoin (M.code txt).joinAt) (Instr.take 1 0) t' :=
    Silent.takeNone 1 0 (fun j' msg' hev' hqid' _ => by
      have hltz : j' < (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]).length :=
        (List.getElem?_eq_some_iff.mp hev').choose
      have hj'lt : j' < L.length := by
        by_contra hcon
        push_neg at hcon
        have hevTail : ([tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none] : List Ev)[j' - L.length]? =
            some (.recv 0 msg') := by
          have h2 : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
              .send 0 ⟨0, 0, vv2⟩ 0 false none])[j']? = some (.recv 0 msg') := hev'
          rwa [List.getElem?_append_right hcon] at h2
        have hmem : (.recv 0 msg') ∈ [tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none] := List.mem_of_getElem? hevTail
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h | h | h | h
        · rw [htickdef] at h
          simp only [reduceCtorEq] at h
        · rw [htouchdef] at h
          simp only [reduceCtorEq] at h
        · rw [htick2eq] at h
          simp only [reduceCtorEq] at h
        · rw [htouch2eq] at h
          simp only [reduceCtorEq] at h
        · simp only [reduceCtorEq] at h
      have hevL : L[j']? = some (.recv 0 msg') := by
        have h2 : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none])[j']? = some (.recv 0 msg') := hev'
        rwa [List.getElem?_append_left hj'lt] at h2
      have hqid0 : msg'.qid = 0 := by
        rw [hreg0] at hqid'
        exact hqid'
      obtain ⟨k, hjk, hk⟩ := hnone j' msg' hevL hqid0
      have hklt : k < L.length := (List.getElem?_eq_some_iff.mp hk).choose
      have hevK : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none])[k]? = some .crash := by
        rw [List.getElem?_append_left hklt]
        exact hk
      exact ⟨k, hevK,
        Hb.po ⟨hjk, .recv 0 msg', .crash, hevL, hk, rfl, rfl, rfl⟩,
        Hb.po ⟨by omega, .crash, tickEv, hevK, hevN, rfl, rfl, rfl⟩⟩)
  have huarch1 : (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) 1 (hw.timingCell 0)
    rw [h1']
    exact cellFold_append_single_none rfl
  have hderTouch : Thread (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        true⟩ }
      (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 1) (hw.timingCell 0)) (Instr.take 1 0)
          (u.touchOf t' (Instr.take 1 0)))) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) :=
    Thread.touch (t := { t' with owed := some ⟨Instr.take 1 0,
      u.view (Instr.take 1 0), u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont0
  have hevEqTouch : (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 1) (hw.timingCell 0)) (Instr.take 1 0)
          (u.touchOf t' (Instr.take 1 0)))) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) =
      (((L.length + 1), touchEv) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) := by
    rw [huarch1, htouchdef]
  rw [hevEqTouch] at hderTouch
  have huarch0 : (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
      L.length (hw.timingCell 0) = cellFold (hw.timingCell 0) L :=
    sess_uarchAt_append_take
  have hderTick : Thread (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        false⟩ }
      (((L.length), tickEv) :: ((L.length + 1), touchEv) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) :=
    Thread.tick (t := { t' with owed := some ⟨Instr.take 1 0,
      u.view (Instr.take 1 0), u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch0 hderTouch
  refine ⟨t', tickEv, touchEv, tick2Ev, touch2Ev, vv2, ht'def, htickdef, htouchdef,
    hvv2, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · rw [htick2eq]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouch2eq]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)
  · refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 ?_ hs ?_ hderTick
    · rw [hpc]
      exact F.instrTake
    · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · rw [htickdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [htouchdef]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · rw [htick2eq]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [htouch2eq]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)) _

/-- From a control standing at the take owing nothing, when a latest answer
    without a crash after it is named, the consuming take's tick and touch,
    the payload read's tick and touch and the next send extend the thread. -/
theorem sess_thread_append_takeExisting {M : CodeModel} {txt : String}
    (F : SessFacts M txt) {hw : Hw} {L : List Ev}
    (hL : ∀ e ∈ L, SessBEventForm e) {u : TCtl}
    (hu : SessBInv u) (h0 : u.owed = none) (hpc : u.pc = 2)
    {j : Nat} {msg0 : Message} (hj : L[j]? = some (.recv 0 msg0))
    (hqid0 : msg0.qid = 0) (hlab0 : msg0.label = 0) (hpay0 : msg0.payload < 2 ^ 64)
    (hnocrash : ∀ k, j < k → L[k]? ≠ some .crash)
    (hmaxL : ∀ j' msg', L[j']? = some (.recv 0 msg') → msg'.qid = 0 →
      (∃ k, j' < k ∧ L[k]? = some .crash) ∨ j' ≤ j) :
    ∃ (t' : TCtl) (tickEv touchEv tick2Ev touch2Ev : Ev) (vv2 : Nat),
      t' = { u.atJoin (M.code txt).joinAt with
        msg := fun r => if r = 1 then some (j, msg0)
          else (u.atJoin (M.code txt).joinAt).msg r,
        msgLab := fun r => if r = 1 then
          joinLabel ((u.atJoin (M.code txt).joinAt).lab 0)
            ((u.atJoin (M.code txt).joinAt).ctlLab)
          else (u.atJoin (M.code txt).joinAt).msgLab r,
        pc := (u.atJoin (M.code txt).joinAt).pc + 1 } ∧
      tickEv = .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.take 1 0) (u.touchOf t' (Instr.take 1 0))) ∧
      vv2 < 2 ^ 64 ∧
      (∀ e ∈ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none], SessYEvForm e) ∧
      Thread (Execution.ofList
          (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
        (M.code txt) hw 0 u
        (idxList L.length [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) := by
  have hjlt : j < L.length := (List.getElem?_eq_some_iff.mp hj).choose
  set t' : TCtl := { u.atJoin (M.code txt).joinAt with
    msg := fun r => if r = 1 then some (j, msg0)
      else (u.atJoin (M.code txt).joinAt).msg r,
    msgLab := fun r => if r = 1 then
      joinLabel ((u.atJoin (M.code txt).joinAt).lab 0)
        ((u.atJoin (M.code txt).joinAt).ctlLab)
      else (u.atJoin (M.code txt).joinAt).msgLab r,
    pc := (u.atJoin (M.code txt).joinAt).pc + 1 } with ht'def
  set u1 : TCtl := { t' with owed := none } with hu1def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.take 1 0) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.take 1 0))) (Instr.take 1 0).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.take 1 0) (u.touchOf t' (Instr.take 1 0))) with htouchdef
  obtain ⟨hreg, hreg2, hlab, hmsgLab, hctl, hmsg, hmsg1, -⟩ := hu
  have hctl' : (u.atJoin (M.code txt).joinAt).ctl = [] := by
    simp only [TCtl.atJoin, hctl, List.filter_nil]
  have hctlLab := sessBInv_ctlLab (C := M.code txt) (t := u) hctl
  have hlab0' : (u.atJoin (M.code txt).joinAt).lab 0 = 0 := hlab 0
  have hreg0 : (u.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hreg 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  have hu1 : SessBInv u1 := by
    refine ⟨hreg, hreg2, hlab, ?_, hctl', ?_, ?_,
      Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ?_))⟩⟩
    · intro r
      by_cases hr1 : r = 1
      · subst hr1
        show joinLabel ((u.atJoin (M.code txt).joinAt).lab 0)
          ((u.atJoin (M.code txt).joinAt).ctlLab) = 0
        rw [hlab0', hctlLab]
        exact joinLabel_zero_zero
      · simp only [hu1def, ht'def, hr1, ↓reduceIte]
        exact hmsgLab r
    · intro r hr
      simp only [hu1def, ht'def, hr, ↓reduceIte]
      exact hmsg r hr
    · intro pp mm h
      have h2 : some (j, msg0) = some (pp, mm) := h
      simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨hqid0, hlab0, hpay0⟩
    · show u.pc + 1 = 3
      rw [hpc]
  have hpc1 : u1.pc = 3 := by
    show u.pc + 1 = 3
    rw [hpc]
  have hL' : ∀ e ∈ L ++ [tickEv, touchEv], SessBEventForm e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  obtain ⟨t2', tick2Ev, touch2Ev, vv2, -, htick2eq, htouch2eq, hvv2, hcont0⟩ :=
    sess_thread_append_msg (hw := hw) F hL' hu1 rfl hpc1
  have hList : (L ++ [tickEv, touchEv]) ++
      [tick2Ev, touch2Ev, .send 0 ⟨0, 0, vv2⟩ 0 false none] =
      L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none] :=
    List.append_assoc _ _ _
  have hLen : (L ++ [tickEv, touchEv]).length = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have hevJ : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none])[j]? = some (.recv 0 msg0) := by
    rw [List.getElem?_append_left hjlt]
    exact hj
  have hevN : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none])[L.length]? = some tickEv := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem?_cons_zero]
  have hs : Silent (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      hw.hash 0 L.length (u.atJoin (M.code txt).joinAt) (Instr.take 1 0) t' :=
    Silent.take 1 0 j msg0 hevJ (by rw [hreg0]; exact hqid0)
      (Hb.po ⟨by omega, .recv 0 msg0, tickEv, hevJ, hevN, rfl, rfl, rfl⟩)
      (by
        rintro ⟨k, hkEv, hk1, hk2⟩
        have hkj : j < k := (ofList_wellFormed_any (evs :=
          L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none]) (dom := M.initDom txt)
          (dur := none)).hbForward _ _ hk1
        have hkL : k < L.length :=
          (ofList_wellFormed_any (evs :=
            L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
              .send 0 ⟨0, 0, vv2⟩ 0 false none]) (dom := M.initDom txt)
            (dur := none)).hbForward _ _ hk2
        have hkEvL : L[k]? = some .crash := by
          have h2 : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
              .send 0 ⟨0, 0, vv2⟩ 0 false none])[k]? = some .crash := hkEv
          rwa [List.getElem?_append_left hkL] at h2
        exact hnocrash k hkj hkEvL)
      (fun j' msg' hev' hqid' hHb' hnc' => by
        have hlt : j' < L.length := (ofList_wellFormed_any (evs :=
          L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
            .send 0 ⟨0, 0, vv2⟩ 0 false none]) (dom := M.initDom txt)
          (dur := none)).hbForward _ _ hHb'
        have hevL : L[j']? = some (.recv 0 msg') := by
          have h2 : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
              .send 0 ⟨0, 0, vv2⟩ 0 false none])[j']? = some (.recv 0 msg') := hev'
          rwa [List.getElem?_append_left hlt] at h2
        have hqid0' : msg'.qid = 0 := by
          rw [hreg0] at hqid'
          exact hqid'
        rcases hmaxL j' msg' hevL hqid0' with ⟨k, hjk, hk⟩ | hj'le
        · exfalso
          apply hnc'
          have hklt : k < L.length := (List.getElem?_eq_some_iff.mp hk).choose
          have hevK : (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
              .send 0 ⟨0, 0, vv2⟩ 0 false none])[k]? = some .crash := by
            rw [List.getElem?_append_left hklt]
            exact hk
          exact ⟨k, hevK,
            Hb.po ⟨hjk, .recv 0 msg', .crash, hevL, hk, rfl, rfl, rfl⟩,
            Hb.po ⟨by omega, .crash, tickEv, hevK, hevN, rfl, rfl, rfl⟩⟩
        · rcases (by omega : j' = j ∨ j' < j) with rfl | hj'lt
          · exact Or.inl rfl
          · exact Or.inr (Hb.po ⟨hj'lt, .recv 0 msg', .recv 0 msg0, hevL, hevJ, rfl,
              rfl, rfl⟩))
  have huarch1 : (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
      (L.length + 1) (hw.timingCell 0) = cellFold (hw.timingCell 0) L := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) 1 (hw.timingCell 0)
    rw [h1']
    exact cellFold_append_single_none rfl
  have hderTouch : Thread (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        true⟩ }
      (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 1) (hw.timingCell 0)) (Instr.take 1 0)
          (u.touchOf t' (Instr.take 1 0)))) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) :=
    Thread.touch (t := { t' with owed := some ⟨Instr.take 1 0,
      u.view (Instr.take 1 0), u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont0
  have hevEqTouch : (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
          (L.length + 1) (hw.timingCell 0)) (Instr.take 1 0)
          (u.touchOf t' (Instr.take 1 0)))) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) =
      (((L.length + 1), touchEv) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) := by
    rw [huarch1, htouchdef]
  rw [hevEqTouch] at hderTouch
  have huarch0 : (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none).uarchAt
      L.length (hw.timingCell 0) = cellFold (hw.timingCell 0) L :=
    sess_uarchAt_append_take
  have hderTick : Thread (Execution.ofList
      (L ++ [tickEv, touchEv, tick2Ev, touch2Ev,
        .send 0 ⟨0, 0, vv2⟩ 0 false none]) (M.initDom txt) none)
      (M.code txt) hw 0
      { t' with owed := some ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0, cellFold (hw.timingCell 0) L,
        false⟩ }
      (((L.length), tickEv) :: ((L.length + 1), touchEv) ::
        idxList (L.length + 2) [tick2Ev, touch2Ev,
          .send 0 ⟨0, 0, vv2⟩ 0 false none]) :=
    Thread.tick (t := { t' with owed := some ⟨Instr.take 1 0,
      u.view (Instr.take 1 0), u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
      cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.take 1 0, u.view (Instr.take 1 0),
        u.touchOf t' (Instr.take 1 0), hw.timingCell 0,
        cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch0 hderTouch
  refine ⟨t', tickEv, touchEv, tick2Ev, touch2Ev, vv2, ht'def, htickdef, htouchdef,
    hvv2, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · rw [htickdef]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouchdef]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · rw [htick2eq]
      exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
    · rw [htouch2eq]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)
  · refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 ?_ hs ?_ hderTick
    · rw [hpc]
      exact F.instrTake
    · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · rw [htickdef]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [htouchdef]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · rw [htick2eq]
          exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
        · rw [htouch2eq]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · exact Or.inr (Or.inl ⟨vv2, rfl, hvv2⟩)) _

end Gabbro.Core.Goal.M1.Session
