module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneTakeB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneTakeNTB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.Done.DoneTakeExB

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal

/-!
  Appending an ask or a jump of the session body over machine B to the next
  send (assignment K3-W5b r2, tasks 1–2): generic wrappers over a take-lemma
  provider, so the three take modes share one ask and one jump construction.
-/

/-- The take-mode hypothesis on a prefix list: every answer on question `0`
    has a crash after it, or a latest answer without a crash after it is named,
    or an appended answer may be used freely. -/
def SessTakeMode (L : List Ev) : Prop :=
  (∀ (j : Nat) (msg : Message), L[j]? = some (Ev.recv 0 msg) → msg.qid = 0 →
    ∃ k, j < k ∧ L[k]? = some Ev.crash) ∨
  (∃ (j : Nat) (msg : Message), L[j]? = some (Ev.recv 0 msg) ∧ msg.qid = 0 ∧
    msg.label = 0 ∧ msg.payload < 2 ^ 64 ∧ (∀ k, j < k → L[k]? ≠ some Ev.crash) ∧
    ∀ (j' : Nat) (msg' : Message), L[j']? = some (Ev.recv 0 msg') → msg'.qid = 0 →
      (∃ k, j' < k ∧ L[k]? = some Ev.crash) ∨ j' ≤ j) ∨
  True

/-- The take-mode hypothesis transports over a middle list with no answer and
    no crash in it. -/
theorem sess_takeMode_append {L mid : List Ev} (hmode : SessTakeMode L)
    (hmid : ∀ e ∈ mid, (∀ msg, e ≠ Ev.recv 0 msg) ∧ e ≠ Ev.crash) :
    SessTakeMode (L ++ mid) := by
  rcases hmode with h | h | h
  · refine Or.inl (fun j msg hj hqid => ?_)
    by_cases hjlt : j < L.length
    · have hevL : L[j]? = some (Ev.recv 0 msg) := by
        rwa [List.getElem?_append_left hjlt] at hj
      obtain ⟨k, hjk, hk⟩ := h j msg hevL hqid
      have hklt : k < L.length := (List.getElem?_eq_some_iff.mp hk).choose
      exact ⟨k, hjk, by rw [List.getElem?_append_left hklt]; exact hk⟩
    · have hevMid : mid[j - L.length]? = some (Ev.recv 0 msg) := by
        rwa [List.getElem?_append_right (by omega : L.length ≤ j)] at hj
      exact ((hmid _ (List.mem_of_getElem? hevMid)).1 msg rfl).elim
  · obtain ⟨j, msg, hj, hqid, hlab, hpay, hnocrash, hmaxL⟩ := h
    have hjlt : j < L.length := (List.getElem?_eq_some_iff.mp hj).choose
    refine Or.inr (Or.inl ⟨j, msg, ?_, hqid, hlab, hpay, ?_, ?_⟩)
    · rw [List.getElem?_append_left hjlt]
      exact hj
    · intro k hjk hk
      by_cases hklt : k < L.length
      · apply hnocrash k hjk
        rwa [List.getElem?_append_left hklt] at hk
      · have hevMid : mid[k - L.length]? = some .crash := by
          rwa [List.getElem?_append_right (by omega : L.length ≤ k)] at hk
        exact (hmid _ (List.mem_of_getElem? hevMid)).2 rfl
    · intro j' msg' hev' hqid'
      by_cases hj'lt : j' < L.length
      · have hevL : L[j']? = some (Ev.recv 0 msg') := by
          rwa [List.getElem?_append_left hj'lt] at hev'
        rcases hmaxL j' msg' hevL hqid' with ⟨k, hjk, hk⟩ | hle
        · have hklt : k < L.length := (List.getElem?_eq_some_iff.mp hk).choose
          exact Or.inl ⟨k, hjk, by rw [List.getElem?_append_left hklt]; exact hk⟩
        · exact Or.inr hle
      · have hevMid : mid[j' - L.length]? = some (Ev.recv 0 msg') := by
          rwa [List.getElem?_append_right (by omega : L.length ≤ j')] at hev'
        exact ((hmid _ (List.mem_of_getElem? hevMid)).1 msg' rfl).elim
  · exact Or.inr (Or.inr h)

/-- From a control standing at the ask owing nothing, its event, tick and
    touch and a provider's take-to-send tail extend the thread. -/
theorem sess_thread_append_ask_gen {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm base e) {u : TCtl}
    (hu : SessBInv base u) (h0 : u.owed = none) (hpc : u.pc = base) (hmode : SessTakeMode L)
    {P : List Ev → Prop}
    (htake : ∀ {L' : List Ev} {u' : TCtl}, (∀ e ∈ L', SessBEventForm base e) →
      SessTakeMode L' → SessBInv base u' → u'.owed = none → u'.pc = base + 1 →
      ∃ tail, Thread (Execution.ofList (L' ++ tail) (M.initDom txt) none)
          (M.code txt) hw 0 u' (idxList L'.length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ P tail) :
    ∃ (tickEv touchEv : Ev) (tail' : List Ev),
      tickEv = .tick 0 (hw.dur (Instr.ask 0) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.ask 0))) (Instr.ask 0).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.ask 0) (u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0))) ∧
      (∀ e ∈ tail', SessYEvForm e) ∧
      (∃ tail, tail' = [.ask 0 0, tickEv, touchEv] ++ tail ∧ P tail) ∧
      Thread (Execution.ofList (L ++ tail') (M.initDom txt) none)
        (M.code txt) hw 0 u (idxList L.length tail') := by
  set u1 : TCtl := { (u.atJoin (M.code txt).joinAt).next with owed := none } with hu1def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.ask 0) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.ask 0))) (Instr.ask 0).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.ask 0) (u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0)))
    with htouchdef
  have hreg0 : (u.atJoin (M.code txt).joinAt).reg 0 = 0 :=
    hu.1 0 (fun hh => Nat.succ_ne_zero 1 hh.symm)
  have hem0 : Emits (Execution.ofList L (M.initDom txt) none) hw
      (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (u.view ins')) 0 L.length
      (u.atJoin (M.code txt).joinAt) (Instr.ask 0) (.ask 0 0)
      ((u.atJoin (M.code txt).joinAt).next) := by
    have h := Emits.ask (x := Execution.ofList L (M.initDom txt) none) (hw := hw)
      (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (u.view ins'))
      (c := 0) (i := L.length) (t := u.atJoin (M.code txt).joinAt) 0
    rwa [hreg0] at h
  have ht'' := sessBInv_emit_ask hu hpc hem0 (dm := 0)
    (w := cellFold (hw.timingCell 0) L)
  have htick : SessBInv { (u.atJoin (M.code txt).joinAt).next with owed := some ⟨Instr.ask 0, u.view (Instr.ask 0),
      u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
      hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ } :=
    sessBInv_tick ht'' rfl rfl
  have htouch0 := sessBInv_touch htick rfl rfl
  have hu1 : SessBInv base u1 := htouch0
  have hpc1 : u1.pc = base + 1 := by
    show u.pc + 1 = base + 1
    rw [hpc]
  have hL' : ∀ e ∈ L ++ [.ask 0 0, tickEv, touchEv], SessBEventForm base e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  obtain ⟨tail, hcont0, hYtail, hP⟩ := htake hL'
    (sess_takeMode_append hmode (fun e he => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨fun msg heq => by simp only [reduceCtorEq] at heq,
          by intro hh; cases hh⟩
      · rw [htickdef]
        exact ⟨fun msg heq => by simp only [reduceCtorEq] at heq,
          by intro hh; cases hh⟩
      · rw [htouchdef]
        exact ⟨fun msg heq => by simp only [reduceCtorEq] at heq,
          by intro hh; cases hh⟩)) hu1 rfl hpc1
  have hList : (L ++ [.ask 0 0, tickEv, touchEv]) ++ tail =
      L ++ ([.ask 0 0, tickEv, touchEv] ++ tail) :=
    List.append_assoc _ _ _
  have hLen : (L ++ [.ask 0 0, tickEv, touchEv]).length = L.length + 3 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have huarch1 : (Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [.ask 0 0, tickEv, touchEv] ++ tail) 1 (hw.timingCell 0)
    rw [h1']
    exact cellFold_append_single_none rfl
  have huarch2 : (Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt (L.length + 2) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h2' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [.ask 0 0, tickEv, touchEv] ++ tail) 2 (hw.timingCell 0)
    rw [h2']
    have htake2 : (([.ask 0 0, tickEv, touchEv] ++ tail).take 2) =
        [.ask 0 0, tickEv] := rfl
    rw [htake2]
    exact cellFold_append_none (fun e he => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> rfl)
  have hderTouch : Thread (Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0
      { (u.atJoin (M.code txt).joinAt).next with owed := some ⟨Instr.ask 0,
        u.view (Instr.ask 0), u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      (((L.length + 2), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt (L.length + 2) (hw.timingCell 0)) (Instr.ask 0)
          (u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0)))) ::
        idxList (L.length + 3) tail) :=
    Thread.touch (t := { (u.atJoin (M.code txt).joinAt).next with owed := some ⟨Instr.ask 0, u.view (Instr.ask 0),
        u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.ask 0, u.view (Instr.ask 0),
        u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont0
  have hevEqTouch : (((L.length + 2), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt (L.length + 2) (hw.timingCell 0)) (Instr.ask 0)
          (u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0)))) ::
        idxList (L.length + 3) tail) =
      (((L.length + 2), touchEv) :: idxList (L.length + 3) tail) := by
    rw [huarch2, htouchdef]
  rw [hevEqTouch] at hderTouch
  have huarch0 : (Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := huarch1
  have hderTick : Thread (Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0
      { (u.atJoin (M.code txt).joinAt).next with owed := some ⟨Instr.ask 0,
        u.view (Instr.ask 0), u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ }
      (((L.length + 1), tickEv) :: ((L.length + 2), touchEv) ::
        idxList (L.length + 3) tail) :=
    Thread.tick (t := { (u.atJoin (M.code txt).joinAt).next with owed := some ⟨Instr.ask 0, u.view (Instr.ask 0),
        u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.ask 0, u.view (Instr.ask 0),
        u.touchOf ((u.atJoin (M.code txt).joinAt).next) (Instr.ask 0),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch0 hderTouch
  have hemZ : Emits (Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
      (M.initDom txt) none) hw
      (fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (u.view ins')) 0 L.length
      (u.atJoin (M.code txt).joinAt) (Instr.ask 0) (.ask 0 0)
      ((u.atJoin (M.code txt).joinAt).next) := by
    have h := Emits.ask (x := Execution.ofList (L ++ ([.ask 0 0, tickEv, touchEv] ++ tail))
        (M.initDom txt) none) (hw := hw)
      (dur := fun ins' => hw.dur ins' (cellFold (hw.timingCell 0) L) (u.view ins'))
      (c := 0) (i := L.length) (t := u.atJoin (M.code txt).joinAt) 0
    rwa [hreg0] at h
  refine ⟨tickEv, touchEv, [.ask 0 0, tickEv, touchEv] ++ tail, htickdef, htouchdef,
    ?_, ⟨tail, rfl, hP⟩, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact Or.inl rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · exact hYtail e h
  · refine Thread.emit 0 (cellFold (hw.timingCell 0) L) h0 ?_ hemZ ?_ hderTick
    · rw [hpc]
      exact F.instrAsk
    · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        rcases List.mem_append.mp he with h | h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact Or.inl rfl
          · rw [htickdef]
            exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · rw [htouchdef]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · exact hYtail e h) _

/-- From a control standing at the jump owing nothing, its tick and touch and
    a provider's take-to-send tail extend the thread. -/
theorem sess_thread_append_jump_gen {M : CodeModel} {txt : String} {base : Nat} (F : SessFacts M txt base)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm base e) {u : TCtl}
    (hu : SessBInv base u) (h0 : u.owed = none) (hpc : u.pc = base + 4) (hmode : SessTakeMode L)
    {P : List Ev → Prop}
    (htake : ∀ {L' : List Ev} {u' : TCtl}, (∀ e ∈ L', SessBEventForm base e) →
      SessTakeMode L' → SessBInv base u' → u'.owed = none → u'.pc = base + 1 →
      ∃ tail, Thread (Execution.ofList (L' ++ tail) (M.initDom txt) none)
          (M.code txt) hw 0 u' (idxList L'.length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ P tail) :
    ∃ (tickEv touchEv : Ev) (tail' : List Ev),
      tickEv = .tick 0 (hw.dur (Instr.jump (base + 1)) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump (base + 1)))) (Instr.jump (base + 1)).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump (base + 1)) (u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1}
          (Instr.jump (base + 1)))) ∧
      (∀ e ∈ tail', SessYEvForm e) ∧
      (∃ tail, tail' = [tickEv, touchEv] ++ tail ∧ P tail) ∧
      Thread (Execution.ofList (L ++ tail') (M.initDom txt) none)
        (M.code txt) hw 0 u (idxList L.length tail') := by
  set uj : TCtl := { u.atJoin (M.code txt).joinAt with pc := base + 1 } with hujdef
  set u1 : TCtl := { uj with owed := none }
    with hu1def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.jump (base + 1)) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.jump (base + 1)))) (Instr.jump (base + 1)).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.jump (base + 1)) (u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1))))
    with htouchdef
  have hsJ : Silent (Execution.ofList L (M.initDom txt) none) hw.hash 0 L.length
      (u.atJoin (M.code txt).joinAt) (Instr.jump (base + 1))
      uj :=
    Silent.jump (base + 1)
  have ht'' := sessBInv_silent_jump hu hsJ (dm := 0)
    (w := cellFold (hw.timingCell 0) L)
  have htick : SessBInv { uj with owed := some ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
      u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
      hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ } :=
    sessBInv_tick ht'' rfl rfl
  have htouch0 := sessBInv_touch htick rfl rfl
  have hu1 : SessBInv base u1 := htouch0
  have hpc1 : u1.pc = base + 1 := rfl
  have hL' : ∀ e ∈ L ++ [tickEv, touchEv], SessBEventForm base e := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact hL e h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
  obtain ⟨tail, hcont0, hYtail, hP⟩ := htake hL'
    (sess_takeMode_append hmode (fun e he => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rw [htickdef]
        exact ⟨fun msg heq => by simp only [reduceCtorEq] at heq,
          by intro hh; cases hh⟩
      · rw [htouchdef]
        exact ⟨fun msg heq => by simp only [reduceCtorEq] at heq,
          by intro hh; cases hh⟩)) hu1 rfl hpc1
  have hList : (L ++ [tickEv, touchEv]) ++ tail =
      L ++ ([tickEv, touchEv] ++ tail) :=
    List.append_assoc _ _ _
  have hLen : (L ++ [tickEv, touchEv]).length = L.length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  rw [hList, hLen] at hcont0
  have huarch1 : (Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L := by
    have h1' := sess_uarchAt_append_add (dom := M.initDom txt) (L := L)
      (tail := [tickEv, touchEv] ++ tail) 1 (hw.timingCell 0)
    rw [h1']
    exact cellFold_append_single_none rfl
  have hderTouch : Thread (Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0
      { uj with owed := some ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
          u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump (base + 1))
          (u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1))))) ::
        idxList (L.length + 2) tail) :=
    Thread.touch (t := { uj with owed := some ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont0
  have hevEqTouch : (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump (base + 1))
          (u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1))))) ::
        idxList (L.length + 2) tail) =
      (((L.length + 1), touchEv) :: idxList (L.length + 2) tail) := by
    rw [huarch1, htouchdef]
  rw [hevEqTouch] at hderTouch
  have huarch0 : (Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none).uarchAt L.length (hw.timingCell 0) =
      cellFold (hw.timingCell 0) L :=
    sess_uarchAt_append_take
  have hderTick : Thread (Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
      (M.initDom txt) none)
      (M.code txt) hw 0
      { uj with owed := some ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
          u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ }
      (((L.length), tickEv) :: ((L.length + 1), touchEv) ::
        idxList (L.length + 2) tail) :=
    Thread.tick (t := { uj with owed := some ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.jump (base + 1), u.view (Instr.jump (base + 1)),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := base + 1} (Instr.jump (base + 1)),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩) rfl rfl huarch0 hderTouch
  refine ⟨tickEv, touchEv, [tickEv, touchEv] ++ tail, htickdef, htouchdef, ?_,
    ⟨tail, rfl, hP⟩, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [htickdef]
        exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
      · rw [htouchdef]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
    · exact hYtail e h
  · refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 ?_ (Silent.jump (base + 1)) ?_
      hderTick
    · rw [hpc]
      exact F.instrJump
    · exact sess_domainAt_append (F.domainsF 0) hL (fun e he => by
        rcases List.mem_append.mp he with h | h
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · rw [htickdef]
            exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))
          · rw [htouchdef]
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩)))
        · exact hYtail e h) _

end Gabbro.Core.Goal.M1.Session
