module

public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneTakeB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneTakeNTB
public import Core.Trusted.Proofs.K3.M1.Conc.Session3.DoneTakeExB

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

/-- From a control standing at the ask owing nothing, its event, tick and
    touch and a provider's take-to-send tail extend the thread. -/
theorem sess_thread_append_ask_gen {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm e) {u : TCtl}
    (hu : SessBInv u) (h0 : u.owed = none) (hpc : u.pc = 1)
    {P : List Ev → Prop}
    (htake : ∀ {L' : List Ev} {u' : TCtl}, (∀ e ∈ L', SessBEventForm e) →
      SessBInv u' → u'.owed = none → u'.pc = 2 →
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
  have hu1 : SessBInv u1 := htouch0
  have hpc1 : u1.pc = 2 := by
    show u.pc + 1 = 2
    rw [hpc]
  have hL' : ∀ e ∈ L ++ [.ask 0 0, tickEv, touchEv], SessBEventForm e := by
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
  obtain ⟨tail, hcont0, hYtail, hP⟩ := htake hL' hu1 rfl hpc1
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
    Thread.touch (t := { (u.atJoin (M.code txt).joinAt).next with owed := some
      ⟨Instr.ask 0, u.view (Instr.ask 0),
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
    Thread.tick (t := { (u.atJoin (M.code txt).joinAt).next with owed := some
      ⟨Instr.ask 0, u.view (Instr.ask 0),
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
theorem sess_thread_append_jump_gen {M : CodeModel} {txt : String} (F : SessFacts M txt)
    {hw : Hw} {L : List Ev} (hL : ∀ e ∈ L, SessBEventForm e) {u : TCtl}
    (hu : SessBInv u) (h0 : u.owed = none) (hpc : u.pc = 5)
    {P : List Ev → Prop}
    (htake : ∀ {L' : List Ev} {u' : TCtl}, (∀ e ∈ L', SessBEventForm e) →
      SessBInv u' → u'.owed = none → u'.pc = 2 →
      ∃ tail, Thread (Execution.ofList (L' ++ tail) (M.initDom txt) none)
          (M.code txt) hw 0 u' (idxList L'.length tail) ∧
        (∀ e ∈ tail, SessYEvForm e) ∧ P tail) :
    ∃ (tickEv touchEv : Ev) (tail' : List Ev),
      tickEv = .tick 0 (hw.dur (Instr.jump 2) (cellFold (hw.timingCell 0) L)
        (u.view (Instr.jump 2))) (Instr.jump 2).readsArrival ∧
      touchEv = .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
        (Instr.jump 2) (u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2}
          (Instr.jump 2))) ∧
      (∀ e ∈ tail', SessYEvForm e) ∧
      (∃ tail, tail' = [tickEv, touchEv] ++ tail ∧ P tail) ∧
      Thread (Execution.ofList (L ++ tail') (M.initDom txt) none)
        (M.code txt) hw 0 u (idxList L.length tail') := by
  set u1 : TCtl := { { u.atJoin (M.code txt).joinAt with pc := 2 } with owed := none }
    with hu1def
  set tickEv : Ev := .tick 0 (hw.dur (Instr.jump 2) (cellFold (hw.timingCell 0) L)
    (u.view (Instr.jump 2))) (Instr.jump 2).readsArrival with htickdef
  set touchEv : Ev := .touch 0 (hw.timingCell 0) (hw.touch (cellFold (hw.timingCell 0) L)
    (Instr.jump 2) (u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2)))
    with htouchdef
  have hsJ : Silent (Execution.ofList L (M.initDom txt) none) hw.hash 0 L.length
      (u.atJoin (M.code txt).joinAt) (Instr.jump 2)
      { u.atJoin (M.code txt).joinAt with pc := 2 } :=
    Silent.jump 2
  have ht'' := sessBInv_silent_jump hu hsJ (dm := 0)
    (w := cellFold (hw.timingCell 0) L)
  have htick : SessBInv { { u.atJoin (M.code txt).joinAt with pc := 2 } with owed := some ⟨Instr.jump 2, u.view (Instr.jump 2),
      u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
      hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ } :=
    sessBInv_tick ht'' rfl rfl
  have htouch0 := sessBInv_touch htick rfl rfl
  have hu1 : SessBInv u1 := htouch0
  have hpc1 : u1.pc = 2 := rfl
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
  obtain ⟨tail, hcont0, hYtail, hP⟩ := htake hL' hu1 rfl hpc1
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
      { { u.atJoin (M.code txt).joinAt with pc := 2 } with owed := some
        ⟨Instr.jump 2, u.view (Instr.jump 2),
          u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ }
      (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump 2)
          (u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2)))) ::
        idxList (L.length + 2) tail) :=
    Thread.touch (t := { { u.atJoin (M.code txt).joinAt with pc := 2 } with owed := some
      ⟨Instr.jump 2, u.view (Instr.jump 2),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩ })
      (p := ⟨Instr.jump 2, u.view (Instr.jump 2),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, true⟩) rfl rfl hcont0
  have hevEqTouch : (((L.length + 1), .touch 0 (hw.timingCell 0) (hw.touch
        ((Execution.ofList (L ++ ([tickEv, touchEv] ++ tail))
          (M.initDom txt) none).uarchAt (L.length + 1) (hw.timingCell 0)) (Instr.jump 2)
          (u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2)))) ::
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
      { { u.atJoin (M.code txt).joinAt with pc := 2 } with owed := some
        ⟨Instr.jump 2, u.view (Instr.jump 2),
          u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
          hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ }
      (((L.length), tickEv) :: ((L.length + 1), touchEv) ::
        idxList (L.length + 2) tail) :=
    Thread.tick (t := { { u.atJoin (M.code txt).joinAt with pc := 2 } with owed := some
      ⟨Instr.jump 2, u.view (Instr.jump 2),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
        hw.timingCell 0, cellFold (hw.timingCell 0) L, false⟩ })
      (p := ⟨Instr.jump 2, u.view (Instr.jump 2),
        u.touchOf {u.atJoin (M.code txt).joinAt with pc := 2} (Instr.jump 2),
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
  · refine Thread.silent 0 (cellFold (hw.timingCell 0) L) h0 ?_ (Silent.jump 2) ?_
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
