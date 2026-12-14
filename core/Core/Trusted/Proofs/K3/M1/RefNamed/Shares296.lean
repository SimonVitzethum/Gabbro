module

public import Core.Trusted.Proofs.K3.M1.RefNamed.Shares294
public import Core.Trusted.Proofs.K3.B.NoiseExec
public import Core.Trusted.Axiomatic.IndepB.IndepBBase
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefNamed

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The shares refuter over B (NV:296): the same share-`1` constant/jump loop as
  NV:294. From the empty execution, the one-instruction execution (a silent constant,
  its tick and touch, a silent jump, its tick and touch) neither waits nor can be
  extended by a synchronising event within the share, since the loop's instructions
  are silent and emit no event at all.
-/

/-- The event list of the silent constant and jump steps, tick and touch each. -/
def evs296 : List Ev := [tickEvN, touchEvN, tickEvN, touchEvN]

/-- The execution of the constant and jump steps of `r294`. -/
def x296 : Execution := Execution.ofList evs296 (fun _ => 0) none

/-- Every event of the list is one of its two events. -/
theorem evs296_cases {i : Nat} {e : Ev} (h : evs296[i]? = some e) :
    e = tickEvN ∨ e = touchEvN := by
  have hm : e ∈ evs296 := List.mem_of_getElem? h
  simp only [evs296, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The membership fact for the gate-event lemmas. -/
theorem evs296_mem : ∀ (i : Nat) (e : Ev), evs296[i]? = some e →
    e = sendEvN ∨ e = noiseEvN ∨ e = tickEvN ∨ e = touchEvN := by
  intro i e hi
  rcases evs296_cases hi with rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The events of context `0` in the two-step execution, with their indices. -/
theorem eventsOf296_zero :
    x296.EventsOf 0 [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)] := by
  have hpo : ∀ {a b : Nat} {ea eb : Ev}, a < b → evs296[a]? = some ea →
      evs296[b]? = some eb → ea.ctx = eb.ctx → ea.ofHw = false → eb.ofHw = false →
      Hb x296 a b := by
    intro a b ea eb hlt ha hb hctx hfa hfb
    exact Hb.po ⟨hlt, ea, eb, ha, hb, hctx, hfa, hfb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i e hi hdisj
    have hi4 : i < 4 := (List.getElem_of_getElem? hi).1
    have hc := evs296_cases hi
    rcases hc with rfl | rfl
    · interval_cases i
      · exact List.mem_cons_self
      · rw [show x296.event 1 = some touchEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rw [show x296.event 3 = some touchEvN from rfl] at hi
        cases hi
    · interval_cases i
      · rw [show x296.event 0 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [show x296.event 2 = some tickEvN from rfl] at hi
        cases hi
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · apply List.Pairwise.cons
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
      · exact hpo (by omega) rfl rfl rfl rfl rfl
    · apply List.Pairwise.cons
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact hpo (by omega) rfl rfl rfl rfl rfl
      · apply List.Pairwise.cons
        · intro p hp
          simp only [List.mem_singleton, List.not_mem_nil, or_false] at hp
          subst hp
          exact hpo (by omega) rfl rfl rfl rfl rfl
        · exact List.Pairwise.cons (fun a ha => absurd ha List.not_mem_nil) List.Pairwise.nil

/-- The thread of context `0` for the two-step execution: the silent constant and
    jump, each with its tick and touch. -/
theorem thread296 {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hdur : ∀ ins w v, hw.dur ins w v = 1)
    (htouch : ∀ w ins t, hw.touch w ins t = 0) (tcell : ∀ d, hw.timingCell d = 0) :
    Thread x296 (M.code r294) hw 0 (TCtl.init (M.code r294) 0)
      [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)] := by
  have hpc : (TCtl.init (M.code r294) 0).pc = 1 := by
    simp only [TCtl.init, r294_entry_all hE 0]
  have hinstrC : (M.code r294).instr (TCtl.init (M.code r294) 0).pc =
      some (.const 0 7) := by
    rw [hpc, r294_code hE]
    simp only [↓reduceIte]
  set tC : TCtl := (((TCtl.init (M.code r294) 0).atJoin (M.code r294).joinAt).put 0 7
    (((TCtl.init (M.code r294) 0).atJoin (M.code r294).joinAt).ctlLab)).next with htC
  set tJ : TCtl := { (tC.atJoin (M.code r294).joinAt) with pc := 1 } with htJ
  have hpcC : tC.pc = 2 := by
    simp only [htC, TCtl.next, TCtl.put, TCtl.atJoin, hpc]
  have hinstrJ : (M.code r294).instr tC.pc = some (.jump 1) := by
    rw [hpcC, r294_code hE]
    simp only [show ¬ ((2 : Nat) = 1) by omega, ↓reduceIte]
  have hdom : ∀ i, x296.DomainAt 0 i 0 := fun i => mem4_domainAt_zero evs296_mem i
  have hsilentC : Silent x296 hw.hash 0
      (nextIndex x296 [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)])
      ((TCtl.init (M.code r294) 0).atJoin (M.code r294).joinAt) (.const 0 7) tC :=
    Silent.const 0 7
  have hsilentJ : Silent x296 hw.hash 0 (nextIndex x296 [(3, touchEvN)])
      (tC.atJoin (M.code r294).joinAt) (.jump 1) tJ :=
    Silent.jump 1
  have hJtouch : Thread x296 (M.code r294) hw 0
      { tJ with owed := some ⟨.jump 1, tC.view (.jump 1), tC.touchOf tJ (.jump 1),
        hw.timingCell 0, 0, true⟩ } [(3, touchEvN)] := by
    rw [show touchEvN = .touch 0 (hw.timingCell 0)
        (hw.touch (x296.uarchAt 3 (hw.timingCell 0)) (.jump 1) (tC.touchOf tJ (.jump 1)))
        from by simp only [touchEvN, tcell 0, htouch]]
    exact @Thread.touch x296 (M.code r294) hw 0 _ ⟨.jump 1, tC.view (.jump 1),
        tC.touchOf tJ (.jump 1), hw.timingCell 0, 0, true⟩ 3 [] rfl rfl (Thread.done _)
  have hJtick : Thread x296 (M.code r294) hw 0
      { tJ with owed := some ⟨.jump 1, tC.view (.jump 1), tC.touchOf tJ (.jump 1),
        hw.timingCell 0, 0, false⟩ } [(2, tickEvN), (3, touchEvN)] := by
    have hu2 : x296.uarchAt 2 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    rw [show tickEvN = .tick 0 (hw.dur (.jump 1) 0 (tC.view (.jump 1))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick x296 (M.code r294) hw 0 _ ⟨.jump 1, tC.view (.jump 1),
        tC.touchOf tJ (.jump 1), hw.timingCell 0, 0, false⟩ 2 [(3, touchEvN)] rfl rfl hu2
      hJtouch
  have hCtouch : Thread x296 (M.code r294) hw 0
      { tC with owed := some ⟨.const 0 7, (TCtl.init (M.code r294) 0).view (.const 0 7),
        (TCtl.init (M.code r294) 0).touchOf tC (.const 0 7), hw.timingCell 0, 0, true⟩ }
      [(1, touchEvN), (2, tickEvN), (3, touchEvN)] := by
    have hCNone : Thread x296 (M.code r294) hw 0 { tC with owed := none }
        [(2, tickEvN), (3, touchEvN)] :=
      Thread.silent 0 0 rfl hinstrJ hsilentJ (hdom _) hJtick
    rw [show touchEvN = .touch 0 (hw.timingCell 0)
        (hw.touch (x296.uarchAt 1 (hw.timingCell 0)) (.const 0 7)
          ((TCtl.init (M.code r294) 0).touchOf tC (.const 0 7))) from by
      simp only [touchEvN, tcell 0, htouch]]
    exact @Thread.touch x296 (M.code r294) hw 0 _ ⟨.const 0 7,
        (TCtl.init (M.code r294) 0).view (.const 0 7),
        (TCtl.init (M.code r294) 0).touchOf tC (.const 0 7), hw.timingCell 0, 0, true⟩
      1 [(2, tickEvN), (3, touchEvN)] rfl rfl hCNone
  have hCtick : Thread x296 (M.code r294) hw 0
      { tC with owed := some ⟨.const 0 7, (TCtl.init (M.code r294) 0).view (.const 0 7),
        (TCtl.init (M.code r294) 0).touchOf tC (.const 0 7), hw.timingCell 0, 0, false⟩ }
      [(0, tickEvN), (1, touchEvN), (2, tickEvN), (3, touchEvN)] := by
    have hu0 : x296.uarchAt 0 (hw.timingCell 0) = 0 := by
      rw [tcell 0]
      rfl
    rw [show tickEvN = .tick 0 (hw.dur (.const 0 7) 0
        ((TCtl.init (M.code r294) 0).view (.const 0 7))) false from by
      simp only [tickEvN, hdur]]
    exact @Thread.tick x296 (M.code r294) hw 0 _ ⟨.const 0 7,
        (TCtl.init (M.code r294) 0).view (.const 0 7),
        (TCtl.init (M.code r294) 0).touchOf tC (.const 0 7), hw.timingCell 0, 0, false⟩
      0 [(1, touchEvN), (2, tickEvN), (3, touchEvN)] rfl rfl hu0 hCtouch
  exact Thread.silent 0 0 rfl hinstrC hsilentC (hdom _) hCtick

/-- Every thread of `r294` from a state at one of its three relevant addresses has
    only non-synchronising events, and its end state is again at such an address:
    the constant and jump are silent, so no event is ever emitted. -/
theorem thread296_class {M : CodeModel} (hE : M.elaborate = elaborateText) {hw : Hw}
    (hout : ∀ c, (M.decl r294).outside c = false)
    {x : Execution} {c : Ctx} {t : TCtl} {evs : List (Nat × Ev)}
    (ht : Thread x (M.code r294) hw c t evs)
    (hpc : t.pc = 0 ∨ t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3) :
    (t.pc = 0 ∨ t.pc = 1 ∨ t.pc = 2 ∨ t.pc = 3) ∧
      ∀ p ∈ evs, p.2.synchronizes (M.decl r294).outside = false := by
  induction ht with
  | done t =>
    exact ⟨hpc, fun p hp => (List.not_mem_nil p hp).elim⟩
  | silent _ _ _ hinstr hsilent _ _ ih =>
    obtain (⟨hpc1, hins⟩ | ⟨hpc2, hins⟩) := r294_code_cases hE hinstr
    · subst hins
      cases hsilent with
      | const r v =>
        refine ⟨?_, ?_⟩
        · have hsucc : (t.put r v t.ctlLab).next.pc = 2 := by
            simp only [TCtl.next, TCtl.put, hpc1]
          exact ih (Or.inr (Or.inr (Or.inl hsucc)))
        · intro p hp
          exact (ih (Or.inr (Or.inr (Or.inl (by
            simp only [TCtl.next, TCtl.put, hpc1]))))).2 p hp
    · subst hins
      cases hsilent with
      | jump k =>
        refine ⟨?_, ?_⟩
        · have hsucc : ({ t with pc := k } : TCtl).pc = 1 := by
            simp only [hins]
          exact ih (Or.inr (Or.inl hsucc))
        · intro p hp
          exact (ih (Or.inr (Or.inl (by simp only [hins])))).2 p hp
  | emit _ _ _ hinstr hemits _ _ _ =>
    obtain (⟨-, hins⟩ | ⟨-, hins⟩) := r294_code_cases hE hinstr
    · subst hins
      cases hemits
    · subst hins
      cases hemits
  | tick _ _ _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | touch _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | spec _ _ _ _ _ _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | stop _ _ hinstr _ _ =>
    obtain (⟨-, hins⟩ | ⟨-, hins⟩) := r294_code_cases hE hinstr
    · cases hins
    · cases hins
  | stopCrash _ _ hinstr _ _ _ ih =>
    obtain (⟨-, hins⟩ | ⟨-, hins⟩) := r294_code_cases hE hinstr
    · cases hins
    · cases hins
  | answer _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp
  | crash _ ih =>
    refine ⟨?_, ?_⟩
    · have hentry : (TCtl.init (M.code r294) c).pc = 1 := by
        simp only [TCtl.init, r294_entry_all hE c]
      exact (ih (Or.inr (Or.inl hentry))).1
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [Ev.synchronizes]
      · exact (ih (Or.inr (Or.inl (by
          simp only [TCtl.init, r294_entry_all hE c])))).2 p hp
  | glitch _ _ _ ih =>
    refine ⟨ih hpc |>.1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [Ev.synchronizes]
    · exact (ih hpc).2 p hp

