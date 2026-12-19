module

public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsB
public import Core.Trusted.Proofs.K3.B.PortableBSim

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB4

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB

/-!
  Helpers for the portability replay over machine B at a family program (assignment K3-W1e):
  the sending event and the built-event form (the send at label `lbl` on channel `ch`, a tick,
  a touch, an answer at the declared label `qlab` with a word payload, or a crash), the
  domain of a built execution, and the send emission of an invariant control. The indexed
  list, the timing-cell fold and the pending correspondence are the generic ones of
  `B/PortableBSim.lean`.
-/

/-- The sending event of a family program. -/
def f1SendEv (lbl ch : Nat) : Ev := .send 0 ⟨0, lbl, 0⟩ ch false none

/-- An event the portability replay builds at a family program. -/
def f1YEvForm (lbl ch : Nat) (qlab : Nat → Nat) (e : Ev) : Prop :=
  e = f1SendEv lbl ch ∨ (∃ d _rd, e = .tick 0 d _rd) ∨ (∃ cell w, e = .touch 0 cell w) ∨
    (∃ m, e = .recv 0 m ∧ m.label = qlab m.qid ∧ m.payload < 2 ^ 64) ∨ e = .crash

/-- Closing the branches that join at a point changes no field of a control with no branch
    open, so the family invariant passes to it. -/
theorem f1BInv_atJoin {head lbl ch : Nat} {t : TCtl} (ht : f1BInv head lbl ch t)
    (j : Nat → Option Nat) : f1BInv head lbl ch (t.atJoin j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ht
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
  simp only [TCtl.atJoin, h8, List.filter_nil]

/-- The address of an invariant control is the head or just after it. -/
theorem f1BInv_pc {head lbl ch : Nat} {t : TCtl} (ht : f1BInv head lbl ch t) :
    t.pc = head ∨ t.pc = head + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, howed⟩ := ht
  rcases howed with ⟨-, hpc⟩ | ⟨p, -, -, -, hpc⟩ | ⟨p, -, -, -, hpc⟩ | ⟨p, -, -, -, hpc⟩ |
    ⟨p, -, -, -, hpc⟩
  · exact hpc
  · exact Or.inr hpc
  · exact Or.inr hpc
  · exact Or.inl hpc
  · exact Or.inl hpc

/-- A built event is no domain switch and no spawn. -/
theorem f1_yEvForm_ne {lbl ch : Nat} {qlab : Nat → Nat} {e : Ev} (h : f1YEvForm lbl ch qlab e) :
    (∀ c d shp, e ≠ Ev.switchDomain c d shp) ∧ ∀ c c' d, e ≠ Ev.spawn c c' d := by
  rcases h with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl <;>
    refine ⟨fun c d _shp hcontra => ?_, fun c c' d hcontra => ?_⟩ <;> cases hcontra

/-- Context `0` is in domain `0` at every index of an execution from a list with no domain
    switch and no spawn, when context `0` starts in domain `0`. -/
theorem f1_domainAt_ofList {dom : Ctx → Nat} (hdom0 : dom 0 = 0) {evs : List Ev}
    (hno : ∀ (i : Nat) (e : Ev), evs[i]? = some e → (∀ c d shp, e ≠ Ev.switchDomain c d shp) ∧
      ∀ c c' d, e ≠ Ev.spawn c c' d) (i : Nat) :
    (Execution.ofList evs dom none).DomainAt 0 i 0 := by
  refine Or.inr ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · intro s d' _shp _ hsw
    exact ((hno s _ hsw).1 0 d' _shp rfl).elim
  · intro s c0 d' hsp
    exact ((hno s _ hsp).2 c0 0 d' rfl).elim
  · exact hdom0

/-- Context `0` is in domain `0` at every index of an execution built from a list of built
    events. -/
theorem f1_domainAt_ofForms {lbl ch : Nat} {qlab : Nat → Nat} {dom : Ctx → Nat}
    (hdom0 : dom 0 = 0) {evs : List Ev} (hforms : ∀ e ∈ evs, f1YEvForm lbl ch qlab e)
    (i : Nat) :
    (Execution.ofList evs dom none).DomainAt 0 i 0 :=
  f1_domainAt_ofList hdom0 (fun i e hi => f1_yEvForm_ne (hforms e (List.mem_of_getElem? hi))) i

/-- The timing-cell state at the end of a built prefix, read off in the whole execution. -/
theorem f1_uarchAt_append_take {dom : Ctx → Nat} {L tail : List Ev} {cell : Nat} :
    (Execution.ofList (L ++ tail) dom none).uarchAt L.length cell =
      cellFold cell L := by
  rw [uarchAt_ofList_take]
  have htake : (L ++ tail).take L.length = L := by
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  rw [htake]
  rfl

/-- The send of an invariant control emits the plain sending event. -/
theorem f1_emits_send {C : Code} {head lbl ch : Nat} {y : Execution} {h' : Hw} {tu : TCtl}
    (hu : f1BInv head lbl ch tu) (w i : Nat) :
    Emits y h' (fun ins' => h'.dur ins' w ((tu.atJoin C.joinAt).view ins')) 0 i
      (tu.atJoin C.joinAt) (.send 0 0 lbl ch false none) (f1SendEv lbl ch)
      ((tu.atJoin C.joinAt).next) := by
  obtain ⟨hreg, hlab, hrel, -, -, -, -, hctl, -⟩ := f1BInv_atJoin hu C.joinAt
  have hctlLab : (tu.atJoin C.joinAt).ctlLab = 0 := by
    simp only [TCtl.ctlLab, hctl, List.foldl_nil]
  have hem := Emits.send (x := y) (hw := h')
    (dur := fun ins' => h'.dur ins' w ((tu.atJoin C.joinAt).view ins')) (c := 0)
    (i := i) (t := tu.atJoin C.joinAt) 0 0 lbl ch false none none rfl
  simpa only [hreg 0, hlab 0, hctlLab, hrel 0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    ite_false, joinLabel, Nat.or_zero, Nat.zero_or, f1SendEv] using hem

end Gabbro.Core.Goal.M1.FamB4
