module

public import Core.Trusted.Proofs.K3.BR.PhaseB
public import Core.Trusted.Proofs.K3.M1.F1.FamB.RunsB

@[expose] public section

namespace Gabbro.Core.Goal.M1.FamB6

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.FamB
open Gabbro.Core.IdealRun

/-!
  Phases for the positive B leg of `RefinesIdeal` at a family program (assignment
  K3-W1e): the list phase of a prefix of machine B (reused from `p0`: the phase step
  of a prefix list), the matching phase of a thread control under `f1BInv`, the
  execution set of the goal conjunct at a family program, and the shown computations
  of `implB` on the family event forms. A fault event (`p_fault`) is an environment
  event: it is shown, invisible as a counted step (its `visible` flag is `false`
  and it is an error step, allowed inside a unit without counting), and it does not
  move the phase. The `p0` original is `Proofs/K3/BR/PhaseB.lean`.
  -/

/-- The execution set of the implB conjunct at a family program under hardware `h`
    (isolated off, any wall). -/
def f1EB (M : CodeModel) (p : String) (h : Hw) : Execution → Prop :=
  fun x => ∃ w, M.execsB p { h with isolated := fun _ => false, wall := w } x

/-- Machine B at a family program under hardware `h`, outside `false`, no durable
    region. -/
noncomputable def f1MB (M : CodeModel) (p : String) (h : Hw) : IdealRun.Impl :=
  implB (M.code p) (f1EB M p h) (fun _ => false) none

/-- The phase of a thread control at a family program: the core fields and the exact
    owed/program-counter shape of the phase. `pj1` covers both the control after the
    send's touch (nothing owed just after the head) and the one after the silent jump
    (the jump owed unticked at the head). -/
def f1BPhaseOf (head lbl ch : Nat) (t : TCtl) : BPhaseL → Prop
  | .p0 => BCore t ∧ t.owed = none ∧ t.pc = head
  | .ps1 => BCore t ∧ ∃ pd, t.owed = some pd ∧ pd.ins = .send 0 0 lbl ch false none ∧
      pd.ticked = false ∧ t.pc = head + 1
  | .ps2 => BCore t ∧ ∃ pd, t.owed = some pd ∧ pd.ins = .send 0 0 lbl ch false none ∧
      pd.ticked = true ∧ t.pc = head + 1
  | .pj1 => BCore t ∧ ((t.owed = none ∧ t.pc = head + 1) ∨
      ∃ pd, t.owed = some pd ∧ pd.ins = .jump head ∧ pd.ticked = false ∧ t.pc = head)
  | .pj2 => BCore t ∧ ∃ pd, t.owed = some pd ∧ pd.ins = .jump head ∧
      pd.ticked = true ∧ t.pc = head

/-- A control in a phase keeps the invariant `f1BInv`. -/
theorem f1BPhaseOf_f1BInv {head lbl ch : Nat} {t : TCtl} {φ : BPhaseL}
    (h : f1BPhaseOf head lbl ch t φ) : f1BInv head lbl ch t := by
  cases φ with
  | p0 =>
    obtain ⟨hcore, hown, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨hown, Or.inl hpc⟩⟩
  | ps1 =>
    obtain ⟨hcore, pd, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inr (Or.inl ⟨pd, hp, hins, htk, hpc⟩)⟩
  | ps2 =>
    obtain ⟨hcore, pd, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inl ⟨pd, hp, hins, htk, hpc⟩))⟩
  | pj1 =>
    obtain ⟨hcore, hrest⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    rcases hrest with ⟨hown, hpc⟩ | ⟨pd, hp, hins, htk, hpc⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, Or.inl ⟨hown, Or.inr hpc⟩⟩
    · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨pd, hp, hins, htk, hpc⟩)))⟩
  | pj2 =>
    obtain ⟨hcore, pd, hp, hins, htk, hpc⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcore
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨pd, hp, hins, htk, hpc⟩)))⟩

/-- The starting control of a context at a family program stands in phase `p0`. -/
theorem f1BPhaseOf_init {C : Code} {head lbl ch : Nat}
    (hentry : ∀ c, C.entry c = head) (c : Ctx) :
    f1BPhaseOf head lbl ch (TCtl.init C c) .p0 :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, rfl⟩, rfl, hentry c⟩

/-- The shown flag of the send at a family program is true at every prefix. -/
theorem f1_shown_send (s : List Ev) (lbl ch : Nat) :
    (Ev.send 0 ⟨0, lbl, 0⟩ ch false none).shown (fun _ => false) none s = true := rfl

/-- The shown flag of an answer at a family program is true at every prefix. -/
theorem f1_shown_recv (s : List Ev) (m : Message) :
    (Ev.recv 0 m).shown (fun _ => false) none s = true := rfl

/-- The shown flag of a fault is true at every prefix: a fault is an environment
    event, shown like a crash, but invisible as a counted step. -/
theorem f1_shown_fault (s : List Ev) (l v : Nat) :
    (Ev.fault l v).shown (fun _ => false) none s = true := rfl

/-- The classified family form is preserved by untiming. -/
theorem f1BEventForm_untimed {head lbl ch : Nat} {qlab : Nat → Nat} {e : Ev}
    (h : f1BEventForm head lbl ch qlab e) : f1BEventForm head lbl ch qlab e.untimed := by
  rcases h with rfl | ⟨d, rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, hlab, hpay⟩ | rfl |
    ⟨pc, n, cell, w, sc, ds, rfl, hpc⟩ | ⟨l, v, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨lv, rfl⟩ | ⟨l, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨0, rd, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, hlab, hpay⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, 0, 0, sc, ds, rfl, hpc⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, v, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨lv, rfl⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))))))))

/-- A list with a crash-free tail after a send of context `0` at a family program
    keeps the instruction open. -/
theorem f1_openInstr_append_send {s0 rest : List Ev} {lbl ch : Nat}
    (hcrash : ∀ e ∈ rest, e ≠ .crash) :
    openInstr (fun _ => false) (s0 ++ [Ev.send 0 ⟨0, lbl, 0⟩ ch false none] ++ rest) 0 = true := by
  rw [openInstr_append, openInstr_append]
  simp only [List.foldl_cons, List.foldl_nil]
  exact foldl_openInstr_true rest hcrash

end Gabbro.Core.Goal.M1.FamB6
