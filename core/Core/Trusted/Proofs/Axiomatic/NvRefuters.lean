module

public import Core.Trusted.Code
public import Core.Trusted.Proofs.Platform.Start
public import Core.Trusted.Proofs.Code.ProbRefutable
public import Core.Trusted.Axiomatic.Execution
public import Core.Trusted.Axiomatic.OfEvents

@[expose] public section

namespace Gabbro.Core.Ref

open Gabbro.Core.Axiomatic

/-- The outside party of the device refuters: every context is outside. -/
def dmaDecl : Decl := { probDecl [] with outside := fun _ => true }

/-- Hardware with incoherent DMA and no flush of device translation caches at a revocation
(rows 13 and 21 not selected). -/
def dmaHw : Hw := { plainHw with dmaCoherent := false, iommuFlushOnRevoke := false }

/-- A state whose window at base `0`, generation `1` was revoked, the device's translation cache
still holding it, and the address since reallocated at generation `2`. -/
def dmaState : State :=
  { State.empty (fun _ => 0) none with
    cells := fun b => if b = 0 then some ⟨512, 0, 2, 0, .data, 0, .live, fun _ => some (0, 1), false⟩ else none,
    revoked := [(0, 1)], devCache := [(0, 0, 1, 512)], held := fun _ => [⟨0, 1, true⟩] }

/-- The read a device at stale translation makes after the revocation, writing `7`. -/
def dmaCap : Cap := ⟨0, 1, true⟩

/-- The device write event through the stale translation. -/
def dmaEv : Event := ⟨0, .write, 0, .rlx, 7, none, 1, 0, 0⟩

/-- Without the flush row, a device writes through its cached translation after the window was
revoked: the would-be invariant "an outside device write never touches a revoked generation" is
false, so the flush row (21) is load-bearing where a text wants it. -/
theorem dmaStale_step :
    OutsideStep dmaDecl dmaHw (fun _ => true) false false dmaState (.devWrite 0 dmaCap dmaEv) := by
  refine ⟨rfl, rfl, rfl, fun _ => ⟨List.mem_cons_self, rfl,
    Or.inr ⟨Or.inl rfl, 512, List.mem_cons_self, ?_, ?_⟩⟩, rfl, rfl, rfl, rfl, ?_⟩
  · refine ⟨Nat.le_refl 0, ?_⟩
    show (0 : Nat) < (0 + 512 + 512 - 1) / 512 * 512
    omega
  · intro cell hcell _ hgen _ _
    have hcell0 : cell =
        ⟨512, 0, 2, 0, .data, 0, .live, fun _ => some (0, 1), false⟩ := by
      have h : dmaState.cells 0 =
          some ⟨512, 0, 2, 0, .data, 0, .live, fun _ => some (0, 1), false⟩ := rfl
      have hloc : dmaCap.loc = 0 := rfl
      rw [hloc, h] at hcell
      exact (Option.some.inj hcell).symm
    rw [hcell0] at hgen
    change (1 : Nat) = 2 at hgen
    cases hgen
  · show (7 : Nat) < 2 ^ 64
    omega

theorem dmaStale_refutable :
    ¬ ∀ (s : State) (cap : Cap) (ev : Event),
      OutsideStep dmaDecl dmaHw (fun _ => true) false false s (.devWrite 0 cap ev) →
      (cap.loc, cap.gen) ∉ s.revoked := by
  intro h
  exact h dmaState dmaCap dmaEv dmaStale_step List.mem_cons_self

/-- A start whose durable region (the word at `0`) holds `7` from a previous deployment. -/
def staleStart : State := State.at (fun _ => 0) (some (0, 1)) (fun _ => 7)

theorem staleStart_admissible : AdmissibleStart staleStart := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl,     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩⟩
    rfl,     rfl, rfl,     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · funext l
    show (if (State.empty (fun _ => 0) (some (0, 1))).inDurable l then (7 : Nat) else 0) =
      (if (State.empty (fun _ => 0) (some (0, 1))).inDurable l then
        (if (State.empty (fun _ => 0) (some (0, 1))).inDurable l then (7 : Nat) else 0) else 0)
    cases hb : (State.empty (fun _ => 0) (some (0, 1))).inDurable l <;>
      simp only [hb, Bool.false_eq_true, if_false, if_true]
  · funext l
    show (if (State.empty (fun _ => 0) (some (0, 1))).inDurable l then (7 : Nat) else 0) =
      (if (State.empty (fun _ => 0) (some (0, 1))).inDurable l then
        (if (State.empty (fun _ => 0) (some (0, 1))).inDurable l then (7 : Nat) else 0) else 0)
    cases hb : (State.empty (fun _ => 0) (some (0, 1))).inDurable l <;>
      simp only [hb, Bool.false_eq_true, if_false, if_true]

/-- A program that does not sanitise its start reads the previous deployment's contents: not every
admissible start reads zero, so "reads zero at the program's first start" is no part of the model. -/
theorem startContents_refutable :
    ¬ ∀ s : State, AdmissibleStart s → ∀ l, s.word l = 0 := by
  intro h
  have h0 := h staleStart staleStart_admissible 0
  have hc : (State.empty (fun _ => (0 : Domain)) (some (0, 1))).inDurable 0 = true := rfl
  have hw : staleStart.word 0 = 7 := by
    show (if (State.empty (fun _ => (0 : Domain)) (some (0, 1))).inDurable 0 then (7 : Nat) else 0) = 7
    simp only [hc, Bool.false_eq_true, if_false, if_true]
  rw [hw] at h0
  exact absurd h0 (by decide)

/-- In B, a fault update at the start may carry any value `7`: the would-be invariant "the value a
start update gives is zero" is false there too. -/
theorem startFault_refutable :
    ¬ ∀ v : Nat, (Execution.ofList [.fault 0 7] fun _ => 0).UpdateValue 0 v → v = 0 := by
  intro h
  have hv : (Execution.ofList [.fault 0 7] fun _ => 0).UpdateValue 0 7 :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, rfl⟩))))
    Or.inr (Or.inr (Or.inr (Or.inl ⟨0, rfl⟩)))
  exact absurd (h 7 hv) (by decide)

/-- The read event of an unconfined outside party at word `0` of the empty start. -/
def outsideReadEv : Event := ⟨0, .read, 0, .rlx, 0, none, 1, 0, 0⟩

/-- An unconfined outside party reads any word with any handle or none: the would-be invariant
"an outside read goes only through a held handle" is false without confinement, so confinement is
load-bearing where a text wants it. -/
theorem outsideRead_step :
    OutsideStep dmaDecl dmaHw (fun _ => false) false false (State.empty (fun _ => 0) none)
      (.access 0 dmaCap outsideReadEv none 0) := by
  refine ⟨rfl, fun hw2 => absurd hw2 (by decide), fun hc => absurd hc (by decide), rfl, Or.inr rfl,
    rfl, rfl, rfl, rfl, rfl, ?_, fun _ => rfl⟩
  show (0 : Nat) < 2 ^ 64
  omega

theorem outsideRead_refutable :
    ¬ ∀ (s : State) (cap : Cap) (ev : Event),
      OutsideStep dmaDecl dmaHw (fun _ => false) false false s (.access 0 cap ev none 0) →
      cap ∈ s.held 0 := by
  intro h
  have hmem := h _ _ _ outsideRead_step
  cases hmem

end Gabbro.Core.Ref
