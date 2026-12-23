module

public import Core.Trusted.Proofs.AB.Agree.Temporal
public import Core.Trusted.Proofs.AB.Agree.Crypto
public import Core.Trusted.Proofs.AB.Agree.Step.StepHbBFind

/-!
  Temporal safety of the reading, completed with the wrap and nonce clauses cryptographic
  hygiene already gives for the reading, which `Agree.Temporal` cannot import without a cycle.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)} {ua : Nat → Nat}

/-- A to B for the drain clause of `Temporal`: if the pending cap is usable at the drain in
    A, no event between the device write and the drain loses it in B without giving it back
    before the drain. The loss is read in index order (as `held_inv'` reads it), so no
    happens-before path from the loss to the drain is needed; a read-only handle, which no
    protect heals, is excluded by `hwr` (at a drain `memorySafeAt` gives it). -/
theorem drain_no_loses_of_usable {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {i w l : Nat} {h : Handle} {e : Event} {c : Ctx} {cap : Cap}
    (hi : run[i]? = some (.drainDev l)) (hh : toHandle cap = h) (hc : e.ctx = c)
    (hwr : h.write = true)
    (hu : Usable ((State.empty dom dR).after (run.take i)) c cap) :
    ¬ ∃ k, Hb (readX dom dR ua run) w k ∧ k < i ∧
      (readX dom dR ua run).Loses e.ctx h k ∧
      (h.write = false ∨
        ∀ g, k ≤ g → g < i → ¬ (readX dom dR ua run).Gives e.ctx h g) := by
  rintro ⟨k, hb1, hki, hloses, hro | hnogive⟩
  · rw [hwr] at hro; cases hro
  have hil : i < run.length := (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨g, hgi, hgives, hnone⟩ := held_inv' dom run dom (not_mem_restore_of_cryptoHygienic hR.guar.cryptoHygienic) i (Nat.le_of_lt hil) c cap hu.1
  rw [hc, ← hh] at hloses hnogive
  rcases Nat.lt_trichotomy g k with hlt | heq | hgt
  · exact hnone k hlt hki hloses
  · exact hnogive g (by omega) hgi hgives
  · exact hnogive g (by omega) hgi hgives

/-- B to A for the drain clause of `Temporal`, contrapositive form: an unhealed loss between
    the device write and the drain makes the pending cap not usable at the drain in A. -/
theorem not_usable_of_drain_loses {decl : Decl} {hw : Hw} {dom : Ctx → Domain} {run : Run}
    (hR : RunOk decl hw dom dR run) {i w l : Nat} {h : Handle} {e : Event} {c : Ctx} {cap : Cap}
    (hi : run[i]? = some (.drainDev l)) (hh : toHandle cap = h) (hc : e.ctx = c)
    (hwr : h.write = true)
    (hex : ∃ k, Hb (readX dom dR ua run) w k ∧ k < i ∧
      (readX dom dR ua run).Loses e.ctx h k ∧
      (h.write = false ∨
        ∀ g, k ≤ g → g < i → ¬ (readX dom dR ua run).Gives e.ctx h g)) :
    ¬ Usable ((State.empty dom dR).after (run.take i)) c cap :=
  fun hu => drain_no_loses_of_usable hR hi hh hc hwr hu hex


end Gabbro.Core.AB
