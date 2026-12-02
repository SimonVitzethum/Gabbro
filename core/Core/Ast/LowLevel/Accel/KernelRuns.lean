module

public import Core.Ast.LowLevel.Accel.PerfCells.Kernels
public import Core.Ast.LowLevel.Accel.Proofs.Scoped
public import Core.Ast.LowLevel.Accel.Memory
public import Core.Ast.LowLevel.Accel.KernelRuns.Grid
public import Core.Ast.LowLevel.Accel.KernelRuns.GridJoints
public import Core.Ast.LowLevel.Accel.KernelRuns.GridStep
public import Core.Ast.LowLevel.Accel.KernelRuns.GridSize
public import Core.Ast.LowLevel.Accel.KernelRuns.GridConfluence
public import Core.Ast.LowLevel.Accel.KernelRuns.GridConfluenceIds
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondLemmas
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamond
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondJoints
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondBranch
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDiamondBarrier
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDrfScStrip
public import Core.Ast.LowLevel.Accel.KernelRuns.GridDrfSc
public import Core.Ast.LowLevel.Accel.KernelRuns.GridProgress
public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelRuns

open Gabbro.Core.Ast.LowLevel
open Gabbro.Core.Ast.LowLevel.Accel
open Gabbro.Core.Ast.LowLevel.PerfCells
open Gabbro.Core.Ast.LowLevel.AccelDispatch
open Gabbro.Core.Katalog
open Gabbro.Core.Speicher

/-- DRF-SC per scope: an accepted kernel whose accesses are race-free under
    scope happens-before shows only behaviour explained by a sequentially
    consistent interleaving per scope; the embedding into RC11 carries it.
    A too-narrow scope with an unordered conflict is not race-free, so the
    checker refuses the access instead of admitting it. -/
def ScopedDrfScAussage : Prop :=
  (∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert)
    (access : SyncScope),
    (∀ a b, scopeLe (commonScope (S.scope a) (S.scope b)) access) →
    S.raceFreeFor access →
    ∀ a b, S.hb access a b ↔ S.project.hb a b)
  ∧ (∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert)
    (access : SyncScope) (a b : E),
    ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access →
    S.conflict a b → ¬ S.hb access a b → ¬ S.hb access b a →
      ¬ S.raceFreeFor access)

theorem scopedDrfSc : ScopedDrfScAussage := by
  refine ⟨?_, scopedRaceRefusal⟩
  intro E Ort Wert S access hAll _ a b
  exact scopedHbEmbedding S access hAll a b

private def drfFreeGraph : Graph Bool Nat Nat :=
  { lab := fun _ => ⟨.lesen, 7, .rlx, 0, 0⟩
    po := fun _ _ => False
    rf := fun _ _ => False
    mo := fun _ _ => False }

private def drfFreeScoped : ScopedGraph Bool Nat Nat :=
  { base := drfFreeGraph, scope := fun _ => .system }

private def drfNarrowGraph : Graph Bool Nat Nat :=
  { lab := fun e => match e with
      | false => ⟨.schreiben, 7, .ra, 0, 1⟩
      | true => ⟨.lesen, 7, .ra, 1, 0⟩
    po := fun _ _ => False
    rf := fun _ _ => False
    mo := fun _ _ => False }

private def drfNarrowScoped : ScopedGraph Bool Nat Nat :=
  { base := drfNarrowGraph, scope := fun _ => .system }

private theorem drfNarrowNoSw (access : SyncScope) (a b : Bool) :
    ¬ drfNarrowScoped.scopedSw access a b := by
  intro hs
  rcases hs with ⟨hsw, _⟩
  unfold Graph.sw at hsw
  rcases hsw with ⟨w, x, r, _, _, hrf, _, _, _⟩
  change False at hrf
  exact hrf

private theorem drfNarrowNoHb (access : SyncScope) (a b : Bool) :
    ¬ drfNarrowScoped.hb access a b := by
  intro h
  change Relation.TransGen (drfNarrowScoped.hbStep access) a b at h
  induction h with
  | single hst =>
      unfold ScopedGraph.hbStep at hst
      rcases hst with hpo | hsw
      · change False at hpo
        exact hpo
      · exact drfNarrowNoSw access _ _ hsw
  | tail _ _ ih => exact ih

/-- The wide-scope race-free execution exists: an all-read graph is
    trivially race-free under the system scope. -/
def ScopedDrfScErfuellbarAussage : Prop :=
  ∃ (S : ScopedGraph Bool Nat Nat) (access : SyncScope),
    (∀ a b, scopeLe (commonScope (S.scope a) (S.scope b)) access) ∧
    S.raceFreeFor access

theorem scopedDrfSc_erfuellbar : ScopedDrfScErfuellbarAussage := by
  refine ⟨drfFreeScoped, .system, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;>
      simp only [drfFreeScoped, scopeLe, commonScope, scopeRank, if_true,
        Nat.le_refl]
  · intro a b hconf
    have hlab : ∀ e : Bool, drfFreeScoped.project.lab e =
        (⟨.lesen, 7, .rlx, 0, 0⟩ : Etikett Nat Nat) := fun e => rfl
    simp only [ScopedGraph.conflict, Graph.schreibt, hlab, Art.schreibt,
      false_and, and_false, or_false] at hconf

/-- The refused counterprogram: an unordered conflicting pair under a
    too-narrow scope is not race-free, so the checker refuses it. -/
def ScopedDrfScRefusedAussage : Prop :=
  ∃ (S : ScopedGraph Bool Nat Nat) (access : SyncScope) (a b : Bool),
    S.conflict a b ∧
    ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access ∧
    ¬ S.hb access a b ∧ ¬ S.hb access b a ∧ ¬ S.raceFreeFor access

theorem scopedDrfSc_refused : ScopedDrfScRefusedAussage := by
  have hlabFalse : drfNarrowScoped.project.lab false =
      (⟨.schreiben, 7, .ra, 0, 1⟩ : Etikett Nat Nat) := rfl
  have hlabTrue : drfNarrowScoped.project.lab true =
      (⟨.lesen, 7, .ra, 1, 0⟩ : Etikett Nat Nat) := rfl
  have hconf : drfNarrowScoped.conflict false true := by
    refine ⟨by decide, rfl, ?_⟩
    left
    refine ⟨?_, ?_⟩
    · simp only [Graph.schreibt, hlabFalse, Art.schreibt]
    · simp only [Graph.liest, hlabTrue, Art.liest, true_or]
  have hnarrow : ¬ scopeLe
      (commonScope (drfNarrowScoped.scope false)
        (drfNarrowScoped.scope true)) .subgroup := by
    unfold scopeLe commonScope
    simp only [drfNarrowScoped, scopeRank, if_true, Nat.le_refl]
    change ¬ (3 ≤ 0)
    omega
  have hnoab : ¬ drfNarrowScoped.hb .subgroup false true :=
    drfNarrowNoHb .subgroup false true
  have hnoba : ¬ drfNarrowScoped.hb .subgroup true false :=
    drfNarrowNoHb .subgroup true false
  exact ⟨drfNarrowScoped, .subgroup, false, true, hconf, hnarrow, hnoab,
    hnoba,
    scopedRaceRefusal drfNarrowScoped .subgroup false true hnarrow hconf
      hnoab hnoba⟩

end Gabbro.Core.Ast.LowLevel.AccelRuns
