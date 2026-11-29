module

public import Core.Ast.LowLevel.Accel.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Accel

open Gabbro.Core.Speicher

theorem scopeLe_refl (a : SyncScope) : scopeLe a a := by
  simp only [scopeLe, Nat.le_refl]

theorem scopeLe_trans {a b c : SyncScope} (h1 : scopeLe a b) (h2 : scopeLe b c) :
    scopeLe a c := by
  unfold scopeLe at *
  omega

theorem commonScope_rank (a b : SyncScope) :
    scopeRank (commonScope a b) = min (scopeRank a) (scopeRank b) := by
  unfold commonScope
  by_cases h : scopeRank a ≤ scopeRank b
  · simp only [h, if_true, Nat.min_eq_left h]
  · have h' : scopeRank b ≤ scopeRank a := by omega
    simp only [h, if_false, Nat.min_eq_right h']

theorem commonScope_comm (a b : SyncScope) : commonScope a b = commonScope b a := by
  cases a <;> cases b <;> rfl

theorem scopeLe_common_left (a b : SyncScope) : scopeLe (commonScope a b) a := by
  unfold scopeLe commonScope
  by_cases h : scopeRank a ≤ scopeRank b
  · simp only [h, if_true, Nat.le_refl]
  · simp only [h, if_false]
    omega

theorem scopeLe_common_right (a b : SyncScope) : scopeLe (commonScope a b) b := by
  unfold scopeLe commonScope
  by_cases h : scopeRank a ≤ scopeRank b
  · simp only [h, if_true]
  · simp only [h, if_false, Nat.le_refl]

theorem not_scopeLe_common_iff (a b c : SyncScope) :
    ¬ scopeLe (commonScope a b) c ↔ ¬ scopeLe a c ∧ ¬ scopeLe b c := by
  unfold scopeLe
  rw [commonScope_rank, min_le_iff]
  simp only [not_or]

def ScopeLatticeAussage : Prop :=
  (∀ a, scopeLe a a) ∧
  (∀ a b c, scopeLe a b → scopeLe b c → scopeLe a c) ∧
  (∀ a b, scopeLe (commonScope a b) a ∧ scopeLe (commonScope a b) b) ∧
  ∀ a b, commonScope a b = commonScope b a

theorem scopeLattice : ScopeLatticeAussage := by
  refine ⟨scopeLe_refl, ?_, ?_, commonScope_comm⟩
  · intro a b c h1 h2
    exact scopeLe_trans h1 h2
  · intro a b
    exact ⟨scopeLe_common_left a b, scopeLe_common_right a b⟩

/-- A scoped atomic whose scope contains the meet of the two actors' scopes
    has exactly the synchronises-with relation of the RC11 atomic. -/
def ScopedSwWideAussage : Prop :=
  ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E),
    scopeLe (commonScope (S.scope a) (S.scope b)) access →
      (S.scopedSw access a b ↔ S.project.sw a b)

theorem scopedSwWideDirect {E Ort Wert : Type} (S : ScopedGraph E Ort Wert)
    (access : SyncScope) (a b : E)
    (h : scopeLe (commonScope (S.scope a) (S.scope b)) access) :
    S.scopedSw access a b ↔ S.project.sw a b := by
  simp only [ScopedGraph.scopedSw, h, true_and, and_true]

theorem scopedSwWide : ScopedSwWideAussage := by
  change ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E),
    scopeLe (commonScope (S.scope a) (S.scope b)) access →
      (S.scopedSw access a b ↔ S.project.sw a b)
  exact fun {E Ort Wert} S access a b h => scopedSwWideDirect S access a b h

/-- A scope narrower than the meet of the actors creates no synchronisation
    in either direction. -/
def ScopedSwNarrowAussage : Prop :=
  ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E),
    ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access →
      ¬ S.scopedSw access a b ∧ ¬ S.scopedSw access b a

theorem scopedSwNarrow : ScopedSwNarrowAussage := by
  intro E Ort Wert S access a b hnarrow
  constructor
  · intro hs
    exact hnarrow hs.2
  · intro hs
    have hs2 : scopeLe (commonScope (S.scope a) (S.scope b)) access := by
      have hs' := hs.2
      rw [commonScope_comm (S.scope b) (S.scope a)] at hs'
      exact hs'
    exact hnarrow hs2

def ScopedHbStepAussage : Prop :=
  ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E),
    (∀ x y, scopeLe (commonScope (S.scope x) (S.scope y)) access) →
      (S.hbStep access a b ↔ S.project.hbSchritt a b)

theorem scopedHbStep : ScopedHbStepAussage := by
  intro E Ort Wert S access a b hAll
  unfold ScopedGraph.hbStep Graph.hbSchritt
  constructor
  · intro h
    rcases h with hp | hs
    · exact Or.inl hp
    · exact Or.inr ((scopedSwWideDirect S access a b (hAll a b)).1 hs)
  · intro h
    rcases h with hp | hs
    · exact Or.inl hp
    · exact Or.inr ((scopedSwWideDirect S access a b (hAll a b)).2 hs)

/-- Embedding: with a scope wide enough for every pair of events, scoped
    happens-before and the RC11 happens-before of the projected graph agree. -/
def ScopedHbEmbeddingAussage : Prop :=
  ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope),
    (∀ a b, scopeLe (commonScope (S.scope a) (S.scope b)) access) →
      ∀ a b, S.hb access a b ↔ S.project.hb a b

theorem scopedHbEmbedding : ScopedHbEmbeddingAussage := by
  intro E Ort Wert S access hAll a b
  constructor
  · intro h
    change Relation.TransGen (S.hbStep access) a b at h
    change Relation.TransGen S.project.hbSchritt a b
    induction h with
    | single hst =>
        exact Relation.TransGen.single ((scopedHbStep S access _ _ hAll).1 hst)
    | tail _ hstep ih =>
        exact Relation.TransGen.tail ih ((scopedHbStep S access _ _ hAll).1 hstep)
  · intro h
    change Relation.TransGen S.project.hbSchritt a b at h
    change Relation.TransGen (S.hbStep access) a b
    induction h with
    | single hst =>
        exact Relation.TransGen.single ((scopedHbStep S access _ _ hAll).2 hst)
    | tail _ hstep ih =>
        exact Relation.TransGen.tail ih ((scopedHbStep S access _ _ hAll).2 hstep)

/-- With no happens-before order and a too-narrow scope, race freedom is
    undecided: the checker refuses the access as non-atomic for races. -/
def ScopedRaceRefusalAussage : Prop :=
  ∀ {E Ort Wert : Type} (S : ScopedGraph E Ort Wert) (access : SyncScope) (a b : E),
    ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access →
    S.conflict a b → ¬ S.hb access a b → ¬ S.hb access b a →
      ¬ S.raceFreeFor access

theorem scopedRaceRefusal : ScopedRaceRefusalAussage := by
  intro E Ort Wert S access a b hnarrow hconf hnoab hnoba hrf
  rcases hrf a b hconf with h1 | h2 | hat
  · exact hnoab h1
  · exact hnoba h2
  · exact ((not_scopeLe_common_iff (S.scope a) (S.scope b) access).1 hnarrow).1 hat.1.2

private def exampleScoped : ScopedGraph Bool Nat Nat :=
  { base :=
      { lab := fun e => match e with
          | false => ⟨.schreiben, 7, .ra, 0, 1⟩
          | true => ⟨.lesen, 7, .ra, 1, 0⟩
        po := fun a b => a = false ∧ b = true
        rf := fun w r => w = false ∧ r = true
        mo := fun _ _ => False }
    scope := fun _ => .system }

private theorem exampleLabFalse : exampleScoped.project.lab false =
    ⟨.schreiben, 7, .ra, 0, 1⟩ := rfl

private theorem exampleLabTrue : exampleScoped.project.lab true =
    ⟨.lesen, 7, .ra, 1, 0⟩ := rfl

private theorem exampleScopedSw : exampleScoped.project.sw false true := by
  change ∃ w x r : Bool,
    exampleScoped.project.FreigabeKopf false w ∧ exampleScoped.project.Rs w x ∧
    exampleScoped.project.rf x r ∧ (exampleScoped.project.modus r).atomar ∧
    exampleScoped.project.liest r ∧ exampleScoped.project.ErwerbSchwanz r true
  refine ⟨false, false, true, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [exampleLabFalse, Graph.schreibt, Art.schreibt]
    · simp only [exampleLabFalse, Graph.modus, Modus.stark]
  · exact Graph.Rs.selbst (G := exampleScoped.project)
      (by simp only [exampleLabFalse, Graph.schreibt, Art.schreibt])
      (by simp only [exampleLabFalse, Graph.modus, Modus.atomar])
  · exact ⟨rfl, rfl⟩
  · simp only [exampleLabTrue, Graph.modus, Modus.atomar]
  · simp only [exampleLabTrue, Graph.liest, Art.liest]
  · left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [exampleLabTrue, Graph.liest, Art.liest]
    · simp only [exampleLabTrue, Graph.modus, Modus.stark]

/-- A concrete wide-scope execution: the scoped atomic has the RC11 sw, so the
    embedding premise is jointly satisfiable. No compiler run is involved. -/
def ScopedAtomicSatisfiableAussage : Prop :=
  ∃ (S : ScopedGraph Bool Nat Nat) (access : SyncScope) (a b : Bool),
    S.scope a = .system ∧ S.scope b = .system ∧
    (∀ x y, scopeLe (commonScope (S.scope x) (S.scope y)) access) ∧
    S.project.sw a b ∧ S.scopedSw access a b

theorem scopedAtomicSatisfiable : ScopedAtomicSatisfiableAussage := by
  refine ⟨exampleScoped, .system, false, true, rfl, rfl, ?_, exampleScopedSw, ?_⟩
  · intro x y
    cases x <;> cases y <;>
      simp only [exampleScoped, scopeLe, commonScope, scopeRank, if_true, Nat.le_refl]
  · refine ⟨exampleScopedSw, ?_⟩
    simp only [exampleScoped, scopeLe, commonScope, scopeRank, if_true, Nat.le_refl]

private def narrowScoped : ScopedGraph Bool Nat Nat :=
  { base :=
      { lab := fun e => match e with
          | false => ⟨.schreiben, 7, .ra, 0, 1⟩
          | true => ⟨.lesen, 7, .ra, 1, 0⟩
        po := fun _ _ => False
        rf := fun _ _ => False
        mo := fun _ _ => False }
    scope := fun _ => .system }

private theorem narrowLabFalse : narrowScoped.project.lab false =
    ⟨.schreiben, 7, .ra, 0, 1⟩ := rfl

private theorem narrowLabTrue : narrowScoped.project.lab true =
    ⟨.lesen, 7, .ra, 1, 0⟩ := rfl

private theorem narrowScopedNoSw (access : SyncScope) (a b : Bool) :
    ¬ narrowScoped.scopedSw access a b := by
  intro hs
  rcases hs with ⟨hsw, _⟩
  unfold Graph.sw at hsw
  rcases hsw with ⟨w, x, r, _, _, hrf, _, _, _⟩
  change False at hrf
  exact hrf

private theorem narrowScopedNoHb (access : SyncScope) (a b : Bool) :
    ¬ narrowScoped.hb access a b := by
  intro h
  change Relation.TransGen (narrowScoped.hbStep access) a b at h
  induction h with
  | single hst =>
      unfold ScopedGraph.hbStep at hst
      rcases hst with hpo | hsw
      · change False at hpo
        exact hpo
      · exact narrowScopedNoSw access _ _ hsw
  | tail hst hrest ih => exact ih

/-- A concrete too-narrow scope with an unordered conflicting access: the
    refusal premise is jointly satisfiable. -/
def ScopedNarrowSatisfiableAussage : Prop :=
  ∃ (S : ScopedGraph Bool Nat Nat) (access : SyncScope) (a b : Bool),
    S.conflict a b ∧ ¬ scopeLe (commonScope (S.scope a) (S.scope b)) access ∧
    ¬ S.hb access a b ∧ ¬ S.hb access b a

theorem scopedNarrowSatisfiable : ScopedNarrowSatisfiableAussage := by
  refine ⟨narrowScoped, .subgroup, false, true, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, rfl, ?_⟩
    left
    refine ⟨?_, ?_⟩
    · simp only [narrowLabFalse, Graph.schreibt, Art.schreibt]
    · simp only [narrowLabTrue, Graph.liest, Art.liest, true_or]
  · unfold scopeLe commonScope
    simp only [narrowScoped, scopeRank, if_true, Nat.le_refl]
    change ¬ (3 ≤ 0)
    omega
  · exact narrowScopedNoHb .subgroup false true
  · exact narrowScopedNoHb .subgroup true false

def ScopedAtomicAussage : Prop :=
  ScopeLatticeAussage ∧ ScopedSwWideAussage ∧ ScopedSwNarrowAussage ∧
    ScopedHbStepAussage ∧ ScopedHbEmbeddingAussage ∧ ScopedRaceRefusalAussage ∧
    ScopedAtomicSatisfiableAussage ∧ ScopedNarrowSatisfiableAussage ∧
    ScopedAtomicPflichtAussage

theorem scopedAtomic_aussage : ScopedAtomicAussage := by
  exact ⟨scopeLattice, scopedSwWide, scopedSwNarrow, scopedHbStep, scopedHbEmbedding,
    scopedRaceRefusal, scopedAtomicSatisfiable, scopedNarrowSatisfiable, scopedSwWide⟩

end Gabbro.Core.Ast.LowLevel.Accel
