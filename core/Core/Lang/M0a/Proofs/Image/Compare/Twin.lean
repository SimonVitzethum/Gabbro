module

public import Core.Lang.M0a.Proofs.Image.Compare.Mate
public import Core.Lang.M0a.Proofs.Image.Compare.Reads
public import Core.Lang.M0a.Proofs.Image.Compare.Follow

/-
  The twin of a machine that runs an image (`Twins`): no thread of it has a store under way, its memory is what the
  threads of the first machine read, and its threads are alike in what the code still reads. It stands on any processor.
  A step of the first machine has to keep clear of what other threads have under way (`Suits`): a program without races
  does.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (bufOf bufOf_some bufOf_upd)

/-- Where an address of the code is reached knowing no more than `Fit` tells, all it reads is known. -/
structure Knows (img : S.SImage) (Fit : Nat → Know → Prop) : Prop where
  has : ∀ {a K i}, Fit a K → img.code a = some i → K.Has i (img.ann a)
  next : ∀ {a b K i}, Fit a K → img.code a = some i → b = a + 1 ∨ goes (i, img.ann a) = some b → Fit b (K.after i)
  start : Fit 0 .start

/-- Two threads at one place, alike in what is known there; the second has nothing under way. -/
structure Pair (Fit : Nat → Know → Prop) (K : Know) (t t' : S.Thread) : Prop where
  mate : Mate K t t'
  fit : Fit t.rip K
  buf : t'.buf = []

/-- What two machines have alike beside threads and memory. -/
structure Level (s s' : S.SState) : Prop where
  starts : s'.starts = s.starts
  mapped : s'.mapped = s.mapped
  offer : s'.offer = s.offer
  hist : s'.hist = s.hist
  still : s.stopping = []
  still' : s'.stopping = []
  flushing : s'.flushing = []

/-- `s'` is a twin of `s`. -/
structure Twins (Fit : Nat → Know → Prop) (s s' : S.SState) : Prop where
  slot : ∀ j, (s.threads j = none ∧ s'.threads j = none) ∨
    ∃ t t' K, s.threads j = some t ∧ s'.threads j = some t' ∧ Pair Fit K t t'
  reads : Reads (bufOf s) s.mem s'.mem
  level : Level s s'

/-- What a step has to be for the twin to follow it. -/
structure Suits (img : S.SImage) (os : S.Os) (Fit : Nat → Know → Prop) (s : S.SState) (e : S.SEv) : Prop where
  quiet : Mild e
  /-- No other thread has a store under way where an instruction loads or stores. -/
  apart : ∀ {k t i o}, e = .exec k t.rip → s.threads k = some t → img.code t.rip = some i → operandOf i = some o →
    ∀ j, j ≠ k → ∀ p ∈ bufOf s j, ∀ x, t.addr o ≤ x → x < t.addr o + 8 → ¬ Covers p x
  even : ∀ {k t l o r}, e = .exec k t.rip → s.threads k = some t → img.code t.rip = some (.locked l o r) →
    t.addr o % 8 = 0
  /-- No other thread has a store under way where the host maps memory, or where it reads. -/
  maps : ∀ {k n args r ps a len}, e = .call k n args r ps → os.maps n args r = some (a, len) →
    ∀ j, j ≠ k → ∀ p ∈ bufOf s j, ∀ x, a ≤ x → x < a + len → ¬ Covers p x
  sends : ∀ {k n args r ps a len}, e = .call k n args r ps → img.io.reads n args = some (a, len) →
    ∀ j, j ≠ k → ∀ p ∈ bufOf s j, ∀ x, a ≤ x → x < a + len → ¬ Covers p x
  stops : ∀ {k n args r ps}, e = .call k n args r ps → os.stops n args = none
  born : ∀ {k n args r ps a sp j}, e = .call k n args r ps → os.spawn s.hist n args = some (a, sp) →
    (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) → Fit a .start

variable {Fit : Nat → Know → Prop} {img : S.SImage} {os : S.Os} {hw hw' : S.SHw} {s s' s₁ s₁' : S.SState} {K : Know}
  {t t' t₁ t₁' : S.Thread} {e : S.SEv} {j k : Nat}

theorem Twins.at (h : Twins Fit s s') (hk : s.threads k = some t) :
    ∃ t' K, s'.threads k = some t' ∧ Pair Fit K t t' := by
  rcases h.slot k with ⟨h1, _⟩ | ⟨_, t', K, h1, h2, h3⟩
  · cases h1.symm.trans hk
  · cases h1.symm.trans hk
    exact ⟨t', K, h2, h3⟩

theorem Twins.isNone (h : Twins Fit s s') (j : Nat) : (s'.threads j).isNone = (s.threads j).isNone := by
  rcases h.slot j with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, _⟩ <;> rw [h1, h2] <;> rfl

theorem Twins.isSome (h : Twins Fit s s') (j : Nat) : (s'.threads j).isSome = (s.threads j).isSome := by
  rcases h.slot j with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, _⟩ <;> rw [h1, h2] <;> rfl

theorem Twins.all_done (h : Twins Fit s s') (j : Nat) :
    (s'.threads j).all S.Thread.done = (s.threads j).all S.Thread.done := by
  rcases h.slot j with ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, h3⟩ <;> rw [h1, h2]
  exact h3.mate.done

theorem Twins.awake (h : Twins Fit s s') : k ∉ s'.stopping.map Prod.fst := by
  rw [h.level.still']
  exact List.not_mem_nil

/-- One thread of both changes. -/
theorem Twins.slots (h : Twins Fit s s') (h1 : s₁.threads = fun j => if j = k then some t₁ else s.threads j)
    (h2 : s₁'.threads = fun j => if j = k then some t₁' else s'.threads j) (hp : Pair Fit K t₁ t₁') (j : Nat) :
    (s₁.threads j = none ∧ s₁'.threads j = none) ∨
      ∃ t t' K, s₁.threads j = some t ∧ s₁'.threads j = some t' ∧ Pair Fit K t t' := by
  rw [h1, h2]
  by_cases hj : j = k
  · exact .inr ⟨t₁, t₁', K, if_pos hj, if_pos hj, hp⟩
  · dsimp only
    rw [if_neg hj, if_neg hj]
    exact h.slot j

theorem bufOf_upd_ne (h1 : s₁.threads = fun j => if j = k then some t₁ else s.threads j) (hj : j ≠ k) :
    bufOf s₁ j = bufOf s j := by
  rw [bufOf, h1]
  dsimp only
  rw [if_neg hj]
  rfl

/-- A thread changes and buffers what it did. -/
theorem bufOf_kept (hk : s.threads k = some t) (h1 : s₁.threads = fun j => if j = k then some t₁ else s.threads j)
    (hb : t₁.buf = t.buf) (j : Nat) : bufOf s₁ j = bufOf s j := by
  by_cases hj : j = k
  · subst hj
    rw [bufOf_upd h1, bufOf_some hk, hb]
  · exact bufOf_upd_ne h1 hj

/-- Twins show the same at a step whose own record is the same. -/
theorem Twins.acts (h : Twins Fit s s') (hr : S.stepRecord img [(s', e)] 0 = S.stepRecord img [(s, e)] 0) (x : Nat) :
    actBy img x (s', e) = actBy img x (s, e) := by
  have h1 : ∀ j, S.STrace.ctx [(s', e)] img 0 j = S.STrace.ctx [(s, e)] img 0 j := fun j => by
    show (s'.threads j).bind (fun t => img.decl.ctxOf t.entry) = (s.threads j).bind fun t => img.decl.ctxOf t.entry
    rcases h.slot j with ⟨h2, h3⟩ | ⟨_, _, _, h2, h3, h4⟩ <;> rw [h2, h3]
    exact congrArg img.decl.ctxOf h4.mate.entry
  rw [actBy, actBy]
  simp only [h1, hr]
  rfl

/-- The operation of a step where twins stand. -/
theorem Pair.op (P : Pair Fit K t t') (hm : ∀ g ∈ markUses (img.ann t.rip), K.reg g = true) :
    ((img.ann t'.rip).map fun o => o.read t') = (img.ann t.rip).map fun o => o.read t := by
  rw [P.mate.rip]
  cases ha : img.ann t.rip with
  | none => rfl
  | some o =>
    rw [ha] at hm
    exact congrArg some (P.mate.mark hm)

/-- A step of the first machine that leaves its threads and what they see alone. -/
theorem Twins.idle (h : Twins Fit s s') (h1 : s₁.threads = s.threads) (h2 : s₁.mem = s.mem) (h3 : Level s₁ s') :
    Twins Fit s₁ s' :=
  ⟨by rw [h1]; exact h.slot, by rw [h2]; exact h.reads.same fun j => by rw [bufOf, h1]; rfl, h3⟩

end Gabbro.Core.Lang.M0a.OnS
