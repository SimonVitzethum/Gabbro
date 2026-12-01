module

public import Core.Trusted.Proofs.Bridge.Memory.Held

/-
  The correspondence between the cells of `Ref` and the allocation events read so far: every allocation
  event names the fields of a present cell and every present cell has its allocation event; a base is
  allocated once, allocations do not overlap, and every handle a context holds is of a cell the context
  allocated.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv optAllB_sound)

/-- Event `a` allocates `size` words at `b` for context `c`. -/
def AllocAt (P : List Ev) (a c b size : Nat) : Prop :=
  ∃ g o l kd pu du, P[a]? = some (Ev.alloc c b size g o l kd pu du)

/-- The cells of `Ref` correspond to the allocation events read so far. -/
structure CellInv (P : List Ev) (rd : Reader) (k : Book) : Prop where
  ofEvent : ∀ (a c b sz g o l pu du : Nat) (kd : CellKind), P[a]? = some (Ev.alloc c b sz g o l kd pu du) →
    ∃ cell, rd.state.cells b = some cell ∧ cell.size = sz ∧ cell.gen = g ∧ cell.owner = o ∧ cell.label = l ∧
      toKind cell.kind = kd ∧ cell.purpose = pu
  toEvent : ∀ (b : Loc) (cell : Cell), rd.state.cells b = some cell → ∃ a c du, a < P.length ∧
    P[a]? = some (Ev.alloc c b cell.size cell.gen cell.owner cell.label (toKind cell.kind) cell.purpose du)
  once : ∀ (a a' c c' b sz sz' : Nat), AllocAt P a c b sz → AllocAt P a' c' b sz' → a = a'
  disj : ∀ (a a' c c' b b' sz sz' : Nat), a ≠ a' → AllocAt P a c b sz → AllocAt P a' c' b' sz' →
    b + sz ≤ b' ∨ b' + sz' ≤ b
  creator : ∀ (x : Ctx) (cap : Cap), cap ∈ rd.state.held x → ∃ a sz, AllocAt P a x cap.loc sz

theorem allocAt_append {P : List Ev} {e : Ev} {a c b sz : Nat} (h : AllocAt P a c b sz) :
    AllocAt (P ++ [e]) a c b sz := by
  obtain ⟨g, o, l, kd, pu, du, h⟩ := h
  exact ⟨g, o, l, kd, pu, du, get_append_of_some h⟩

theorem event_eq_alloc {rd : Reader} {r : Step} {c b sz g o l pu du : Nat} {kd : CellKind}
    (h : rd.event r = Ev.alloc c b sz g o l kd pu du) :
    ∃ label kind purpose, r = .alloc c b sz label kind purpose du ∧ l = label ∧ kd = toKind kind ∧ pu = purpose ∧
      g = (rd.state.cells b).elim 0 (fun cell => cell.gen + 1) ∧ o = rd.state.dom c := by
  cases r with
  | alloc c0 b0 sz0 label kind purpose dur =>
      simp only [Reader.event, Ev.alloc.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨label, kind, purpose, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases h

/-- What acceptance says about an allocation: a fresh base that overlaps no earlier allocation. -/
theorem adm_alloc {k : Book} {s : State} {c base size label purpose dur : Nat} {kind : Kind}
    (h : admitted k s (.alloc c base size label kind purpose dur) = true) :
    base ∉ k.allocs ∧ (∀ b ∈ k.allocs, ∀ cell, s.cells b = some cell → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      0 < size := by
  have hs := adm_step h
  simp only [admittedStep, Bool.and_eq_true, List.all_eq_true] at hs
  exact ⟨holds_of_decide hs.1.2, fun b hb cell hc => holds_of_decide (optAllB_sound (hs.2 b hb) cell hc),
    holds_of_decide hs.1.1⟩

/-- What acceptance and the guarantees say about a grant: it stays with the context that holds it. -/
theorem adm_grant {k : Book} {s : State} {d0 : Nat} {budget : Domain → Option Nat} {r : Step}
    (h : admitted k s r = true) (hg : stepGuarantees d0 budget s r) :
    ∀ c d cp a, r = .grant c d cp a → c = d ∧ cp ∈ s.held c := by
  intro c d cp a hr
  subst hr
  have hs := adm_step h
  simp only [admittedStep, Bool.and_eq_true] at hs
  exact ⟨holds_of_decide hs.1, hg.2.2.2.2.2.2.1.1⟩

end Gabbro.Core.Bridge
