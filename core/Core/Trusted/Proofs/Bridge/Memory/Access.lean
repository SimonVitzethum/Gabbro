module

public import Core.Trusted.Proofs.Bridge.Memory.CellInv2

/-
  Every access of an admitted run lies in a cell its own context allocated, of the generation of its
  handle and of a kind other than key. With the correspondence of cells this gives spatial safety,
  disjoint allocations and race freedom of the reading.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv optAllB_sound)

/-- Every access read so far lies in a non-key cell its context allocated, of its handle's generation. -/
def AccessInv (P : List Ev) : Prop :=
  ∀ (i : Nat) (h : Handle) (e : Ref.Event) (a : Option Nat) (dd : Nat), P[i]? = some (Ev.access h e a dd) →
    (e.kind.writes = true → h.write = true) ∧
    ∃ (n sz o l : Nat) (kd : CellKind) (pu du : Nat), P[n]? = some (Ev.alloc e.ctx h.base sz h.gen o l kd pu du) ∧
      kd ≠ .key ∧
      h.base ≤ e.loc ∧ e.loc < h.base + sz

/-- The cell correspondence together with `AccessInv`. -/
def MemInv : List Ev → Reader → Book → Prop := fun P rd k => CellInv P rd k ∧ AccessInv P

theorem event_access_full {rd : Reader} {r : Step} {h : Handle} {e : Ref.Event} {a : Option Nat} {dd : Nat}
    (heq : rd.event r = .access h e a dd) :
    ∃ c via ev ab, r = .access c via ev ab dd ∧ h = toHandle via ∧ e.loc = ev.loc ∧ e.kind = ev.kind ∧
      e.ctx = ev.ctx := by
  cases r with
  | access c via ev ab dur =>
      simp only [Reader.event, Ev.access.injEq] at heq
      obtain ⟨rfl, rfl, _, rfl⟩ := heq
      exact ⟨c, via, ev, ab, rfl, rfl, rfl, rfl, rfl⟩
  | _ => cases heq

theorem toKind_ne_key {k : Kind} (h : k ≠ .key) : toKind k ≠ .key := by
  cases k <;> first | exact absurd rfl h | (intro h'; cases h')

theorem memInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget MemInv := by
  intro P rd k r _ hm hb hg hadm
  obtain ⟨hc, ha⟩ := hm
  refine ⟨cellInv_step hc hb hg hadm, ?_⟩
  unfold AccessInv at ha ⊢
  intro i h e a dd hi
  rcases get_append_cases hi with ⟨_, hi'⟩ | ⟨_, heq⟩
  · obtain ⟨hw, n, sz, o, l, kd, pu, du, hn, hkd, hlo, hhi⟩ := ha i h e a dd hi'
    exact ⟨hw, n, sz, o, l, kd, pu, du, get_append_of_some hn, hkd, hlo, hhi⟩
  · obtain ⟨c, via, ev, ab, rfl, rfl, hloc, hkind, hctx⟩ := event_access_full heq.symm
    have hctxc : ev.ctx = c := adm_access hadm c via ev ab dd rfl
    obtain ⟨⟨hmem, cellU, hcU, _, hgen⟩, cell, hcell, hlo, hhi, hw⟩ := hg.1
    have hkey := hg.2.2.2.2.1 cell hcell
    obtain ⟨n, sz, g, o, l, kd, pu, du, hn⟩ := hc.creator c via hmem
    obtain ⟨cellX, hcX, hsz, hg', _, _, hkd, _⟩ := hc.ofEvent n c via.loc sz g o l pu du kd hn
    rw [hcell] at hcX
    cases hcX
    rw [hcU] at hcell
    cases hcell
    refine ⟨?_, n, sz, o, l, kd, pu, du, ?_, ?_, ?_, ?_⟩
    · rw [hkind]
      exact hw
    · rw [hctx, hctxc]
      show (P ++ [rd.event (.access c via ev ab dd)])[n]? = some (Ev.alloc c via.loc sz via.gen o l kd pu du)
      rw [hgen, hg']
      exact get_append_of_some hn
    · rw [← hkd]
      exact toKind_ne_key hkey
    · show via.loc ≤ e.loc
      rw [hloc]
      exact hlo
    · show e.loc < via.loc + sz
      rw [hloc, ← hsz]
      exact hhi

end Gabbro.Core.Bridge
