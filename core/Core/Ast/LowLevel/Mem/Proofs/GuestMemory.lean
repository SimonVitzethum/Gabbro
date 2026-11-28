module

public import Core.Ast.LowLevel.Mem.GuestMemory
public import Core.Ast.LowLevel.Mem.Proofs.VirtEntry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

theorem GuestByteBinding.inside {grants s c physical byte}
    (binding : GuestByteBinding grants s c physical byte) :
    ∃ grant, grants[(Nat.unpair byte).1]? = some grant ∧ grant.drin physical := by
  obtain ⟨grant, found, physicalEq, ⟨handle, held, _, _, _⟩, _⟩ := binding
  change guestByteHandle grants s c byte = some handle at held
  simp only [guestByteHandle, found, Option.bind_eq_bind, Option.bind_some] at held
  split at held
  · rename_i bounded
    have fits := bounded.1
    refine ⟨grant, found, ?_⟩
    simp only [Strecke.drin, physicalEq]
    omega
  · cases held

theorem GuestByteBinding.unique {grants s c physical first second}
    (disjoint : grants.Pairwise Strecke.getrennt)
    (left : GuestByteBinding grants s c physical first)
    (right : GuestByteBinding grants s c physical second) : first = second := by
  obtain ⟨g, gFound, gInside⟩ := left.inside
  obtain ⟨h, hFound, hInside⟩ := right.inside
  have slot : (Nat.unpair first).1 = (Nat.unpair second).1 := by
    by_contra distinct
    obtain ⟨i, gi⟩ := List.getElem?_eq_some_iff.mp gFound
    obtain ⟨j, hj⟩ := List.getElem?_eq_some_iff.mp hFound
    have separated : g.getrennt h := by
      rw [← gi, ← hj]
      by_cases order : (Nat.unpair first).1 < (Nat.unpair second).1
      · exact disjoint.rel_getElem_of_lt i j order
      · exact Strecke.getrennt_symm (disjoint.rel_getElem_of_lt j i (by omega))
    simp only [Strecke.getrennt] at separated
    simp only [Strecke.drin] at gInside hInside
    omega
  obtain ⟨leftGrant, leftFound, leftEq, _, _⟩ := left
  obtain ⟨rightGrant, rightFound, rightEq, _, _⟩ := right
  rw [slot, rightFound] at leftFound
  cases Option.some.inj leftFound
  have offset : (Nat.unpair first).2 = (Nat.unpair second).2 := by omega
  calc
    first = Nat.pair (Nat.unpair first).1 (Nat.unpair first).2 := (Nat.pair_unpair first).symm
    _ = Nat.pair (Nat.unpair second).1 (Nat.unpair second).2 := by rw [slot, offset]
    _ = second := Nat.pair_unpair second

private theorem singleton_locations {initial : Nat → UInt8} {c g next label events}
    (memory : Speicherfolge initial (.kontext c) g [label] events next) :
    ∀ event ∈ events, event.2.ort = label.ort := by
  intro event member
  cases memory with
  | cons initialization _ rest =>
    cases rest with
    | nil _ =>
      cases initialization <;> simp only [List.nil_append, List.cons_append, List.mem_cons,
        List.not_mem_nil, or_false] at member
      · cases member
        rfl
      · rcases member with rfl | rfl <;> rfl

/-- A committed guest byte action uses the current stage-two right and exactly one authorized
    graph location. The only additional graph event can be that location's initial write. -/
def GuestMemoryIsolationAussage : Prop :=
  ∀ {k h u grants t s c core slot config address access trace next},
    VirtUnitAussage k h u →
    GuestMemoryStep h u grants t s c core slot config address access trace next →
    ∃ space cell physical generation byte grant,
      (s.lokal c).spaces[slot]? = some space ∧ space.guestPhysical = true ∧
      space.abbildung (address / h.ziel.seitengranule) = some cell ∧ access.right ∈ cell.rights ∧
      physical = cell.frame * h.ziel.seitengranule + address % h.ziel.seitengranule ∧
      generation = cell.generation ∧
      (∀ other ∈ (s.lokal c).spaces, ¬ other.tabellen.drin physical) ∧
      grants[(Nat.unpair byte).1]? = some grant ∧ grant.drin physical ∧
      BoundVirtStep h u s c core slot config (.memory address access.right)
        (.translated physical generation) ∧
      GuestByteBinding grants s c physical byte ∧
      (grants.Pairwise Strecke.getrennt → ∀ other, GuestByteBinding grants s c physical other → other = byte) ∧
      trace.aussen = [] ∧ next = { s with graph := next.graph } ∧
      Speicherfolge s.initial (.kontext c) s.graph [access.label byte] trace.speicher next.graph ∧
      (∀ event ∈ trace.speicher, event.2.ort = byte)

theorem guestMemoryIsolation : GuestMemoryIsolationAussage := by
  intro k h u grants t s c core slot config address access trace next row step
  obtain ⟨physical, generation, byte, translated, binding, execute⟩ := step
  obtain ⟨space, cell, found, guest, hit, right, addressEq, current, _, outside⟩ :=
    (stageTwoIsolation k h u s c core slot config row).1 _ _ _ _ translated
  obtain ⟨grant, origin, inside⟩ := binding.inside
  obtain ⟨ext, frame, memory⟩ := GuestByteAccess.execute_iff.mp execute
  refine ⟨space, cell, physical, generation, byte, grant, found, guest, hit, right, addressEq, current,
    outside, origin, inside, translated, binding, fun disjoint _ other => other.unique disjoint binding,
    ext, frame, memory, ?_⟩
  intro event member
  have location : (access.label byte).ort = byte := by cases access <;> rfl
  exact (singleton_locations memory event member).trans location

end Gabbro.Core.Ast.LowLevel
