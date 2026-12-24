module

public import Core.Trusted.Proofs.Memory.Litmus.ScB
public import Core.Trusted.Proofs.Memory.Litmus.AllowB
public import Core.Trusted.Platform.DevicesSoc
import Init.Omega

/-
  The premises of the forbidden shapes of machine B are met together: for each one an execution of its memory at every
  order of the accesses, the sequentially consistent ones included, in which each read finds the last write. And the
  raise of an interrupt with and without row 45.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

variable (dur : Option (Nat × Nat)) (img : Nat → Nat)

/-- A list of accesses, and at most the creation of a device word at its start, in which each read finds the last write
    of its word before it, or the start word if there is none, is an execution of the memory of B: the list in order. -/
theorem memory_seq {es : List Ev} (S : Small es)
    (hr : ∀ (j : Nat) c k l o v rf, es[j]? = some (acc c k l o v rf) → k ≠ .write → (match rf with
      | none => (k = .read → v = start dur img l) ∧ ∀ u, Sets es u l → ¬ u < j
      | some w => w < j ∧ (∃ c' k' o' v' rf', es[w]? = some (acc c' k' l o' v' rf') ∧ k'.writes = true ∧
          (k = .read → v = v')) ∧ ∀ u, Sets es u l → w < u → ¬ u < j)) : Memory (run es dur img) := by
  have fw : ∀ {i j}, Hb (run es dur img) i j → i < j := fun h => hb_forward _ _ _ _ _ h
  refine memory_of S (fun j c k l o v rf hj hk => ?_) fun j c k l o v rf hj hk _ u hu hl => ?_
  · have h := hr j c k l o v rf hj hk
    cases rf with
    | none => exact ⟨h.1, fun u h1 h2 => h.2 u h1 (fw h2)⟩
    | some w => exact ⟨h.1, h.2.1, fun u h1 h2 h3 => h.2.2 u h1 (fw h2) (fw h3)⟩
  · have h := hr j c k l o v rf hj hk
    cases rf with
    | none => exact (h.2 u (.inl hu) hl).elim
    | some w => exact ⟨w, rfl, Nat.le_of_not_lt fun h1 => h.2.2 u (.inl hu) h1 hl⟩

variable {c d : Ctx} {X Y D : Loc} {o₁ o₂ o₃ o₄ : Order} {v w : Nat}

/-- Context `c` writes `X` and the flag `Y`, `d` reads both new words: the premises of `messagePassing`. -/
theorem messagePassing_erfuellbar (hX : X ≠ Y) : Memory (run [acc c .write X o₁ v none, acc c .write Y o₂ w none,
    acc d .read Y o₃ w (some 1), acc d .read X o₄ v (some 0)] dur img) := by
  refine memory_seq dur img (fun i e h => ?_) fun j c' k l o v₁ rf hj hk => ?_
  · match i, h with
    | 0, h | 1, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
    | 2, h | 3, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
    | n + 4, h => cases h
  · match j, hj with
    | 0, hj | 1, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 4, hj => cases hj
    | 2, hj =>
      cases hj
      exact ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u _ _ _ => by omega⟩
    | 3, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u hu h1 h2 => ?_⟩
      match u, hu with
      | 0, _ | n + 3, _ => omega
      | 1, .inl ⟨_, _, _, _, _, h3, _⟩ =>
        cases h3
        exact hX rfl
      | 2, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        cases h4
      | 1, .inr ⟨_, h3⟩ | 2, .inr ⟨_, h3⟩ => cases h3

/-- Context `c` writes `X` and a word of the device, `d` reads both new words: the premises of `deviceHandover`. -/
theorem deviceHandover_erfuellbar (hX : X ≠ D) (hD : D < 2 ^ 64) : Memory (run [reg c D, acc c .write X o₁ v none,
    acc c .write D o₂ w none, acc d .read D o₃ w (some 2), acc d .read X o₄ v (some 1)] dur img) := by
  refine memory_seq dur img (fun i e h => ?_) fun j c' k l o v₁ rf hj hk => ?_
  · match i, h with
    | 0, h =>
      cases h
      exact .inr ⟨rfl, _, _, hD, rfl⟩
    | 1, h | 2, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
    | 3, h | 4, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
    | n + 5, h => cases h
  · match j, hj with
    | 1, hj | 2, hj =>
      cases hj
      exact (hk rfl).elim
    | 0, hj | n + 5, hj => cases hj
    | 3, hj =>
      cases hj
      exact ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u _ _ _ => by omega⟩
    | 4, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u hu h1 h2 => ?_⟩
      match u, hu with
      | 0, _ | 1, _ | n + 4, _ => omega
      | 2, .inl ⟨_, _, _, _, _, h3, _⟩ =>
        cases h3
        exact hX rfl
      | 3, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        cases h4
      | 2, .inr ⟨_, h3⟩ | 3, .inr ⟨_, h3⟩ => cases h3

/-- Two contexts write a word each and read the other's, one finds the old word: the premises of `storeBuffering`. -/
theorem storeBuffering_erfuellbar (hX : X ≠ Y) : Memory (run [acc c .write X o₁ v none,
    acc c .read Y o₂ (start dur img Y) none, acc d .write Y o₃ w none, acc d .read X o₄ v (some 0)] dur img) := by
  refine memory_seq dur img (fun i e h => ?_) fun j c' k l o v₁ rf hj hk => ?_
  · match i, h with
    | 0, h | 2, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
    | 1, h | 3, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
    | n + 4, h => cases h
  · match j, hj with
    | 0, hj | 2, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 4, hj => cases hj
    | 1, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h2 => ?_⟩
      match u, hu with
      | 0, .inl ⟨_, _, _, _, _, h3, _⟩ =>
        cases h3
        exact hX rfl
      | 0, .inr ⟨_, h3⟩ => cases h3
      | n + 1, _ => omega
    | 3, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u hu h1 h2 => ?_⟩
      match u, hu with
      | 0, _ | n + 3, _ => omega
      | 1, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        cases h4
      | 2, .inl ⟨_, _, _, _, _, h3, _⟩ =>
        cases h3
        exact hX rfl
      | 1, .inr ⟨_, h3⟩ | 2, .inr ⟨_, h3⟩ => cases h3

/-- Two read-modify-writes of one word, one after the other: the premises of `twoRmw`. -/
theorem twoRmw_erfuellbar :
    Memory (run [acc c .rmw X o₁ v none, acc d .rmw X o₂ w (some 0)] dur img) := by
  refine memory_seq dur img (fun i e h => ?_) fun j c' k l o v₁ rf hj hk => ?_
  · match i, h with
    | 0, h | 1, h =>
      cases h
      exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
    | n + 2, h => cases h
  · match j, hj with
    | 0, hj =>
      cases hj
      exact ⟨nofun, fun u _ h => Nat.not_lt_zero u h⟩
    | 1, hj =>
      cases hj
      exact ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, nofun⟩, fun u _ _ _ => by omega⟩
    | n + 2, hj => cases hj

/-- With row 45 the raise of an interrupt stands ahead of itself in the order of the device: it is the device write of
    `deviceHandover`, `p = i₂`. -/
theorem raise_ahead {x : Execution} {i : Nat} {e : Event} (h : e.order = Gabbro.Core.LibAB.raiseOrder true) :
    x.Ahead i i e :=
  .inl ⟨rfl, h⟩

/-- **The raise of an interrupt without row 45**: whoever takes the interrupt, at whatever order, may find the old word
    where the device wrote its data before. -/
theorem raise_unordered {p o' p' : Order} (hc : c ≠ d) (hX : X ≠ D) (hD : D < 2 ^ 64) (hp : p' ≠ .sc) :
    Memory (run (staleDevice dur img c d X D p (Gabbro.Core.LibAB.raiseOrder false) o' p' v w) dur img) :=
  staleDevice_memory dur img hc hX hD (.inl fun h => by cases h) hp

end Gabbro.Core.Axiomatic.Litmus
