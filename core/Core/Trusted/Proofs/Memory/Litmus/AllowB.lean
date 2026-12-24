module

public import Core.Trusted.Proofs.Memory.Litmus.Build
import Init.Omega

/-
  Litmus outcomes machine B allows, each an execution of its memory (`Memory`) with free contexts, places, values, start
  words and orders: the old value behind a flag or a word of a device where one of the two orders is missing, store
  buffering, independent reads of independent writes, and two reads backwards. The orders each outcome leaves open are
  those `ForbidB` and `ScB` need.
-/

public section

namespace Gabbro.Core.Axiomatic.Litmus

open Gabbro.Core.Ref

variable (dur : Option (Nat × Nat)) (img : Nat → Nat)

/-- What `Takes` gives where one of the orders is missing in normal memory: nothing. -/
theorem no_order {o o' : Order} {P : Prop} (h : o.releases = false ∨ o'.acquires = false)
    (h' : (o.releases = true ∧ o'.acquires = true ∧ P) ∨ (o = .beforeDevice ∧ o' = .afterDevice)) : False := by
  rcases h' with ⟨h1, h2, -⟩ | ⟨rfl, rfl⟩
  · rw [h1, h2] at h
    rcases h with h | h <;> cases h
  · rcases h with h | h <;> cases h

section Message

variable {c d : Ctx} {X F : Loc} {p o o' p' : Order} {v w : Nat}

/-- Context `c` writes `X` and then the flag; `d` reads the new flag and then the old `X`. -/
@[expose] def stale (c d : Ctx) (X F : Loc) (p o o' p' : Order) (v w : Nat) : List Ev :=
  [acc c .write X p v none, acc c .write F o w none, acc d .read F o' w (some 1),
    acc d .read X p' (start dur img X) none]

theorem stale_small : Small (stale dur img c d X F p o o' p' v w) := by
  intro i e h
  match i, h with
  | 0, h | 1, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
  | 2, h | 3, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
  | n + 4, h => cases h

theorem stale_hb (hc : c ≠ d) (h : o.releases = false ∨ o'.acquires = false) {i j : Nat}
    (hb : Hb (run (stale dur img c d X F p o o' p' v w) dur img) i j) : i < j ∧ (j ≤ 1 ∨ 2 ≤ i) := by
  refine (stale_small dur img).hb (P := fun i j => i < j ∧ (j ≤ 1 ∨ 2 ≤ i)) (fun i j k h1 h2 => by omega) ?_ ?_ hb
  · intro i j a b hl ha hb hab
    refine ⟨hl, ?_⟩
    match i, j, ha, hb with
    | 0, 0, _, _ | 0, 1, _, _ | 1, 0, _, _ | 1, 1, _, _ => exact .inl (by omega)
    | 0, 2, ha, hb | 0, 3, ha, hb | 1, 2, ha, hb | 1, 3, ha, hb =>
      cases ha
      cases hb
      exact (hc hab).elim
    | i + 2, j, _, _ => exact .inr (by omega)
    | 0, j + 4, _, hb | 1, j + 4, _, hb => cases hb
  · rintro i j ⟨_, _, _, o₁, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
    match j, hb with
    | 0, hb | 1, hb | 3, hb | n + 4, hb => cases hb
    | 2, hb =>
      cases hb
      cases ha
      exact (no_order h ho).elim

/-- **Message passing with the old value** is an execution of B as soon as the flag is written without a releasing or
    read without an acquiring order. -/
theorem stale_memory (hc : c ≠ d) (hX : X ≠ F) (h : o.releases = false ∨ o'.acquires = false) (hp : p' ≠ .sc) :
    Memory (run (stale dur img c d X F p o o' p' v w) dur img) := by
  refine memory_of (stale_small dur img) (fun j c' k l o₁ v₁ rf hj hk => ?_) fun j c' k l o₁ v₁ rf hj hk ho u hu hl
      => ?_
  · match j, hj with
    | 0, hj | 1, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 4, hj => cases hj
    | 2, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u _ h1 h2 => ?_⟩
      have h3 := stale_hb dur img hc h h1
      have h4 := stale_hb dur img hc h h2
      omega
    | 3, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      have h2 := stale_hb dur img hc h h1
      match u, hu with
      | 0, _ | 1, _ => omega
      | 2, .inl ⟨_, _, _, _, _, h3, h4⟩ | 3, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        cases h4
      | 2, .inr ⟨_, h3⟩ | 3, .inr ⟨_, h3⟩ => cases h3
      | n + 4, _ => omega
  · match j, hj with
    | 0, hj | 1, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 4, hj => cases hj
    | 2, hj =>
      cases hj
      exact ⟨1, rfl, by omega⟩
    | 3, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (hp ho).elim
      · cases ho

/-- The accesses to `X` are not ordered; so with a plain one the execution has a race, and with atomic ones, also of the
    flag, it has none: the old value is an outcome of a program without a race. -/
theorem stale_race (hc : c ≠ d) (h : o.releases = false ∨ o'.acquires = false) :
    (p = .na ∨ p' = .na → ¬ RaceFree (run (stale dur img c d X F p o o' p' v w) dur img)) ∧
    (p.atomic = true → o.atomic = true → o'.atomic = true → p'.atomic = true →
      RaceFree (run (stale dur img c d X F p o o' p' v w) dur img)) := by
  refine ⟨fun hp => plainRace (i := 0) (j := 3) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ hc rfl (.inl rfl) rfl hp (fun h1 => ?_)
    fun h1 => ?_, fun h1 h2 h3 h4 => (stale_small dur img).raceFree fun j c' k l o₁ v₁ rf hj => ?_⟩
  · have := stale_hb dur img hc h h1
    omega
  · have := stale_hb dur img hc h h1
    omega
  · match j, hj with
    | 0, hj | 1, hj | 2, hj | 3, hj =>
      cases hj
      assumption
    | n + 4, hj => cases hj

end Message

section Device

variable {c d : Ctx} {X D : Loc} {p o o' p' : Order} {v w : Nat}

/-- Context `c` writes `X` and then a word of the device; `d` reads the new word of the device and then the old `X`. -/
@[expose] def staleDevice (c d : Ctx) (X D : Loc) (p o o' p' : Order) (v w : Nat) : List Ev :=
  [reg c D, acc c .write X p v none, acc c .write D o w none, acc d .read D o' w (some 2),
    acc d .read X p' (start dur img X) none]

theorem staleDevice_small (hD : D < 2 ^ 64) : Small (staleDevice dur img c d X D p o o' p' v w) := by
  intro i e h
  match i, h with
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

theorem staleDevice_hb (hc : c ≠ d) (hD : D < 2 ^ 64) (h : o ≠ .beforeDevice ∨ o' ≠ .afterDevice) {i j : Nat}
    (hb : Hb (run (staleDevice dur img c d X D p o o' p' v w) dur img) i j) : i < j ∧ (j ≤ 2 ∨ 3 ≤ i) := by
  refine (staleDevice_small dur img hD).hb (P := fun i j => i < j ∧ (j ≤ 2 ∨ 3 ≤ i)) (fun i j k h1 h2 => by omega)
    ?_ ?_ hb
  · intro i j a b hl ha hb hab
    refine ⟨hl, ?_⟩
    match i, j, ha, hb with
    | i, 0, _, _ | i, 1, _, _ | i, 2, _, _ => exact .inl (by omega)
    | 0, 3, ha, hb | 0, 4, ha, hb | 1, 3, ha, hb | 1, 4, ha, hb | 2, 3, ha, hb | 2, 4, ha, hb =>
      cases ha
      cases hb
      exact (hc hab).elim
    | i + 3, j, _, _ => exact .inr (by omega)
    | i, j + 5, _, hb => cases hb
  · rintro i j ⟨_, _, _, o₁, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
    match j, hb with
    | 0, hb | 1, hb | 2, hb | 4, hb | n + 5, hb => cases hb
    | 3, hb =>
      cases hb
      cases ha
      rcases ho with ⟨-, -, ho⟩ | ⟨h1, h2⟩
      · exact (ho ⟨0, _, _, _, _, _, _, _, _, by omega, .inl rfl⟩).elim
      · exact (h.elim (· h1) (· h2)).elim

/-- **A buffer handed over through a device without one of the two device orders**: the old value is an execution of B,
    whatever other orders the accesses have. The driver writes a doorbell, or the device its status, or the device
    raises an interrupt that does not keep the order of its writes (no row 45: `raiseOrder false`). -/
theorem staleDevice_memory (hc : c ≠ d) (hX : X ≠ D) (hD : D < 2 ^ 64) (h : o ≠ .beforeDevice ∨ o' ≠ .afterDevice)
    (hp : p' ≠ .sc) : Memory (run (staleDevice dur img c d X D p o o' p' v w) dur img) := by
  refine memory_of (staleDevice_small dur img hD) (fun j c' k l o₁ v₁ rf hj hk => ?_)
    fun j c' k l o₁ v₁ rf hj hk ho u hu hl => ?_
  · match j, hj with
    | 1, hj | 2, hj =>
      cases hj
      exact (hk rfl).elim
    | 0, hj | n + 5, hj => cases hj
    | 3, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u _ h1 h2 => ?_⟩
      have h3 := staleDevice_hb dur img hc hD h h1
      have h4 := staleDevice_hb dur img hc hD h h2
      omega
    | 4, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      have h2 := staleDevice_hb dur img hc hD h h1
      match u, hu with
      | 0, _ | 1, _ | 2, _ => omega
      | 3, .inl ⟨_, _, _, _, _, h3, h4⟩ | 4, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        cases h4
      | 3, .inr ⟨_, h3⟩ | 4, .inr ⟨_, h3⟩ => cases h3
      | n + 5, _ => omega
  · match j, hj with
    | 1, hj | 2, hj =>
      cases hj
      exact (hk rfl).elim
    | 0, hj | n + 5, hj => cases hj
    | 3, hj =>
      cases hj
      exact ⟨2, rfl, by omega⟩
    | 4, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (hp ho).elim
      · cases ho

/-- With a plain access of the buffer the missing order is a race with the device. -/
theorem staleDevice_race (hc : c ≠ d) (hD : D < 2 ^ 64) (h : o ≠ .beforeDevice ∨ o' ≠ .afterDevice)
    (hp : p = .na ∨ p' = .na) : ¬ RaceFree (run (staleDevice dur img c d X D p o o' p' v w) dur img) := by
  refine plainRace (i := 1) (j := 4) ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ hc rfl (.inl rfl) rfl hp (fun h1 => ?_) fun h1 => ?_ <;>
  · have := staleDevice_hb dur img hc hD h h1
    omega

end Device

section Buffering

variable {c d : Ctx} {X Y : Loc} {p₁ p₂ p₃ p₄ : Order} {v w : Nat}

/-- Two contexts write a word each and then read the old word of the other. -/
@[expose] def buffered (c d : Ctx) (X Y : Loc) (p₁ p₂ p₃ p₄ : Order) (v w : Nat) : List Ev :=
  [acc c .write X p₁ v none, acc c .read Y p₂ (start dur img Y) none, acc d .write Y p₃ w none,
    acc d .read X p₄ (start dur img X) none]

theorem buffered_small : Small (buffered dur img c d X Y p₁ p₂ p₃ p₄ v w) := by
  intro i e h
  match i, h with
  | 0, h | 2, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
  | 1, h | 3, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
  | n + 4, h => cases h

theorem buffered_hb (hc : c ≠ d) {i j : Nat} (hb : Hb (run (buffered dur img c d X Y p₁ p₂ p₃ p₄ v w) dur img) i j) :
    i < j ∧ (j ≤ 1 ∨ 2 ≤ i) := by
  refine (buffered_small dur img).hb (P := fun i j => i < j ∧ (j ≤ 1 ∨ 2 ≤ i)) (fun i j k h1 h2 => by omega) ?_ ?_ hb
  · intro i j a b hl ha hb hab
    refine ⟨hl, ?_⟩
    match i, j, ha, hb with
    | i, 0, _, _ | i, 1, _, _ => exact .inl (by omega)
    | 0, 2, ha, hb | 0, 3, ha, hb | 1, 2, ha, hb | 1, 3, ha, hb =>
      cases ha
      cases hb
      exact (hc hab).elim
    | i + 2, j, _, _ => exact .inr (by omega)
    | i, j + 4, _, hb => cases hb
  · rintro i j ⟨_, _, _, o₁, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
    match j, hb with
    | 0, hb | 1, hb | 2, hb | 3, hb | n + 4, hb => cases hb

/-- **Store buffering** is an execution of B where the two reads are not sequentially consistent. -/
theorem buffered_memory (hc : c ≠ d) (hX : X ≠ Y) (h₂ : p₂ ≠ .sc) (h₄ : p₄ ≠ .sc) :
    Memory (run (buffered dur img c d X Y p₁ p₂ p₃ p₄ v w) dur img) := by
  refine memory_of (buffered_small dur img) (fun j c' k l o₁ v₁ rf hj hk => ?_)
    fun j c' k l o₁ v₁ rf hj hk ho u hu hl => ?_
  · match j, hj with
    | 0, hj | 2, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 4, hj => cases hj
    | 1, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      have h2 := buffered_hb dur img hc h1
      match u, hu with
      | 0, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        exact hX rfl
      | 0, .inr ⟨_, h3⟩ => cases h3
      | n + 1, _ => omega
    | 3, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      have h2 := buffered_hb dur img hc h1
      match u, hu with
      | 0, _ | 1, _ => omega
      | 2, .inl ⟨_, _, _, _, _, h3, h4⟩ =>
        cases h3
        exact hX rfl
      | 2, .inr ⟨_, h3⟩ => cases h3
      | n + 3, _ => omega
  · match j, hj with
    | 0, hj | 2, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 4, hj => cases hj
    | 1, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (h₂ ho).elim
      · cases ho
    | 3, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (h₄ ho).elim
      · cases ho

end Buffering

section Coherence

variable {c d : Ctx} {X : Loc} {o o' o'' : Order} {v : Nat}

/-- Context `c` writes `X`; `d` reads the new word and then the old one. -/
@[expose] def backwards (c d : Ctx) (X : Loc) (o o' o'' : Order) (v : Nat) : List Ev :=
  [acc c .write X o v none, acc d .read X o' v (some 0), acc d .read X o'' (start dur img X) none]

theorem backwards_small : Small (backwards dur img c d X o o' o'' v) := by
  intro i e h
  match i, h with
  | 0, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩
  | 1, h | 2, h =>
    cases h
    exact .inl ⟨_, _, _, _, _, _, rfl, nofun⟩
  | n + 3, h => cases h

theorem backwards_hb (hc : c ≠ d) (h : o.releases = false ∨ o'.acquires = false) {i j : Nat}
    (hb : Hb (run (backwards dur img c d X o o' o'' v) dur img) i j) : i = 1 ∧ j = 2 := by
  refine (backwards_small dur img).hb (P := fun i j => i = 1 ∧ j = 2) (fun i j k h1 h2 => by omega) ?_ ?_ hb
  · intro i j a b hl ha hb hab
    match i, j, ha, hb with
    | i, 0, _, _ => omega
    | 0, 1, ha, hb | 0, 2, ha, hb =>
      cases ha
      cases hb
      exact (hc hab).elim
    | 1, 2, _, _ => exact ⟨rfl, rfl⟩
    | 1, 1, _, _ | i + 2, 1, _, _ | i + 2, 2, _, _ => omega
    | i, j + 3, _, hb => cases hb
  · rintro i j ⟨_, _, _, o₁, _, _, _, _, o₂, _, hl, ha, hb, -, ho⟩
    match j, hb with
    | 0, hb | 2, hb | n + 3, hb => cases hb
    | 1, hb =>
      cases hb
      cases ha
      exact (no_order h ho).elim

/-- **Two reads backwards**: without an order between the write and the first read, B lets the second read find the
  older
    word. No vendor's machine does this; B only promises less, so what is proved over it holds on all of them. -/
theorem backwards_memory (hc : c ≠ d) (h : o.releases = false ∨ o'.acquires = false) (h'' : o'' ≠ .sc) :
    Memory (run (backwards dur img c d X o o' o'' v) dur img) := by
  refine memory_of (backwards_small dur img) (fun j c' k l o₁ v₁ rf hj hk => ?_)
    fun j c' k l o₁ v₁ rf hj hk ho u hu hl => ?_
  · match j, hj with
    | 0, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 3, hj => cases hj
    | 1, hj =>
      cases hj
      refine ⟨by omega, ⟨_, _, _, _, _, rfl, rfl, fun _ => rfl⟩, fun u _ h1 _ => ?_⟩
      have h3 := backwards_hb dur img hc h h1
      omega
    | 2, hj =>
      cases hj
      refine ⟨fun _ => rfl, fun u hu h1 => ?_⟩
      obtain ⟨rfl, -⟩ := backwards_hb dur img hc h h1
      rcases hu with ⟨_, _, _, _, _, h3, h4⟩ | ⟨_, h3⟩
      · cases h3
        cases h4
      · cases h3
  · match j, hj with
    | 0, hj =>
      cases hj
      exact (hk rfl).elim
    | n + 3, hj => cases hj
    | 1, hj =>
      cases hj
      exact ⟨0, rfl, by omega⟩
    | 2, hj =>
      cases hj
      rcases ho with ho | ho
      · exact (h'' ho).elim
      · cases ho

end Coherence

end Gabbro.Core.Axiomatic.Litmus
