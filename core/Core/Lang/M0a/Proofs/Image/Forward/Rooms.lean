module

public import Core.Trusted.Proofs.Memory.Placement
public import Core.Lang.M0a.Proofs.Run.Covers
public import Core.Lang.M0a.Proofs.Image.Forward.Host

/-
  There is a place for the room an accepted program asks for: the rooms it holds have handles of their own, whose words
  the checker counted (`handles_of`, `room_fits`), so the placement of ranges of memory applies (`room_place`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Memory

/-- A list whose members are all values of `f` is the image of a list. -/
theorem from_list {α β : Type} {f : α → β} {q : α → Prop} : ∀ {l : List β}, (∀ c ∈ l, ∃ a, q a ∧ c = f a) →
    ∃ as : List α, l = as.map f ∧ ∀ a ∈ as, q a
  | [], _ => ⟨[], rfl, nofun⟩
  | c :: l, h => by
    obtain ⟨a, h1, h2⟩ := h c (.head _)
    obtain ⟨as, h3, h4⟩ := from_list fun d hd => h d (.tail _ hd)
    exact ⟨a :: as, by rw [List.map_cons, ← h2, ← h3], List.forall_mem_cons.mpr ⟨h1, h4⟩⟩

variable {I : Img} {P : Plan I} {M : Nat} {R : Regs} {B : Nat → Nat} {L : List (Nat × Nat)} {p : Pt}

/-- The words of a handle. -/
def wordsOf (R : Regs) (a : Nat) : Nat := ((R.arr a).getD []).length

/-- Every room has a handle of its own. -/
theorem handles_of (h : Holds P R B L p) : ∃ as : List Nat, as.Nodup ∧ L = as.map (fun a => (B a, wordsOf R a)) ∧
    ∀ a ∈ as, a < P.regs ∧ ∃ ws, R.arr a = some ws := by
  obtain ⟨as, h1, h2⟩ := from_list (f := fun a => (B a, wordsOf R a))
    (q := fun a => a < P.regs ∧ ∃ ws, R.arr a = some ws) fun c hc => by
      obtain ⟨a, ws, h1, h2⟩ := h.live c hc
      exact ⟨a, ⟨(h.cell a ws h1).is.1, ws, h1⟩, by rw [h2, wordsOf, h1]; rfl⟩
  refine ⟨as, ?_, h1, h2⟩
  have h3 : L.Nodup := h.off.imp_of_mem fun {c d} hc _ ho he => by
    subst he
    have := (h.rooms c hc).1
    rcases ho with ho | ho <;> omega
  rw [h1] at h3
  exact h3.of_map _

/-- The words of the rooms and those of a new one are within what the checker counted, and there are at most as many
    rooms as registers. -/
theorem room_fits (h : Holds P R B L p) {g s w : Nat} (hs : InHand M (.allocS g s w) R) :
    (L.map Prod.snd).sum + R.num w ≤ M ∧ L.length ≤ P.regs := by
  obtain ⟨as, h1, h2, h3⟩ := handles_of h
  obtain ⟨_, vs, x, h4, _, _, h5⟩ := hs
  constructor
  · have h6 : L.map Prod.snd = as.map (wordsOf R) := by rw [h2, List.map_map]; rfl
    rw [h6]
    refine Nat.le_trans (Nat.add_le_add (owned_sum (wordsOf R) vs x as h1 fun a ha => ?_) (le_wholePages _)) h5
    obtain ⟨_, ws, h7⟩ := h3 a ha
    obtain ⟨v, hv, n, l, h8, h9, h10⟩ := h4 a ws h7
    exact ⟨v, hv, n, l, h8, h9, by rw [wordsOf, h7]; exact h10⟩
  · rw [h2, List.length_map]
    have := (List.subperm_of_subset h1 fun a ha => List.mem_range.mpr (h3 a ha).1).length_le
    rwa [List.length_range] at this

theorem area_eq : areaOf 512 29 = 2 ^ 39 := Nat.eq_of_beq_eq_true rfl

/-- **There is a place for a new room**, behind what the program was loaded with, and in the range of the contract. -/
theorem room_place {n : Nat} {loaded : List (Nat × Nat)} (h : Memory.Placed 512 29 L)
    (h1 : (L.map Prod.snd).sum + n ≤ 2 ^ 38) (h2 : L.length < 2 ^ 30) (h3 : ∀ q ∈ loaded, q.1 + q.2 ≤ 2 ^ 42) :
    ∃ b, (∀ c ∈ L, Off (b, n) c) ∧ Can (bytes L ++ loaded) (some (.room b n)) ∧ Memory.Placed 512 29 ((b, n) :: L) := by
  obtain ⟨b, g1, g2, g3, g4, g5⟩ := h.place_below (P := 512) (w := 29) (n := n) (T := 2 ^ 44)
    (by rw [area_eq]; exact Nat.le_of_ble_eq_true rfl) (Nat.succ_pos 511)
    (Nat.le_trans h1 (Nat.le_of_ble_eq_true rfl)) h2
  rw [area_eq] at g2
  refine ⟨b, g4, ⟨⟨Nat.le_trans (Nat.le_of_ble_eq_true rfl) g2, g1, Nat.le_trans g3 (Nat.le_of_ble_eq_true rfl)⟩,
    fun q hq => ?_⟩, g5⟩
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
    show 8 * b + 8 * n ≤ 8 * c.1 ∨ 8 * c.1 + 8 * c.2 ≤ 8 * b
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact (g4 c hc).imp (Nat.mul_le_mul_left 8) (Nat.mul_le_mul_left 8)
  · exact .inr (Nat.le_trans (h3 q hq) (Nat.le_trans (m := 8 * 2 ^ 39) (Nat.le_of_ble_eq_true rfl)
      (Nat.mul_le_mul_left 8 g2)))

variable {u v : Mid} {e : Option Deed}

/-- A step without a new room leaves no room without a place. -/
theorem step_placed (h : u.Step e v) (he : ∀ b n, e ≠ some (.room b n)) (hp : Memory.Placed 512 29 u.rooms) :
    Memory.Placed 512 29 v.rooms := by
  cases h with
  | room => exact absurd rfl (he _ _)
  | drop => exact fun c hc => hp c (List.mem_of_mem_erase hc)
  | _ => exact hp

theorem deed_over {d : Deed} (h : u.Step (some d) v) : v.over = false := by cases h <;> rfl

end Gabbro.Core.Lang.M0a.OnS.Forward
