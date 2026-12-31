import UniqueTokens
import Collect
import Order
/-!
# A name finds its declaration

The declarations stand in a table whose places are numbers made from the letters of their names. Whatever numbers come
out, a name finds a declaration with the same letters if there is one, and nothing else.
-/
open Gab' Spec

theorem negative (l : List Int) {k : Int} (h : k < 0) : l[k]! = 0 := by
  show (if 0 ≤ k then l[k.toNat]? else none).getD default = 0
  rw [ite_eq_right (by omega)]; rfl

/-- Two tokens have the same letters. -/
structure SameName (T : Tables') (a b : Int) : Prop where
  few : a < Prog.desk.TOKENS ∧ b < Prog.desk.TOKENS
  order : T.start[a]! ≤ T.stop[a]! ∧ T.start[b]! ≤ T.stop[b]!
  inside : T.stop[a]! ≤ Prog.desk.BYTES ∧ T.stop[b]! ≤ Prog.desk.BYTES
  long : T.stop[a]! - T.start[a]! = T.stop[b]! - T.start[b]!
  letters : ∀ n : Nat, (n : Int) < T.stop[a]! - T.start[a]! → T.bytes[T.start[a]! + n]! = T.bytes[T.start[b]! + n]!

theorem same_iff (T : Tables') (a b : Int) : Prog.desk.same T a b = true ↔ SameName T a b := by
  unfold Prog.desk.same
  refine body_of (Q := fun y => y = true ↔ SameName T a b) ?_
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun g => by have := g.few; omega⟩, fun h1 => ?_⟩
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun g => by have := g.order; have := g.inside; omega⟩, fun h2 => ?_⟩
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun g => absurd g.long h⟩, fun h3 => ?_⟩
  refine next_of (fun _ => ∀ n : Nat, (n : Int) < T.stop[a]! - T.start[a]! → T.bytes[T.start[a]! + n]! = T.bytes[T.start[b]! + n]!)
    (eachFlow_wp (fun (i : Int) _ => ∀ n : Nat, (n : Int) < i → T.bytes[T.start[a]! + n]! = T.bytes[T.start[b]! + n]!)
      (fun n hn => by omega) ?_ fun _ h n hn => h n (by omega)) ?_
  · intro i _ i0 i1 ih
    rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun g => ?_⟩, fun h n hn => ?_⟩
    · have := g.letters i.toNat (by omega)
      rw [show ((i.toNat : Nat) : Int) = i by omega] at this
      exact absurd this h
    · by_cases h4 : (n : Int) = i
      · rw [h4]; exact Classical.not_not.mp h
      · exact ih n (by omega)
  · intro _ h
    exact ⟨fun _ => ⟨by omega, by omega, by omega, Classical.not_not.mp h3, h⟩, fun _ => rfl⟩

theorem SameName.symm {T : Tables'} {a b : Int} (h : SameName T a b) : SameName T b a :=
  ⟨h.few.symm, h.order.symm, h.inside.symm, h.long.symm, fun n hn => (h.letters n (by rw [h.long]; exact hn)).symm⟩

theorem SameName.trans {T : Tables'} {a b c : Int} (h : SameName T a b) (g : SameName T b c) : SameName T a c :=
  ⟨⟨h.few.1, g.few.2⟩, ⟨h.order.1, g.order.2⟩, ⟨h.inside.1, g.inside.2⟩, h.long.trans g.long,
    fun n hn => (h.letters n hn).trans (g.letters n (by rw [← h.long]; exact hn))⟩

/-- The number after the first `n` letters from `p` on. -/
def hashed (B : List Int) (h p : Int) : Nat → Int
  | 0 => h
  | n + 1 => Prog.«parse.names».letter (hashed B h p n) B[p + n]!

theorem further_eq (T : Tables') (h p q : Int) (hq : q ≤ Prog.desk.BYTES) :
    Prog.«parse.names».further T h p q = hashed T.bytes h p (q - p).toNat := by
  unfold Prog.«parse.names».further
  obtain ⟨letter, hf⟩ : ∃ f, f = Prog.«parse.names».letter := ⟨_, rfl⟩
  refine body_of (Q := fun y => y = hashed T.bytes h p (q - p).toNat) ?_
  refine next_of (fun x => x = hashed T.bytes h p (q - p).toNat) (eachFlow_wp (fun (i : Int) x => x = hashed T.bytes h p (i - p).toNat)
    (by rw [show (p - p).toNat = 0 by omega]; rfl) ?_ fun x hx => ?_) fun _ h => h
  · intro i x i0 i1 hx
    rw [wp_ite]; refine ⟨fun k => by omega, fun _ => ?_⟩
    show Prog.«parse.names».letter x T.bytes[i]! = _
    rw [hx, show (i + 1 - p).toNat = (i - p).toNat + 1 by omega]
    unfold hashed
    rw [show p + ((i - p).toNat : Int) = i by omega]
    cases (i - p).toNat <;> rfl
  · rw [hx, show (max p q - p).toNat = (q - p).toNat by omega]

theorem hashed_same {B : List Int} {h p q : Int} : ∀ n : Nat, (∀ j : Nat, j < n → B[p + j]! = B[q + j]!) → hashed B h p n = hashed B h q n
  | 0, _ => rfl
  | n + 1, g => by unfold hashed; rw [hashed_same n (fun j hj => g j (by omega)), g n (by omega)]

/-- The same letters have the same place. -/
theorem place_same {T : Tables'} {a b : Int} (h : SameName T a b) (f : Int) :
    Prog.«parse.names».place T f a = Prog.«parse.names».place T f b := by
  unfold Prog.«parse.names».place
  dsimp only
  rw [ite_eq_left h.few.1, ite_eq_left h.few.2, further_eq _ _ _ _ h.inside.1, further_eq _ _ _ _ h.inside.2, ← h.long,
    hashed_same _ fun j hj => h.letters j (by omega)]

theorem place_inside (T : Tables') (f a : Int) : 0 ≤ Prog.«parse.names».place T f a ∧ Prog.«parse.names».place T f a < Prog.desk.SLOTS := by
  unfold Prog.«parse.names».place
  refine body_of (Q := fun y => 0 ≤ y ∧ y < Prog.desk.SLOTS) ?_
  exact ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩

/-- `n` places further, and from the last place to the first. -/
def walk (p : Int) : Nat → Int
  | 0 => p
  | n + 1 => if walk p n + 1 = Prog.desk.SLOTS then 0 else walk p n + 1

theorem walk_inside {p : Int} (h : 0 ≤ p ∧ p < Prog.desk.SLOTS) : ∀ n, 0 ≤ walk p n ∧ walk p n < Prog.desk.SLOTS
  | 0 => h
  | n + 1 => by
    have ih := walk_inside h n
    unfold walk
    split
    · exact ⟨Int.le_refl 0, by decide⟩
    · omega

/-- Where the search for the name of declaration `k` starts. -/
def homeOf (T : Tables') (k : Int) : Int := Prog.«parse.names».place T T.file_of[k]! T.item[k]!

/-- The search from the place `p` gets to declaration `k`. -/
def Leads (slots : List Int) (p k : Int) : Prop :=
  ∃ n : Nat, (n : Int) < Prog.desk.SLOTS ∧ slots[walk p n]! = k + 1 ∧ ∀ j < n, slots[walk p j]! ≠ 0

/-- What is found is a declaration of this file with this name. -/
theorem of_file_sound {T : Tables'} (hs : ∀ a : Int, 0 ≤ T.slots[a]!) (f n : Int) : Prog.«parse.names».of_file T f n < Prog.desk.ITEMS →
    0 ≤ Prog.«parse.names».of_file T f n ∧ T.file_of[Prog.«parse.names».of_file T f n]! = f ∧
      SameName T T.item[Prog.«parse.names».of_file T f n]! n := by
  unfold Prog.«parse.names».of_file
  refine body_of (Q := fun y => y < Prog.desk.ITEMS → 0 ≤ y ∧ T.file_of[y]! = f ∧ SameName T T.item[y]! n) ?_
  refine next_of (fun _ => True) (eachFlow_wp (fun _ _ => True) trivial ?_ fun _ _ => trivial) fun _ _ h => by omega
  intro i a _ _ _
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => by omega, fun h1 => ?_⟩
  rw [wp_ite]; exact ⟨fun h _ => ⟨by have := hs a; omega, h.1, (same_iff _ _ _).mp h.2⟩, fun _ => trivial⟩

/-- If there is one, one is found. -/
theorem of_file_finds {T : Tables'} (hs : ∀ a : Int, 0 ≤ T.slots[a]! ∧ T.slots[a]! ≤ Prog.desk.ITEMS) {k n : Int} (hk : 0 ≤ k)
    (hl : Leads T.slots (homeOf T k) k) (h : SameName T T.item[k]! n) : Prog.«parse.names».of_file T T.file_of[k]! n < Prog.desk.ITEMS := by
  obtain ⟨m, h1, h2, h3⟩ := hl
  unfold homeOf at h2 h3
  rw [place_same h] at h2 h3
  unfold Prog.«parse.names».of_file
  generalize Prog.«parse.names».place T T.file_of[k]! n = p at h2 h3 ⊢
  refine body_of (Q := fun y => y < Prog.desk.ITEMS) ?_
  refine next_of (fun _ => False) (eachFlow_wp (fun (i : Int) a => i ≤ m ∧ a = walk p i.toNat) ⟨by omega, rfl⟩ ?_ fun _ h => by omega)
    fun _ h => h.elim
  intro i a i0 _ ⟨i1, ha⟩
  dsimp only
  subst ha
  have h4 := hs (walk p i.toNat)
  rw [wp_ite]; refine ⟨fun h5 => ?_, fun _ => ?_⟩
  · by_cases h6 : i = m
    · rw [h6, show ((m : Nat) : Int).toNat = m from rfl] at h5
      have h7 := hs (walk p m)
      rw [h2] at h5 h7
      omega
    · exact absurd (h5.resolve_right (by omega)) (h3 _ (by omega))
  rw [wp_ite]; refine ⟨fun _ => ?_, fun h5 => ?_⟩
  · show _ - 1 < _; omega
  · by_cases h6 : i = m
    · refine absurd ?_ h5
      rw [h6, show ((m : Nat) : Int).toNat = m from rfl, h2, show k + 1 - 1 = k by omega]
      exact ⟨rfl, (same_iff _ _ _).mpr h⟩
    · refine ⟨by omega, ?_⟩
      rw [show (i + 1).toNat = i.toNat + 1 by omega]; rfl

theorem enter_leads {T : Tables'} (hs : ∀ a : Int, 0 ≤ T.slots[a]! ∧ T.slots[a]! ≤ Prog.desk.ITEMS) {k : Int} (h0 : 0 ≤ k)
    (h1 : k < Prog.desk.ITEMS) : (Prog.«parse.names».enter T k).1 = .ok () → ∃ s, (Prog.«parse.names».enter T k).2 = T.set'slots s ∧
      (∀ a : Int, 0 ≤ s[a]! ∧ s[a]! ≤ Prog.desk.ITEMS) ∧ Leads s (homeOf T k) k ∧
      (∀ p j, 0 ≤ p ∧ p < Prog.desk.SLOTS → 0 ≤ j → Leads T.slots p j → Leads s p j) ∧ ∀ a : Int, s[a]! = T.slots[a]! ∨ s[a]! = k + 1 := by
  unfold Prog.«parse.names».enter homeOf
  dsimp only
  have hp := place_inside T T.file_of[k]! T.item[k]!
  generalize Prog.«parse.names».place T T.file_of[k]! T.item[k]! = p at hp ⊢
  refine body_of (Q := fun y : Except Failure Unit × Tables' => y.1 = .ok () → ∃ s, y.2 = T.set'slots s ∧
      (∀ a : Int, 0 ≤ s[a]! ∧ s[a]! ≤ Prog.desk.ITEMS) ∧ Leads s p k ∧
      (∀ q j, 0 ≤ q ∧ q < Prog.desk.SLOTS → 0 ≤ j → Leads T.slots q j → Leads s q j) ∧ ∀ a : Int, s[a]! = T.slots[a]! ∨ s[a]! = k + 1) ?_
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h2 => ?_⟩
  have h2 : T.slots.len = Prog.desk.SLOTS := by omega
  refine next_of (fun _ => True) (eachFlow_wp (fun (i : Int) (y : Tables' × Int) => y.1 = T ∧ y.2 = walk p i.toNat ∧
      (i ≤ Prog.desk.SLOTS ∧ ∀ j < i.toNat, T.slots[walk p j]! ≠ 0)) ⟨rfl, rfl, by decide, fun j hj => by omega⟩ ?_ fun _ _ => trivial) fun _ _ h => (nomatch h)
  · intro i ⟨d, a⟩ i0 i1 ⟨h3, h4, h5, h6⟩
    dsimp only at h3 h4 ⊢
    subst h3; subst h4
    have hw := walk_inside hp i.toNat
    rw [wp_ite]; refine ⟨fun h7 _ => ⟨_, rfl, fun a => ?_, ?_, ?_, fun a => ?_⟩, fun h7 => ⟨rfl, ?_, by omega, fun j hj => ?_⟩⟩
    · by_cases a0 : a < 0
      · rw [negative _ a0]; exact ⟨Int.le_refl 0, by decide⟩
      by_cases a1 : walk p i.toNat = a
      · subst a1; rw [set_same _ _ hw.1 (by omega)]; omega
      · rw [set_other _ _ hw.1 (by omega) a1]; exact hs a
    · refine ⟨i.toNat, by omega, set_same _ _ hw.1 (by omega), fun j hj => ?_⟩
      have h8 := h6 j hj
      rw [set_other _ _ hw.1 (walk_inside hp j).1 fun h => h8 (by rw [← h]; exact h7)]; exact h8
    · intro q j hq j0 ⟨n, n1, n2, n3⟩
      have hn : ∀ m, d.slots[walk q m]! ≠ 0 → (Gab'.set d.slots (walk p i.toNat) (k + 1))[walk q m]! = d.slots[walk q m]! := fun m h8 =>
        set_other _ _ hw.1 (walk_inside hq m).1 fun h => h8 (by rw [← h]; exact h7)
      exact ⟨n, n1, by rw [hn n (by omega)]; exact n2, fun m hm => by rw [hn m (n3 m hm)]; exact n3 m hm⟩
    · by_cases a1 : walk p i.toNat = a
      · subst a1; exact .inr (set_same _ _ hw.1 (by omega))
      by_cases a0 : a < 0
      · rw [negative _ a0, negative _ a0]; exact .inl rfl
      · exact .inl (set_other _ _ hw.1 (by omega) a1)
    · rw [show (i + 1).toNat = i.toNat + 1 by omega]; rfl
    · by_cases h8 : j = i.toNat
      · rw [h8]; exact h7
      · exact h6 j (by omega)

theorem place_texts {d D : Tables'} (h : d.texts = D.texts) (f n : Int) :
    Prog.«parse.names».place d f n = Prog.«parse.names».place D f n := by
  have e1 : d.bytes = D.bytes := congrArg (·.1) h
  have e2 : d.start = D.start := congrArg (·.2.2.2.2.2.2.2.1) h
  have e3 : d.stop = D.stop := congrArg (·.2.2.2.2.2.2.2.2.1) h
  have e4 : ∀ a b c, Prog.«parse.names».further d a b c = Prog.«parse.names».further D a b c := fun a b c => by
    unfold Prog.«parse.names».further; rw [e1]
  unfold Prog.«parse.names».place
  rw [e2, e3]
  simp only [e4]
