import Files
import Prog.parse.takes
/-!
# The file that a name means

A path behind `use` names the file whose module has this name: with the name of the crate of this file in front, or, if
there is none, as it stands. The search through the table finds this file if there is one, and nothing else.
-/
open Gab' Spec

/-- `n` letters from `p` on. -/
def chars (B : List Int) (p : Int) (n : Nat) : List Int := (List.range n).map fun j : Nat => B[p + j]!

/-- The letters from `p` up to `q`. -/
def textAt (T : Tables') (p q : Int) : List Int := chars T.bytes p (q - p).toNat

theorem chars_length (B : List Int) (p : Int) (n : Nat) : (chars B p n).length = n := by
  unfold chars; rw [List.length_map, List.length_range]

theorem chars_get (B : List Int) (p : Int) (n j : Nat) (h : j < n) : (chars B p n)[j]? = some B[p + (j : Int)]! := by
  unfold chars; rw [List.getElem?_map, List.getElem?_range h]; rfl

theorem chars_succ (B : List Int) (p : Int) (n : Nat) : chars B p (n + 1) = chars B p n ++ [B[p + (n : Int)]!] := by
  unfold chars; rw [List.range_succ, List.map_append]; rfl

theorem chars_add (B : List Int) (p : Int) (m : Nat) : ∀ n, chars B p (m + n) = chars B p m ++ chars B (p + m) n
  | 0 => (List.append_nil _).symm
  | n + 1 => by
    rw [← Nat.add_assoc, chars_succ, chars_succ, chars_add B p m n, List.append_assoc, Int.add_assoc, Int.natCast_add]

theorem chars_eq {B : List Int} {p q : Int} {n : Nat} : chars B p n = chars B q n ↔ ∀ j : Nat, j < n → B[p + (j : Int)]! = B[q + (j : Int)]! := by
  constructor
  · intro h j hj
    have h1 := chars_get B p n j hj
    rw [h, chars_get B q n j hj] at h1
    injection h1 with h1; exact h1.symm
  · intro h
    unfold chars
    exact List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

/-- The comparison of `n` letters, one after the other. -/
theorem compare_wp {B : List Int} {p q n : Int} {R : Bool → Prop} {G : Unit → Prop} {S A : Empty → Prop}
    (h0 : chars B p n.toNat ≠ chars B q n.toNat → R false) (h1 : chars B p n.toNat = chars B q n.toNat → G ()) :
    (eachFlow (τ := Empty) (0 : Int) n () fun k _ => if B[p + k]! ≠ B[q + k]! then .ret false else .go ()).wp G S A R := by
  refine eachFlow_wp (fun (i : Int) _ => ∀ j : Nat, (j : Int) < i → B[p + (j : Int)]! = B[q + (j : Int)]!) (fun j hj => by omega) ?_
    fun _ h => h1 (chars_eq.mpr fun j hj => h j (by omega))
  intro i _ i0 i1 ih
  rw [wp_ite]; refine ⟨fun h => h0 fun g => h ?_, fun h j hj => ?_⟩
  · have := chars_eq.mp g i.toNat (by omega)
    rwa [show ((i.toNat : Nat) : Int) = i by omega] at this
  · by_cases h2 : (j : Int) = i
    · rw [h2]; exact Classical.not_not.mp h
    · exact ih j (by omega)

/-- Token `a` lies in the text, with these letters. -/
structure Named (T : Tables') (a : Int) (cs : List Int) : Prop where
  few : a < Prog.desk.TOKENS
  order : T.start[a]! ≤ T.stop[a]!
  inside : T.stop[a]! ≤ Prog.desk.BYTES
  text : textAt T T.start[a]! T.stop[a]! = cs

/-- What stands in front of a name of this crate: the letters `cf ... ct` and a point. -/
def front (T : Tables') (cf ct : Int) : Bool → List Int
  | true => textAt T cf ct ++ [46]
  | false => []

theorem is_called_iff (d : Desk) (a cf ct : Int) (own : Bool) (p q : Int) : Prog.«parse.takes».is_called d a cf ct own p q = true ↔
    (cf ≤ ct ∧ ct ≤ Prog.desk.BYTES ∧ p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧ Named d.t a (front d.t cf ct own ++ textAt d.t p q) := by
  unfold Prog.«parse.takes».is_called
  generalize ht : front d.t cf ct own ++ textAt d.t p q = cs
  refine body_of (Q := fun y => y = true ↔ (cf ≤ ct ∧ ct ≤ Prog.desk.BYTES ∧ p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧ Named d.t a cs) ?_
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun g => by have := g.2.few; omega⟩, fun h1 => ?_⟩
  dsimp only
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun g => by have := g.2.order; have := g.2.inside; omega⟩, fun h2 => ?_⟩
  have hc : (cf ≤ ct ∧ ct ≤ Prog.desk.BYTES ∧ p ≤ q ∧ q ≤ Prog.desk.BYTES) := by omega
  have hy : ∀ {b : Bool}, (b = true ↔ textAt d.t d.t.start[a]! d.t.stop[a]! = cs) →
      (b = true ↔ (cf ≤ ct ∧ ct ≤ Prog.desk.BYTES ∧ p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧ Named d.t a cs) := fun h =>
    h.trans ⟨fun h => ⟨hc, by omega, by omega, by omega, h⟩, fun h => h.2.text⟩
  have hn : ∀ {P : Prop}, ¬ P → (false = true ↔ P) := fun h => ⟨fun g => (nomatch g), fun g => absurd g h⟩
  unfold textAt at hy
  generalize d.t.start[a]! = s at h2 hy ⊢
  generalize d.t.stop[a]! = e at h2 hy ⊢
  have hl := congrArg List.length ht
  refine next_of (fun y : Int => (s ≤ y ∧ y ≤ e) ∧ (chars d.t.bytes s (e - s).toNat = cs ↔ chars d.t.bytes y (e - y).toNat = textAt d.t p q)) ?_
    fun y ⟨y0, hz⟩ => ?_
  · cases own with
    | false =>
      rw [wp_ite]; refine ⟨fun h => (nomatch h), fun _ => ⟨⟨Int.le_refl _, by omega⟩, ?_⟩⟩
      rw [← ht]; exact Iff.rfl
    | true =>
      have hl : cs.length = (ct - cf).toNat + 1 + (q - p).toNat := by
        rw [← hl]; unfold front textAt
        rw [List.length_append, List.length_append, chars_length, chars_length]; rfl
      rw [wp_ite]; refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      rw [wp_ite]; refine ⟨fun h3 => hy (hn fun g => ?_), fun h3 => ?_⟩
      · have := congrArg List.length g
        rw [chars_length, hl] at this; omega
      have e1 : (e - s).toNat = (ct - cf).toNat + (1 + (e - (s + (ct - cf + 1))).toNat) := by omega
      have e2 : chars d.t.bytes s (e - s).toNat = chars d.t.bytes s (ct - cf).toNat ++
          ([d.t.bytes[s + (ct - cf)]!] ++ chars d.t.bytes (s + (ct - cf + 1)) (e - (s + (ct - cf + 1))).toNat) := by
        rw [e1, chars_add, chars_add]
        congr 1
        rw [show s + ((ct - cf).toNat : Int) = s + (ct - cf) by omega, show s + (ct - cf) + ((1 : Nat) : Int) = s + (ct - cf + 1) by omega]
        congr 1
        unfold chars
        show [d.t.bytes[s + (ct - cf) + ((0 : Nat) : Int)]!] = _
        rw [show s + (ct - cf) + ((0 : Nat) : Int) = s + (ct - cf) by omega]
      have e3 : cs = chars d.t.bytes cf (ct - cf).toNat ++ ([46] ++ textAt d.t p q) := by rw [← ht, ← List.append_assoc]; rfl
      have e4 : chars d.t.bytes s (e - s).toNat = cs ↔ chars d.t.bytes s (ct - cf).toNat = chars d.t.bytes cf (ct - cf).toNat ∧
          d.t.bytes[s + (ct - cf)]! = 46 ∧ chars d.t.bytes (s + (ct - cf + 1)) (e - (s + (ct - cf + 1))).toNat = textAt d.t p q := by
        rw [e2, e3]
        constructor
        · intro h
          obtain ⟨a1, a2⟩ := List.append_inj h (by rw [chars_length, chars_length])
          injection a2 with a2 a3
          exact ⟨a1, a2, a3⟩
        · intro ⟨a1, a2, a3⟩; rw [a1, a2, a3]
      refine next_of (fun _ => chars d.t.bytes s (ct - cf).toNat = chars d.t.bytes cf (ct - cf).toNat)
        (compare_wp (fun g => hy (hn fun h => g (e4.mp h).1)) fun g => g) fun _ g => ?_
      rw [wp_ite]; refine ⟨fun h4 => hy (hn fun h => h4 (e4.mp h).2.1), fun h4 => ⟨by omega, ?_⟩⟩
      exact e4.trans ⟨fun h => h.2.2, fun h => ⟨g, Classical.not_not.mp h4, h⟩⟩
  unfold textAt at hz
  rw [wp_ite]; refine ⟨fun h3 => hy (hn fun h => h3 ?_), fun h3 => ?_⟩
  · have := congrArg List.length (hz.mp h)
    rw [chars_length, chars_length] at this
    omega
  have h3 := Classical.not_not.mp h3
  rw [h3] at hz
  exact next_of (fun _ => chars d.t.bytes y (q - p).toNat = chars d.t.bytes p (q - p).toNat)
    (compare_wp (fun g => hy (hn fun h => g (hz.mp h))) fun g => g) fun _ g => hy ⟨fun _ => hz.mpr g, fun _ => rfl⟩

theorem hashed_chars (B : List Int) (h p : Int) : ∀ n, hashed B h p n = (chars B p n).foldl Prog.«parse.names».letter h
  | 0 => rfl
  | n + 1 => by unfold hashed; rw [chars_succ, List.foldl_append, ← hashed_chars B h p n]; rfl

theorem further_text (T : Tables') (h p q : Int) (hq : q ≤ Prog.desk.BYTES) :
    Prog.«parse.names».further T h p q = (textAt T p q).foldl Prog.«parse.names».letter h := by
  rw [further_eq _ _ _ _ hq, hashed_chars]; rfl

/-- The search for a name starts at a place that its letters give. -/
theorem place_named {T : Tables'} {a : Int} {cs : List Int} (h : Named T a cs) (f : Int) :
    Prog.«parse.names».place T f a = cs.foldl Prog.«parse.names».letter (Prog.«parse.names».start_of f) % Prog.desk.SLOTS := by
  unfold Prog.«parse.names».place
  dsimp only
  rw [ite_eq_left h.few, further_text _ _ _ _ h.inside, h.text]; rfl

/-- The letters up to the first point: the name of the crate in the name of a module. -/
def crateOf (cs : List Int) : List Int := cs.takeWhile fun c => decide (c ≠ 46)

/-- The module of file `f` has this name. -/
structure IsCalled (T : Tables') (f : Int) (cs : List Int) : Prop where
  from0 : 0 ≤ f
  few : f < T.files
  named : Named T T.module[f]! cs

/-- What the search for a module needs of the table. -/
structure Modules (T : Tables') : Prop where
  each : ∀ k, 0 ≤ k → k < T.files → IsModule T T k
  leads : ∀ k, 0 ≤ k → k < T.files → Leads T.slots (homeOf T k) k
  all : ∀ k, 0 ≤ k → k < T.items → Leads T.slots (homeOf T k) k
  slots : ∀ a : Int, 0 ≤ T.slots[a]! ∧ T.slots[a]! ≤ Prog.desk.ITEMS
  filled : ∀ a : Int, T.slots[a]! ≤ T.items
  only : ∀ a : Int, T.slots[a]! ≠ 0 → T.sort[T.slots[a]! - 1]! = Prog.desk.MODULE → T.slots[a]! - 1 < T.files

/-- The own module stands in the text. -/
structure AtHome (T : Tables') (h : Int) : Prop where
  few : h < Prog.desk.FILES ∧ T.module[h]! < Prog.desk.TOKENS
  order : T.start[T.module[h]!]! ≤ T.stop[T.module[h]!]!
  inside : T.stop[T.module[h]!]! ≤ Prog.desk.BYTES

/-- The name of the own crate with a point, or nothing. -/
def crateFront (T : Tables') (h : Int) : Bool → List Int
  | true => crateOf (textAt T T.start[T.module[h]!]! T.stop[T.module[h]!]!) ++ [46]
  | false => []

theorem file_called_right {d : Desk} (hm : Modules d.t) (p q : Int) (own : Bool) :
    (Prog.«parse.takes».file_called d p q own < Prog.desk.FILES → AtHome d.t d.home ∧ (p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧
      IsCalled d.t (Prog.«parse.takes».file_called d p q own) (crateFront d.t d.home own ++ textAt d.t p q)) ∧
    (AtHome d.t d.home → p ≤ q → q ≤ Prog.desk.BYTES → ¬ Prog.«parse.takes».file_called d p q own < Prog.desk.FILES →
      ∀ f, ¬ IsCalled d.t f (crateFront d.t d.home own ++ textAt d.t p q)) := by
  unfold Prog.«parse.takes».file_called
  refine body_of (Q := fun y => (y < Prog.desk.FILES → AtHome d.t d.home ∧ (p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧ IsCalled d.t y (crateFront d.t d.home own ++ textAt d.t p q)) ∧
    (AtHome d.t d.home → p ≤ q → q ≤ Prog.desk.BYTES → ¬ y < Prog.desk.FILES → ∀ f, ¬ IsCalled d.t f (crateFront d.t d.home own ++ textAt d.t p q))) ?_
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => absurd h (Int.lt_irrefl _), fun g => by have := g.few; omega⟩, fun h1 => ?_⟩
  dsimp only
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => absurd h (Int.lt_irrefl _), fun g => by have := g.order; have := g.inside; omega⟩, fun h2 => ?_⟩
  have hh : AtHome d.t d.home := ⟨by omega, by omega, by omega⟩
  unfold crateFront
  generalize d.t.start[d.t.module[d.home]!]! = cf at h2 ⊢
  generalize d.t.stop[d.t.module[d.home]!]! = e at h2 ⊢
  refine next_of (fun ct => (cf ≤ ct ∧ ct ≤ e) ∧ textAt d.t cf ct = crateOf (textAt d.t cf e)) ?_ fun ct ⟨c1, c2⟩ => ?_
  · refine eachFlow_wp (fun (i : Int) ct => (cf ≤ i ∧ ct = e) ∧ ∀ c ∈ textAt d.t cf i, c ≠ 46)
      ⟨⟨Int.le_refl _, rfl⟩, fun c hc => ?_⟩ ?_ fun ct ⟨⟨_, h3⟩, h4⟩ => ?_
    · unfold textAt at hc; rw [Int.sub_self] at hc; exact nomatch hc
    · intro i ct i0 i1 ⟨⟨_, h3⟩, h4⟩
      have h5 : ∀ j, cf ≤ i → i ≤ j → textAt d.t cf j = textAt d.t cf i ++ textAt d.t i j := fun j a b => by
        unfold textAt
        rw [show (j - cf).toNat = (i - cf).toNat + (j - i).toNat by omega, chars_add, show cf + ((i - cf).toNat : Int) = i by omega]
      have h6 : ∀ n, chars d.t.bytes i (1 + n) = d.t.bytes[i]! :: chars d.t.bytes (i + 1) n := fun n => by
        rw [chars_add]
        show [d.t.bytes[i + ((0 : Nat) : Int)]!] ++ _ = _
        rw [show i + ((0 : Nat) : Int) = i by omega]; rfl
      rw [wp_ite]; refine ⟨fun h7 => ⟨by omega, ?_⟩, fun h7 => ⟨⟨by omega, h3⟩, fun c hc => ?_⟩⟩
      · unfold crateOf
        rw [h5 e i0 (by omega), List.takeWhile_append_of_pos fun c hc => decide_eq_true (h4 c hc)]
        rw [show textAt d.t i e = d.t.bytes[i]! :: chars d.t.bytes (i + 1) (e - (i + 1)).toNat by
          rw [← h6]; unfold textAt; rw [show (e - i).toNat = 1 + (e - (i + 1)).toNat by omega], h7.2]
        exact (List.append_nil _).symm
      · rw [h5 (i + 1) i0 (by omega)] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact h4 c hc
        · unfold textAt at hc
          rw [show (i + 1 - i).toNat = 1 + 0 by omega, h6] at hc
          rcases List.mem_cons.mp hc with hc | hc
          · rw [hc]; exact fun h8 => h7 ⟨by omega, h8⟩
          · exact nomatch hc
    · rw [show max cf e = e by omega] at h4
      subst h3
      refine ⟨by omega, ?_⟩
      unfold crateOf
      have := List.takeWhile_append_of_pos (l₂ := []) fun c hc => decide_eq_true (h4 c hc)
      rw [List.append_nil] at this
      rw [this]; exact (List.append_nil _).symm
  rw [← c2, show (match own with | true => textAt d.t cf ct ++ [46] | false => []) = front d.t cf ct own by cases own <;> rfl]
  have hc := is_called_iff d
  generalize Prog.«parse.takes».is_called d = is at hc ⊢
  by_cases hq : p ≤ q ∧ q ≤ Prog.desk.BYTES
  case neg =>
    have hy : ∀ y : Int, ¬ y < Prog.desk.FILES → (y < Prog.desk.FILES → AtHome d.t d.home ∧ (p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧
        IsCalled d.t y (front d.t cf ct own ++ textAt d.t p q)) ∧ (AtHome d.t d.home → p ≤ q → q ≤ Prog.desk.BYTES → ¬ y < Prog.desk.FILES →
          ∀ f, ¬ IsCalled d.t f (front d.t cf ct own ++ textAt d.t p q)) := fun y h => ⟨fun g => absurd g h, fun _ a b => absurd ⟨a, b⟩ hq⟩
    refine next_of (fun _ => True) (eachFlow_wp (fun _ _ => True) trivial ?_ fun _ _ => trivial) fun _ _ => hy _ (Int.lt_irrefl _)
    intro i a _ _ _
    rw [wp_ite]; refine ⟨fun _ => hy _ (Int.lt_irrefl _), fun _ => ?_⟩
    rw [wp_ite]; exact ⟨fun h => absurd ((hc _ _ _ _ _ _).mp h.2).1.2.2 hq, fun _ => trivial⟩
  generalize hp : Prog.«parse.names».further _ _ p q % Prog.desk.SLOTS = a0
  have hp : a0 = (front d.t cf ct own ++ textAt d.t p q).foldl Prog.«parse.names».letter
      (Prog.«parse.names».start_of Prog.desk.FILES) % Prog.desk.SLOTS := by
    rw [← hp, further_text _ _ _ _ hq.2]
    cases own with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl, further_text _ _ _ _ (by omega)]
      unfold front; rw [List.foldl_append, List.foldl_append]; rfl
  have hc : ∀ a, is a cf ct own p q = true ↔ Named d.t a (front d.t cf ct own ++ textAt d.t p q) := fun a =>
    (hc a cf ct own p q).trans ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  generalize front d.t cf ct own ++ textAt d.t p q = cs at hp hc ⊢
  have hl : ∀ f, IsCalled d.t f cs → ∃ m : Nat, (m : Int) < Prog.desk.SLOTS ∧ d.t.slots[walk a0 m]! = f + 1 ∧
      ∀ j < m, d.t.slots[walk a0 j]! ≠ 0 := fun f hf => by
    obtain ⟨m, l1, l2, l3⟩ := hm.leads f hf.from0 hf.few
    unfold homeOf at l2 l3
    rw [(hm.each f hf.from0 hf.few).item, (hm.each f hf.from0 hf.few).file, place_named hf.named, ← hp] at l2 l3
    exact ⟨m, l1, l2, l3⟩
  let I := fun (i : Int) a => a = walk a0 i.toNat ∧ ∀ f, IsCalled d.t f cs → ∀ m : Nat, d.t.slots[walk a0 m]! = f + 1 → i ≤ m
  refine next_of (fun _ => ∀ f, ¬ IsCalled d.t f cs) (eachFlow_wp I ⟨rfl, fun _ _ m _ => by omega⟩ ?_ fun a h f hf => ?_) fun _ h =>
    ⟨fun h => absurd h (Int.lt_irrefl _), fun _ _ _ _ => h⟩
  rotate_left
  · obtain ⟨m, l1, l2, _⟩ := hl f hf
    have := h.2 f hf m l2
    omega
  intro i a i0 i1 ⟨h3, h4⟩
  have hs := hm.slots a
  rw [wp_ite]; refine ⟨fun h5 => ⟨fun h => absurd h (Int.lt_irrefl _), fun _ _ _ _ f hf => ?_⟩, fun h5 => ?_⟩
  · obtain ⟨m, l1, l2, l3⟩ := hl f hf
    have h6 := h4 f hf m l2
    have h7 := hf.from0
    by_cases h8 : i.toNat = m
    · rw [← h8, ← h3] at l2; omega
    · have := l3 i.toNat (by omega)
      rw [← h3] at this; omega
  have hk : ∀ k, d.t.slots[a]! = k + 1 → 0 ≤ k → k < d.t.files → d.t.sort[k]! = Prog.desk.MODULE ∧ d.t.item[k]! = d.t.module[k]! ∧
      d.t.inputs[k]! = k ∧ k < Prog.desk.FILES := fun k _ k0 k1 => let h := hm.each k k0 k1; ⟨h.sort, h.item, h.inputs, h.few⟩
  rw [wp_ite]; refine ⟨fun h6 => ?_, fun h6 => ⟨?_, fun f hf m hm' => ?_⟩⟩
  · have h7 := hm.only a (by omega) h6.1
    obtain ⟨-, g2, g3, g4⟩ := hk (d.t.slots[a]! - 1) (by omega) (by omega) h7
    rw [g3, wp_ite]; refine ⟨fun h => by omega, fun _ => ⟨fun _ => ⟨hh, hq, by omega, h7, ?_⟩, fun _ _ _ h => absurd g4 h⟩⟩
    rw [← g2]; exact (hc _).mp h6.2
  · rw [h3, show (i + 1).toNat = i.toNat + 1 by omega]; rfl
  · have h7 := h4 f hf m hm'
    by_cases h8 : i.toNat = m
    · rw [← h8, ← h3] at hm'
      obtain ⟨g1, g2, -, -⟩ := hk f hm' hf.from0 hf.few
      refine absurd ⟨?_, ?_⟩ h6
      · rw [hm', show f + 1 - 1 = f by omega]; exact g1
      · rw [hm', show f + 1 - 1 = f by omega, g2]; exact (hc _).mpr hf.named
    · omega

/-- The file that the text from `p` up to `q` means, in file `h`: the module of the own crate with this name, or, if there is
none, the module whose whole name it is. -/
def MeansFile (T : Tables') (h p q f : Int) : Prop := (p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧
  (IsCalled T f (crateFront T h true ++ textAt T p q) ∨ (¬ ∃ g, IsCalled T g (crateFront T h true ++ textAt T p q)) ∧ IsCalled T f (textAt T p q))

theorem file_of_right {d : Desk} (hm : Modules d.t) {a b : Int} (ha : a < Prog.desk.TOKENS) (hb : b < Prog.desk.TOKENS) :
    (Prog.«parse.takes».file_of d a b < Prog.desk.FILES → AtHome d.t d.home ∧
      MeansFile d.t d.home d.t.start[a]! d.t.stop[b]! (Prog.«parse.takes».file_of d a b)) ∧
    (AtHome d.t d.home → ¬ Prog.«parse.takes».file_of d a b < Prog.desk.FILES → ∀ f, ¬ MeansFile d.t d.home d.t.start[a]! d.t.stop[b]! f) := by
  have h := file_called_right hm d.t.start[a]! d.t.stop[b]!
  unfold Prog.«parse.takes».file_of MeansFile
  cover called := Prog.«parse.takes».file_called at h
  generalize d.t.start[a]! = p at h ⊢
  generalize d.t.stop[b]! = q at h ⊢
  have h1 := h true
  have h2 := h false
  rw [show crateFront d.t d.home false ++ textAt d.t p q = textAt d.t p q from rfl] at h2
  clear h
  refine body_of (Q := fun y => (y < Prog.desk.FILES → AtHome d.t d.home ∧ (p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧
      (IsCalled d.t y (crateFront d.t d.home true ++ textAt d.t p q) ∨
        (¬ ∃ g, IsCalled d.t g (crateFront d.t d.home true ++ textAt d.t p q)) ∧ IsCalled d.t y (textAt d.t p q))) ∧
    (AtHome d.t d.home → ¬ y < Prog.desk.FILES → ∀ f, ¬ ((p ≤ q ∧ q ≤ Prog.desk.BYTES) ∧
      (IsCalled d.t f (crateFront d.t d.home true ++ textAt d.t p q) ∨
        (¬ ∃ g, IsCalled d.t g (crateFront d.t d.home true ++ textAt d.t p q)) ∧ IsCalled d.t f (textAt d.t p q))))) ?_
  rw [wp_ite]; refine ⟨fun h => by omega, fun _ => ?_⟩
  rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · obtain ⟨g1, g2, g3⟩ := h1.1 h3
    exact ⟨fun _ => ⟨g1, g2, .inl g3⟩, fun _ h => absurd h3 h⟩
  · refine ⟨fun h4 => ?_, fun g1 h4 f ⟨g2, g3⟩ => ?_⟩
    · obtain ⟨g1, g2, g3⟩ := h2.1 h4
      exact ⟨g1, g2, .inr ⟨fun ⟨g, hg⟩ => h1.2 g1 g2.1 g2.2 h3 g hg, g3⟩⟩
    · rcases g3 with g3 | g3
      · exact h1.2 g1 g2.1 g2.2 h3 f g3
      · exact h2.2 g1 g2.1 g2.2 h4 f g3.2

#print axioms file_of_right
