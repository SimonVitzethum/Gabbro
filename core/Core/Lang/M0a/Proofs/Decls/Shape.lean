module

public import Core.Lang.M0a.Header
public import Core.Lang.M0a.Proofs.Text.Core

/-
  What the declarations of a header are, and that no two of them set the same item.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The numbers of a header fit the machine: its limit, its parties and links are words, the party of each link is
    declared, and the questions are links. -/
structure HeadFits (limit parties : Nat) (links questions : List Nat) : Prop where
  limit_lt : limit < 2 ^ 64
  parties_lt : 32 * parties < 2 ^ 64
  links_lt : links.length < 2 ^ 64
  length_lt : (headerLines limit parties links questions).length < 2 ^ 64
  party : ∀ p ∈ links, 1 ≤ p ∧ p ≤ parties
  question : ∀ q ∈ questions, 1 ≤ q ∧ q ≤ links.length

theorem HeadFits_erfuellbar : HeadFits 100 1 [1, 1] [2] where
  limit_lt := by omega
  parties_lt := by omega
  links_lt := by show 2 < _; omega
  length_lt := by show 24 < _; omega
  party := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    omega
  question := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    show 1 ≤ p ∧ p ≤ 2
    omega

/-- The declarations of a header. -/
def HeadShape (limit parties : Nat) (links questions : List Nat) (last : Nat) : DeclLine → Prop
  | .domain c d => c = 0 ∧ d = 0 ∨ 1 ≤ c ∧ c ≤ parties ∧ d = c
  | .level d n => d = 0 ∧ n = 0
  | .memLimit d n => d = 0 ∧ n = limit
  | .row i => i ∈ rowsNamed ∨ ∃ p, 1 ≤ p ∧ p ≤ parties ∧ i = 32 * p
  | .outside c k => 1 ≤ c ∧ c ≤ parties ∧ k = 0
  | .channel c p l => 1 ≤ c ∧ c ≤ links.length ∧ links[c - 1]? = some p ∧ l = 0
  | .sends c cs => c = 0 ∧ cs = (List.range links.length).map (· + 1)
  | .asks c cs => c = 0 ∧ cs = questions
  | .entry c l => c = 0 ∧ l = last
  | _ => False

/-- The lines of a header before the entry. -/
def headFront (limit parties : Nat) (links questions : List Nat) : List HLine :=
  [.domain 0 0, .level 0 0, .memLimit 0 limit] ++
    rowsNamed.map (fun r => .row r) ++
    ((List.range parties).map (· + 1)).flatMap (fun p => [.outside p 0, .domain p p, .confined p]) ++
    (((List.range links.length).map (· + 1)).zip links).map (fun x => .channel x.1 x.2 0) ++
    [.sends 0 ((List.range links.length).map (· + 1)), .asks 0 questions]

theorem headerLines_eq (limit parties : Nat) (links questions : List Nat) :
    headerLines limit parties links questions = headFront limit parties links questions ++
      [.entry 0 (headerLines limit parties links questions).length] := by
  have h : (headerLines limit parties links questions).length = (headFront limit parties links questions).length + 1 :=
    List.length_append
  rw [h]
  rfl

theorem mem_numbers {n p : Nat} (h : p ∈ (List.range n).map (· + 1)) : 1 ≤ p ∧ p ≤ n := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hi
  omega

theorem numbers_mem {n p : Nat} (h : 1 ≤ p ∧ p ≤ n) : p ∈ (List.range n).map (· + 1) :=
  List.mem_map.mpr ⟨p - 1, List.mem_range.mpr (by omega), by omega⟩

theorem mem_zip_numbers {links : List Nat} {c p : Nat}
    (h : (c, p) ∈ ((List.range links.length).map (· + 1)).zip links) :
    1 ≤ c ∧ c ≤ links.length ∧ links[c - 1]? = some p := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  rw [List.getElem?_zip_eq_some, List.getElem?_map] at hi
  obtain ⟨h1, h2⟩ := hi
  obtain ⟨j, hj, h1⟩ := Option.map_eq_some_iff.mp h1
  have hl := (List.getElem?_eq_some_iff.mp h2).1
  rw [List.getElem?_range hl, Option.some.injEq] at hj
  dsimp only at h1 h2
  subst hj
  subst h1
  exact ⟨by omega, by omega, h2⟩

theorem shape_head {limit parties : Nat} {links questions : List Nat} {l : HLine}
    (h : l ∈ headerLines limit parties links questions) :
    HeadShape limit parties links questions (headerLines limit parties links questions).length l.toDecl := by
  rw [headerLines_eq] at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with rfl | rfl | rfl
            · exact .inl ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
            · exact ⟨rfl, rfl⟩
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
            exact .inl hr
        · obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp h
          have hp := mem_numbers hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl
          · exact ⟨hp.1, hp.2, rfl⟩
          · exact .inr ⟨hp.1, hp.2, rfl⟩
          · exact .inr ⟨p, hp.1, hp.2, rfl⟩
      · obtain ⟨⟨c, p⟩, hp, rfl⟩ := List.mem_map.mp h
        have hp := mem_zip_numbers hp
        exact ⟨hp.1, hp.2.1, hp.2.2, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · rw [List.mem_singleton.mp h]
    exact ⟨rfl, rfl⟩

theorem mem_head_outside {limit parties : Nat} {links questions : List Nat} {p : Nat} (h : 1 ≤ p ∧ p ≤ parties) :
    HLine.outside p 0 ∈ headerLines limit parties links questions := by
  rw [headerLines_eq]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨p, numbers_mem h, List.mem_cons_self⟩))))

theorem mem_head_sends {limit parties : Nat} {links questions : List Nat} :
    HLine.sends 0 ((List.range links.length).map (· + 1)) ∈ headerLines limit parties links questions ∧
      HLine.asks 0 questions ∈ headerLines limit parties links questions := by
  rw [headerLines_eq]
  exact ⟨List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
    List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- The keys of the lines of a header. -/
theorem keys_head (limit parties : Nat) (links questions : List Nat) :
    ((headerLines limit parties links questions).map HLine.toDecl).filterMap DeclLine.key =
      [(5, 0), (6, 0), (2, 0)] ++ (((List.range parties).map (· + 1)).flatMap fun p => [(4, p), (5, p)]) ++
        (((List.range links.length).map (· + 1)).zip links).map (fun x => (24, x.1)) ++ [(16, 0), (17, 0), (22, 0)] := by
  have h1 : ((rowsNamed.map fun r => HLine.row r).map HLine.toDecl).filterMap DeclLine.key = [] := rfl
  have h2 : ∀ ps : List Nat, ((ps.flatMap fun p => [HLine.outside p 0, .domain p p, .confined p]).map
      HLine.toDecl).filterMap DeclLine.key = ps.flatMap fun p => [(4, p), (5, p)] := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.map_append, List.filterMap_append, ih, List.flatMap_cons]
      rfl
  have h3 : ∀ zs : List (Nat × Nat), ((zs.map fun x => HLine.channel x.1 x.2 0).map HLine.toDecl).filterMap
      DeclLine.key = zs.map fun x => (24, x.1) := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      rw [List.map_cons, List.map_cons, List.map_cons, ← ih]
      rfl
  rw [headerLines_eq, headFront, List.map_append, List.map_append, List.map_append, List.map_append, List.map_append,
    List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append, List.filterMap_append,
    h1, h2, h3, List.append_nil, List.append_assoc _ _ (List.filterMap _ _)]
  rfl

theorem nodup_numbers (n : Nat) : ((List.range n).map (· + 1)).Nodup :=
  List.Pairwise.map _ (fun _ _ h he => h (Nat.succ.inj he)) List.nodup_range

theorem nodup_parties {ps : List Nat} (h : ps.Nodup) : (ps.flatMap fun p => [(4, p), (5, p)]).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih h.2, ?_⟩
    · simp only [List.nodup_cons, List.mem_singleton, Prod.mk.injEq, Nat.reduceEqDiff, false_and, not_false_eq_true,
        List.not_mem_nil, List.nodup_nil, and_self]
    · intro a ha b hb he
      obtain ⟨q, hq, hb⟩ := List.mem_flatMap.mp hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      have : p = q := by
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> cases he <;> rfl
      subst this
      exact h.1 hq

theorem nodup_zip_fst {as bs : List Nat} (h : as.Nodup) : ((as.zip bs).map fun x => (24, x.1)).Nodup := by
  induction as generalizing bs with
  | nil => rw [List.zip_nil_left]; exact List.nodup_nil
  | cons a as ih =>
    cases bs with
    | nil => rw [List.zip_nil_right]; exact List.nodup_nil
    | cons b bs =>
      rw [List.nodup_cons] at h
      rw [List.zip_cons_cons, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih h.2⟩
      obtain ⟨⟨c, d⟩, hc, he⟩ := List.mem_map.mp hm
      cases he
      exact h.1 (List.of_mem_zip hc).1

/-- No item is declared twice. -/
theorem nodup_keys (limit parties : Nat) (links questions : List Nat) :
    (((headerLines limit parties links questions).map HLine.toDecl).filterMap DeclLine.key).Nodup := by
  rw [keys_head]
  have tag : ∀ {t : Nat} {l : List (Nat × Nat)}, (∀ x ∈ l, x.1 = t) → ∀ x ∈ l, x.1 = t := fun h => h
  have hp : ∀ x ∈ ((List.range parties).map (· + 1)).flatMap fun p => [(4, p), (5, p)],
      (x.1 = 4 ∨ x.1 = 5) ∧ x.2 ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp hx
    have := mem_numbers hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨.inl rfl, by dsimp only; omega⟩
    · exact ⟨.inr rfl, by dsimp only; omega⟩
  have hc : ∀ x ∈ (((List.range links.length).map (· + 1)).zip links).map fun x => (24, x.1), x.1 = 24 := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    rfl
  rw [List.nodup_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨⟨?_, nodup_parties (nodup_numbers parties), ?_⟩, nodup_zip_fst (nodup_numbers _), ?_⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, Nat.reduceEqDiff, false_and, not_false_eq_true,
      List.not_mem_nil, List.nodup_nil, and_self, or_false]
  · intro a ha b hb he
    subst he
    have := hp a hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact this.2 rfl
  · intro a ha b hb he
    subst he
    have h24 := hc a hb
    rcases List.mem_append.mp ha with ha | ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> cases h24
    · have := (hp a ha).1
      omega
  · simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, Nat.reduceEqDiff, false_and, not_false_eq_true,
      List.not_mem_nil, List.nodup_nil, and_self, or_false]
  · intro a ha b hb he
    subst he
    have hb : a.1 = 16 ∨ a.1 = 17 ∨ a.1 = 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl <;> dsimp only at hb <;> omega
      · have := (hp a ha).1
        omega
    · have := hc a ha
      omega

end Gabbro.Core.Lang.M0a
