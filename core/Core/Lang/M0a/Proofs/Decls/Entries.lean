module

public import Core.Lang.M0a.Proofs.Decls.Shape

/-
  The lines of a header for the contexts the entry starts: which declarations they are, and that they name nothing
  twice.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

/-- The numbers of a header fit the machine: its limit, its parties and links are words, the party of each link is
    declared, and the questions are links. The code of each started context begins at a line of its own, and only a
    stage with contexts has one. -/
structure HeadFits (limit parties : Nat) (links questions es : List Nat) : Prop where
  limit_lt : limit < 2 ^ 64
  parties_lt : 32 * parties < 2 ^ 64
  links_lt : links.length < 2 ^ 64
  length_lt : (headerWith limit parties links questions es).length < 2 ^ 64
  party : ∀ p ∈ links, 1 ≤ p ∧ p ≤ parties
  question : ∀ q ∈ questions, 1 ≤ q ∧ q ≤ links.length
  crew_lt : parties + es.length < 2 ^ 64
  entry_lt : ∀ e ∈ es, e < 2 ^ 64
  entries : es.Nodup

theorem crewLines_length (links questions : List Nat) : ∀ (es : List Nat) (c : Nat),
    (crewLines links questions c es).length = es.length * (if Thin.contexts.on = true then 4 else 3)
  | [], _ => (Nat.zero_mul _).symm
  | e :: es, c => by
    rw [crewLines, List.length_append, List.length_append, crewLines_length links questions es (c + 1),
      show (e :: es).length = es.length + 1 from rfl, Nat.add_mul, Nat.one_mul, Nat.add_comm (es.length * _)]
    congr 1

theorem crewLines_ge (links questions es : List Nat) (c : Nat)
    : es.length ≤ (crewLines links questions c es).length := by
  rw [crewLines_length]
  refine Nat.le_mul_of_pos_right _ ?_
  split
  · exact Nat.succ_pos 3
  · exact Nat.succ_pos 2

theorem HeadFits_erfuellbar : HeadFits 100 1 [1, 1] [2] [30, 40] where
  limit_lt := by omega
  parties_lt := by omega
  links_lt := by show 2 < _; omega
  length_lt := by
    have h1 : (headerLines 100 1 [1, 1] [2]).length = 24 := rfl
    have h2 : (crewLines ((List.range 2).map (· + 1)) [2] 2 [30, 40]).length ≤ 2 * 4 := by
      rw [crewLines_length]
      exact Nat.mul_le_mul_left 2 (by
        split
        · exact Nat.le_refl 4
        · exact Nat.le_succ 3)
    rw [headerWith, List.length_append, h1]
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left h2 24) (by show 32 < _; omega)
  party := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hp
    rw [hp]
    exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  question := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [hp]
    exact ⟨Nat.le_succ 1, Nat.le_refl 2⟩
  crew_lt := by show 3 < _; omega
  entry_lt := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> omega
  entries := List.nodup_cons.mpr ⟨fun h => (by cases List.mem_singleton.mp h), List.nodup_cons.mpr ⟨nofun, .nil⟩⟩

theorem mem_entryLine {c e : Nat} {l : HLine} (h : l ∈ entryLine c e) : l.toDecl = .entry c e 1 := by
  unfold entryLine at h
  split at h
  · rw [List.mem_singleton.mp h]
    rfl
  · cases h

/-- What a line for a started context says. -/
theorem mem_crewLines {links questions : List Nat} {l : HLine} : ∀ {es : List Nat} {c : Nat},
    l ∈ crewLines links questions c es → ∃ i e, es[i]? = some e ∧
      (l = .domain (c + i) 0 ∨ l = .sends (c + i) links ∨ l = .asks (c + i) questions ∨
        l.toDecl = .entry (c + i) e 1)
  | e :: es, c, h => by
    rcases List.mem_append.mp h with h | h
    · refine ⟨0, e, rfl, ?_⟩
      rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (mem_entryLine h)))
    · obtain ⟨i, e', h1, h2⟩ := mem_crewLines h
      rw [Nat.add_right_comm, Nat.add_assoc] at h2
      exact ⟨i + 1, e', h1, h2⟩

/-- Each started context has its lines. -/
theorem crewLines_has {links questions : List Nat} : ∀ {es : List Nat} {c i : Nat}, i < es.length →
    HLine.domain (c + i) 0 ∈ crewLines links questions c es ∧ HLine.sends (c + i)
        links ∈ crewLines links questions c es ∧
      HLine.asks (c + i) questions ∈ crewLines links questions c es
  | e :: es, c, 0, _ => by
    rw [crewLines]
    exact ⟨List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self),
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))⟩
  | e :: es, c, i + 1, h => by
    obtain ⟨h1, h2, h3⟩ := crewLines_has (links := links) (questions := questions) (c := c + 1)
      (Nat.lt_of_succ_lt_succ h)
    rw [show c + (i + 1) = c + 1 + i by omega]
    exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2, List.mem_append_right _ h3⟩

/-- Where the stage has contexts, each started one has the line of its entry. -/
theorem crewLines_entry (hon : Thin.contexts.on = true) {links questions : List Nat} : ∀ {es : List Nat} {c i e : Nat},
    es[i]? = some e → DeclLine.entry (c + i) e ∈ (crewLines links questions c es).map HLine.toDecl
  | e' :: es, c, 0, e, h => by
    cases h
    rw [crewLines, List.map_append]
    refine List.mem_append_left _ (List.mem_map.mpr ⟨.more (.entry c e') trivial, List.mem_append_right _ ?_, rfl⟩)
    unfold entryLine
    rw [if_pos (show declOn (.entry c e') = true from hon)]
    exact List.mem_singleton_self _
  | e' :: es, c, i + 1, e, h => by
    rw [show c + (i + 1) = c + 1 + i by omega, crewLines, List.map_append]
    exact List.mem_append_right _ (crewLines_entry hon (c := c + 1) h)

section head

variable {limit parties : Nat} {links questions es : List Nat}

theorem shape_with {l : HLine} (h : l ∈ headerWith limit parties links questions es) :
    HeadShape limit parties links questions es l.toDecl := by
  rcases List.mem_append.mp h with h | h
  · exact shape_head h
  · obtain ⟨i, e, h1, h⟩ := mem_crewLines h
    have hi := (List.getElem?_eq_some_iff.mp h1).1
    have hc : parties < parties + 1 + i ∧ parties + 1 + i ≤ parties + es.length := by omega
    rcases h with rfl | rfl | rfl | h
    · exact .inl ⟨.inr hc, rfl⟩
    · exact ⟨.inr hc, rfl⟩
    · exact ⟨.inr hc, rfl⟩
    · rw [h]
      refine ⟨rfl, hc.1, ?_⟩
      rw [show parties + 1 + i - parties - 1 = i by omega]
      exact h1

/-- The keys of the lines for the started contexts are theirs. -/
theorem key_crewLines {links questions es : List Nat} {c : Nat} {k : Nat × Nat}
    (h : k ∈ ((crewLines links questions c es).map HLine.toDecl).filterMap DeclLine.key) :
    c ≤ k.2 ∧ (k.1 = 5 ∨ k.1 = 16 ∨ k.1 = 17 ∨ k.1 = 22) := by
  obtain ⟨d, hd, hk⟩ := List.mem_filterMap.mp h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, e, _, h⟩ := mem_crewLines hl
  rcases h with rfl | rfl | rfl | h
  · cases hk; exact ⟨Nat.le_add_right _ _, .inl rfl⟩
  · cases hk; exact ⟨Nat.le_add_right _ _, .inr (.inl rfl)⟩
  · cases hk; exact ⟨Nat.le_add_right _ _, .inr (.inr (.inl rfl))⟩
  · rw [h] at hk; cases hk; exact ⟨Nat.le_add_right _ _, .inr (.inr (.inr rfl))⟩

theorem nodup_crewLines (links questions : List Nat) : ∀ (es : List Nat) (c : Nat),
    (((crewLines links questions c es).map HLine.toDecl).filterMap DeclLine.key).Nodup
  | [], _ => List.nodup_nil
  | e :: es, c => by
    rw [crewLines, List.map_append, List.filterMap_append, List.nodup_append]
    have key : ∀ k ∈ ((([HLine.domain c 0, .sends c links, .asks c questions] ++ entryLine c e).map
        HLine.toDecl).filterMap DeclLine.key), k.2 = c := by
      intro k hk
      obtain ⟨d, hd, hk⟩ := List.mem_filterMap.mp hk
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
      rcases List.mem_append.mp hl with hl | hl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl <;> cases hk <;> rfl
      · rw [mem_entryLine hl] at hk
        cases hk
        rfl
    refine ⟨?_, nodup_crewLines links questions es (c + 1), fun a ha b hb he => ?_⟩
    · unfold entryLine
      split
      · show [(5, c), (16, c), (17, c), (22, c)].Nodup
        simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, Nat.reduceEqDiff, false_and, not_false_eq_true,
          List.not_mem_nil, List.nodup_nil, and_self, or_false]
      · show [(5, c), (16, c), (17, c)].Nodup
        simp only [List.nodup_cons, List.mem_cons, Prod.mk.injEq, Nat.reduceEqDiff, false_and, not_false_eq_true,
          List.not_mem_nil, List.nodup_nil, and_self, or_false]
    · subst he
      have h1 := key a ha
      have h2 := (key_crewLines hb).1
      omega

/-- No item is declared twice. -/
theorem nodup_with (limit parties : Nat) (links questions es : List Nat) :
    (((headerWith limit parties links questions es).map HLine.toDecl).filterMap DeclLine.key).Nodup := by
  rw [headerWith, List.map_append, List.filterMap_append, List.nodup_append]
  refine ⟨nodup_keys _ _ _ _, nodup_crewLines _ _ _ _, fun a ha b hb he => ?_⟩
  subst he
  obtain ⟨h1, h2⟩ := key_crewLines hb
  obtain ⟨d, hd, hk⟩ := List.mem_filterMap.mp ha
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd
  have hs := shape_head (es := []) hl
  generalize l.toDecl = d at hs hk
  have none : ∀ {c : Nat}, parties + 1 ≤ c → (c = 0 ∨ parties < c ∧ c ≤ parties + ([] : List Nat).length) → False := by
    intro c h1 h
    rw [List.length_nil] at h
    omega
  cases d with
  | domain c d =>
    cases hk
    rcases hs with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact none h1 h
    · exact Nat.not_succ_le_self _ (Nat.le_trans h1 h)
  | sends c cs => cases hk; exact none h1 hs.1
  | asks c cs => cases hk; exact none h1 hs.1
  | entry c l n => cases hs.2.2.symm.trans List.getElem?_nil
  | row i => cases hk
  | level | memLimit | outside | channel => cases hk; dsimp only at h2; omega
  | _ => exact hs.elim

end head

end Gabbro.Core.Lang.M0a
