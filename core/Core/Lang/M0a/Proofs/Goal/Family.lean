module

public import Core.Lang.M0a.Proofs.Decls.Well

/-
  Families of contexts: one entry line for many context numbers. In a well-formed text every member of a family stands
  for its first one (`headOfText_member`), so its lines, its domain and its code are those of the first; machine S names
  a member by the number the start passed (`ctxOf_member`). And such a text exists (`family_erfuellbar`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core

theorem mem_families {t : String} {c l n : Nat} :
    (c, l, n) ∈ familiesOfText t ↔ some (DeclLine.entry c l n) ∈ declsOf t := by
  rw [familiesOfText, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, he⟩
    obtain ⟨o, ho, hx⟩ := List.mem_filterMap.mp hd
    cases d with
    | entry c' l' n' => cases he; cases hx; exact ho
    | _ => cases he
  · exact fun h => ⟨.entry c l n, List.mem_filterMap.mpr ⟨_, h, rfl⟩, rfl⟩

/-- **The families of a well-formed text lie apart**: the lines of the text speak of each member through the first
    context of its family. -/
theorem headOfText_member {t : String} (hw : DeclsWellFormed t) {c l n d : Nat} (h : (c, l, n) ∈ familiesOfText t)
    (h1 : c ≤ d) (h2 : d < c + n) : headOfText t d = c := by
  obtain ⟨-, -, -, -, -, -, -, hf, -⟩ := hw
  rw [headOfText]
  cases hq : (familiesOfText t).find? fun f => decide (f.1 ≤ d ∧ d < f.1 + f.2.2) with
  | none => exact absurd (decide_eq_true (And.intro h1 h2)) (List.find?_eq_none.mp hq _ h)
  | some f =>
    obtain ⟨c', l', n'⟩ := f
    have h3 : c' ≤ d ∧ d < c' + n' := by simpa only [decide_eq_true_eq] using List.find?_some hq
    have h4 := List.mem_of_find?_eq_some hq
    show c' = c
    rcases Nat.le_total c c' with h5 | h5
    · exact ((hf c l n (mem_families.mp h)).2.2.2 _ (mem_families.mp h4) (c', true) List.mem_cons_self h5
        (Nat.lt_of_le_of_lt h3.1 h2)).1
    · exact ((hf c' l' n' (mem_families.mp h4)).2.2.2 _ (mem_families.mp h) (c, true) List.mem_cons_self h5
        (Nat.lt_of_le_of_lt h1 h3.2)).1.symm

/-- Each member of a family begins at the code of the first one, and in its domain. -/
theorem family_same {t : String} (hw : DeclsWellFormed t) {c l n d : Nat} (h : (c, l, n) ∈ familiesOfText t)
    (h1 : c ≤ d) (h2 : d < c + n) : (elaborateText t).entry d = (elaborateText t).entry c ∧
      domainsOfText t d = domainsOfText t c := by
  have h3 : headOfText t d = headOfText t c := (headOfText_member hw h h1 h2).trans
    (headOfText_member hw h (Nat.le_refl c) (Nat.lt_of_le_of_lt h1 h2)).symm
  exact ⟨by unfold elaborateText; dsimp only; rw [h3], by rw [domainsOfText, domainsOfText, h3]⟩

/-- On machine S a thread that begins at the code of a family is of the member its start names. -/
theorem ctxOf_member (R : S.Rules) (t : String) {es : List (Nat × Nat × Nat)} {a c l n : Nat}
    (h : (es.find? fun e => ((S.formStarts R.template 0 0 (R.forms t)).find? fun f => f.1 == e.2.1).map Prod.snd ==
      some a) = some (c, l, n)) (h1 : 1 < n) (i : Nat) :
    R.ctxOf t es (a, i) = if i < n then some (c + i) else none := by
  rw [S.Rules.ctxOf]
  dsimp only
  rw [h]
  exact if_neg (Nat.ne_of_gt h1)

/-- The header of a text with a family: four contexts from number `1` on, whose code begins at line `5`. -/
def familyHead : List HLine := [.domain 0 0, .level 0 0, .domain 1 0, .more (.entry 1 5 4) rfl]

/-- A text with a family: context `0` stops, and so does each member. -/
def familyText : String := coreText familyHead (.atom .stop (.atom .stop .done))

/-- What the lines of this text say. -/
def FamilyShape : DeclLine → Prop
  | .domain c d => c ≤ 1 ∧ d = 0
  | .level d n => d = 0 ∧ n = 0
  | .entry c l n => c = 1 ∧ l = 5 ∧ n = 4
  | _ => False

theorem family_shape {d : DeclLine} (h : some d ∈ declsOf familyText) : FamilyShape d := by
  rw [familyText, declsOf_core (List.cons_ne_nil _ _)] at h
  simp only [familyHead, List.map_cons, List.map_nil, HLine.toDecl, List.mem_cons, Option.some.injEq, List.not_mem_nil,
    or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨Nat.zero_le _, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨Nat.le_refl _, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem family_wellFormed : DeclsWellFormed familyText := by
  have hh : familyHead ≠ [] := List.cons_ne_nil _ _
  have cls := @family_shape
  have small : ∀ {k : Nat}, k ≤ 5 → k < 2 ^ 64 := fun h => Nat.lt_of_le_of_lt h (Nat.lt_of_ble_eq_true rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact fun _ h => (cls h).elim
    | exact fun _ _ h => (cls h).elim
    | exact fun _ _ _ h => (cls h).elim
    | exact fun _ _ _ _ h => (cls h).elim
    | exact fun _ _ _ _ _ _ h => (cls h).elim
    | exact fun _ _ h _ => (cls h).elim
    | skip
  · intro d hd
    rw [familyText, declsOf_core hh] at hd
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hd
    rfl
  · exact fun _ _ _ _ _ h1 h2 => (cls h1).1.trans (cls h2).1.symm
  · intro c l n h
    obtain ⟨rfl, rfl, rfl⟩ := cls h
    refine ⟨Nat.succ_pos 3, Nat.le_of_lt (small (Nat.le_refl 5)), nofun, fun d hd q hq h1 _ => ?_⟩
    have h2 := cls hd
    cases d with
    | domain c d =>
      cases List.mem_singleton.mp hq
      exact ⟨Nat.le_antisymm h2.1 h1, fun _ => rfl⟩
    | entry c l n =>
      cases List.mem_singleton.mp hq
      exact ⟨h2.1, fun _ => rfl⟩
    | level => cases hq
    | _ => exact h2.elim
  · exact fun _ _ _ _ _ h => (cls h).elim
  · intro c l n h
    obtain ⟨rfl, rfl, rfl⟩ := cls h
    show ((rawLines familyText).takeWhile headerLine).length ≤ 5 ∧ 5 < (rawLines familyText).length
    rw [familyText, rawLines_core hh, takeWhile_core, List.length_map, coreLines, List.length_append, List.length_map,
      List.length_map]
    exact ⟨Nat.le_succ 4, Nat.lt_succ_self 5⟩
  · intro c d h
    obtain ⟨h1, rfl⟩ := cls h
    exact ⟨small (Nat.le_trans h1 (Nat.succ_le_succ (Nat.zero_le 4))), small (Nat.zero_le 5)⟩
  · intro d n h
    obtain ⟨rfl, rfl⟩ := cls h
    exact ⟨small (Nat.zero_le 5), small (Nat.zero_le 5)⟩
  · intro c l n h
    obtain ⟨rfl, rfl, _⟩ := cls h
    exact ⟨small (Nat.succ_le_succ (Nat.zero_le 4)), small (Nat.le_refl 5)⟩
  · rw [declLines, familyText, declsOf_core hh]
    simp only [familyHead, List.map_cons, List.map_nil, HLine.toDecl, List.filterMap_cons, id_eq, List.filterMap_nil,
      DeclLine.key, List.nodup_cons, List.mem_cons, Prod.mk.injEq, Nat.reduceEqDiff, Nat.zero_ne_one, false_and,
      and_false, not_false_eq_true, List.not_mem_nil, List.nodup_nil, and_self, or_false]
  · intro q p r c k h
    rcases h with h | ⟨g, h⟩ <;> exact (cls h).elim
  · intro q p r h
    rcases h with h | ⟨g, h⟩ <;> exact (cls h).elim
  · exact fun c => ⟨fun ⟨_, h⟩ => (cls h).elim, fun ⟨_, h⟩ => (cls h).elim⟩
  · rw [familyText, pieces_core hh, dropWhile_core]
    intro line hl
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hl
    exact .inl (declareLine_text l)

/-- **Satisfiable: a text with a family of four contexts is well formed**, and the lines about the first speak of each of
    the four. -/
theorem family_erfuellbar : DeclsWellFormed familyText ∧ (1, 5, 4) ∈ familiesOfText familyText ∧
    ∀ c, 1 ≤ c → c < 5 → headOfText familyText c = 1 := by
  have h : (1, 5, 4) ∈ familiesOfText familyText := by
    rw [mem_families, familyText, declsOf_core (List.cons_ne_nil _ _)]
    exact List.mem_map.mpr ⟨.more (.entry 1 5 4) rfl,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩
  exact ⟨family_wellFormed, h, fun c h1 h2 => headOfText_member family_wellFormed h h1 h2⟩

end Gabbro.Core.Lang.M0a
