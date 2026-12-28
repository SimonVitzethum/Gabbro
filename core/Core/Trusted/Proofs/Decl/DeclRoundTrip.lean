module

public import Core.Staged.Decl.PrintDecl
public import Core.Trusted.Proofs.Decl.PrintDeclTheorems
public import Core.Trusted.Proofs.Decl.DeviceNamesTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  The declaration word round trip: `declOfWords` reads the printed words of every printable
  declaration back.
-/

theorem declOfWords_constTime {n : Nat} :
    declOfWords (declWordsOf (.constTime n)) = some (.constTime n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_budget {d : Domain} {n : Nat} :
    declOfWords (declWordsOf (.budget d n)) = some (.budget d n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_memLimit {d : Domain} {n : Nat} :
    declOfWords (declWordsOf (.memLimit d n)) = some (.memLimit d n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_holdLimit {l : Lock} {n : Nat} :
    declOfWords (declWordsOf (.holdLimit l n)) = some (.holdLimit l n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_outside {c : Ctx} {k : Nat} :
    declOfWords (declWordsOf (.outside c k)) = some (.outside c k) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_domain {c : Ctx} {d : Domain} :
    declOfWords (declWordsOf (.domain c d)) = some (.domain c d) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_row {i : Nat} :
    declOfWords (declWordsOf (.row i)) = some (.row i) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_release {c : Ctx} {ch : Nat} :
    declOfWords (declWordsOf (.release c ch)) = some (.release c ch) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_level {d : Domain} {n : Nat} :
    declOfWords (declWordsOf (.level d n)) = some (.level d n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_reveal {c : Ctx} {n : Nat} :
    declOfWords (declWordsOf (.reveal c n)) = some (.reveal c n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_terminates {c : Ctx} :
    declOfWords (declWordsOf (.terminates c)) = some (.terminates c) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_endless {c : Ctx} :
    declOfWords (declWordsOf (.endless c)) = some (.endless c) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_items {c : Nat} :
    declOfWords (declWordsOf (.items c)) = some (.items c) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil,
      List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq,
      String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_expected {c : Ctx} {b : Nat} :
    declOfWords (declWordsOf (.expected c b)) = some (.expected c b) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_share {d : Domain} {n : Nat} :
    declOfWords (declWordsOf (.share d n)) = some (.share d n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_os {n : Nat} :
    declOfWords (declWordsOf (.os n)) = some (.os n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_label {q n : Nat} :
    declOfWords (declWordsOf (.label q n)) = some (.label q n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_durable {b n : Nat} :
    declOfWords (declWordsOf (.durable b n)) = some (.durable b n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_switch {d e : Nat} :
    declOfWords (declWordsOf (.switch d e)) = some (.switch d e) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_entry {c line n : Nat} :
    declOfWords (declWordsOf (.entry c line n)) = some (.entry c line n) := by
  by_cases hn : n = 1
  · subst hn
    simp only [declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq,
      Char.reduceEq, and_false, false_and, and_true, true_and, ↓reduceIte]
  · simp only [declOfWords, declWordsOf, declList, List.map_cons, List.map_nil, natOfChars_numWord, beq_iff_eq, hn,
      String.reduceToList, List.cons.injEq, Char.reduceEq, and_false, false_and, and_true, true_and, ↓reduceIte]

theorem declOfWords_deviceBase {b : Nat} :
    declOfWords (declWordsOf (.deviceBase b)) = some (.deviceBase b) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_deterministic :
    declOfWords (declWordsOf .deterministic) = some .deterministic := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_opens {timing : Bool} :
    declOfWords (declWordsOf (.opens timing)) = some (.opens timing) := by
  cases timing <;> simp only [Bool.false_eq_true, declOfWords, declWordsOf, beq_iff_eq, String.reduceToList,
    List.cons.injEq, Char.reduceEq, and_false, false_and, ↓reduceIte]

theorem declOfWords_privacy {q p r : Nat} :
    declOfWords (declWordsOf (.privacy q p r)) = some (.privacy q p r) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_channel {n p l : Nat} :
    declOfWords (declWordsOf (.channel n p l)) = some (.channel n p l) := by
  simp only [declOfWords, declWordsOf, declList, List.map_cons, List.map_nil, natOfChars_numWord, beq_iff_eq,
    String.reduceToList, List.cons.injEq, Char.reduceEq, and_false, false_and, and_true, true_and, ↓reduceIte]

theorem declOfWords_guess {q p r k : Nat} :
    declOfWords (declWordsOf (.guess q p r k)) = some (.guess q p r k) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_ends {c : Ctx} {n p r : Nat} :
    declOfWords (declWordsOf (.ends c n p r)) = some (.ends c n p r) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_recover {atoms : List RecoverAtom} (h : atoms ≠ []) :
    declOfWords (declWordsOf (.recover atoms)) = some (.recover atoms) := by
  cases atoms with
  | nil => exact absurd rfl h
  | cons a rest =>
    cases rest with
    | nil =>
      cases a <;> simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, printAtoms, atomWords, List.append_nil,
        declList]
      all_goals
        show Option.map DeclLine.recover ((atomOf _ _ _).map fun x => [x]) = _
        simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, atomOf_eq, atomOf_ne, atomOf_le, Option.map_some]
    | cons b rest =>
      have hj : printAtoms (a :: b :: rest) =
          atomWords a ++ "or".toList :: printAtoms (b :: rest) := by
        simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, printAtoms, List.append_nil]
      have hatoms : atomsOf (printAtoms (a :: b :: rest)) = some (a :: b :: rest) :=
        atomsOf_printAtoms (List.cons_ne_nil _ _)
      cases a <;> simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons,
        id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons,
        declOfWords, declWordsOf, hj, atomWords, List.cons_append, List.nil_append, declList,
        false_implies, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq,
        Bool.or_eq_true, and_false, false_and, and_true, true_and, or_true, true_or, or_false,
        false_or, ite_true, ite_false]
      all_goals
        have hatoms' : atomsOf (atomWords _ ++ "or".toList :: printAtoms (b :: rest)) =
            some (_ :: b :: rest) := hj ▸ hatoms
        simp only [atomWords, List.cons_append, List.nil_append, String.reduceToList] at hatoms'
        simp only [hatoms', Option.map_some]

theorem declOfWords_random {q : Nat} {ws : List Nat} (h : ws ≠ []) :
    declOfWords (declWordsOf (.random q ws)) = some (.random q ws) := by
  have hne : (ws.map some).isEmpty = false := by
    cases ws with
    | nil => exact absurd rfl h
    | cons x xs => rfl
  cases ws with
  | nil => exact absurd rfl h
  | cons w ws =>
    cases ws with
    | nil =>
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, hne, Bool.not_false,
        Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
    | cons x xs =>
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, hne, Bool.not_false,
        Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_protocol {ch : Nat} {ts : List (Nat × Nat × Nat)} :
    declOfWords (declWordsOf (.protocol ch ts)) = some (.protocol ch ts) := by
  cases ts with
  | nil =>
    simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
      flatten3Word, flatten3N, triplesOf, flatten3Word_map_natOfChars, all_isSome_map_some, flatten3N_length_mod, List.length_map,
      filterMap_some_map, triplesOf_flatten3N, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
  | cons t ts =>
    have hlen3 : ((flatten3N ts).length + 1 + 1 + 1) % 3 = 0 := by
      have h0 := flatten3N_length_mod ts
      rw [show (flatten3N ts).length + 1 + 1 + 1 = (flatten3N ts).length + 3 from rfl,
        Nat.add_mod_right, h0]
    simp only [List.length_cons, hlen3, show decide ((0 : Nat) = 0) = true from rfl,List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
      flatten3Word, flatten3N, triplesOf, flatten3Word_map_natOfChars, all_isSome_map_some, flatten3N_length_mod, List.length_map,
      filterMap_some_map, triplesOf_flatten3N, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_sends {c : Ctx} {chs : List Nat} :
    declOfWords (declWordsOf (.sends c chs)) = some (.sends c chs) := by
  cases chs with
  | nil =>
    simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
    | cons y ys =>
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_asks {c : Ctx} {qs : List Nat} :
    declOfWords (declWordsOf (.asks c qs)) = some (.asks c qs) := by
  cases qs with
  | nil =>
    simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
  | cons x xs =>
    cases xs with
    | nil =>
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
    | cons y ys =>
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

theorem declOfWords_device {d : Gabbro.Core.LibAB.Device} {c : Ctx} {ps : List Nat}
    (h : ps.length ≤ 12) :
    declOfWords (declWordsOf (.device d c ps)) = some (.device d c ps) := by
  cases ps with
  | nil =>
    simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
      deviceOfName_nameOfDevice, natOfChars_nameOfDevice, map_numWord_natOfChars, all_isSome_map_some, filterMap_some_map,
        show decide ((0 : Nat) ≤ 12) = true from rfl,
      List.length_map, h, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
  | cons x xs =>
    cases xs with
    | nil =>
      have hlen : [numWord x].length ≤ 12 := by
        simpa only [List.length_cons, List.length_nil] using h
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        deviceOfName_nameOfDevice, natOfChars_nameOfDevice, map_numWord_natOfChars, List.all_map, all_isSome_map_some, filterMap_some_map,
        show decide ((0 : Nat) ≤ 12) = true from rfl,
        List.length_map, hlen, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
    | cons y ys =>
      have hlen : (numWord x :: numWord y :: List.map numWord ys).length ≤ 12 := by
        simpa only [List.length_cons, List.length_map] using h
      have hall : (List.map numWord ys).all (fun w => (natOfChars w).isSome) = true := by
        rw [List.all_map]
        simp only [Function.comp_def, natOfChars_numWord, Option.isSome_some]
        rw [List.all_eq_true]
        intro x _
        rfl
      simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord,
        deviceOfName_nameOfDevice, natOfChars_nameOfDevice, map_numWord_natOfChars, List.all_map, all_isSome_map_some, filterMap_some_map,
        show decide ((0 : Nat) ≤ 12) = true from rfl,
        List.length_map, hlen, hall, filterMap_natOfChars_map_numWord, Bool.true_and, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]
theorem declOfWords_session {ch q : Nat} {side : Bool}
    {ts : List (Nat × Bool × Nat × Nat)} :
    declOfWords (declWordsOf (.session ch q side ts)) = some (.session ch q side ts) := by
  cases side <;> cases ts <;> simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord, Bool.false_eq_true, eq_self_iff_true, ite_false, ite_true, decide_true,
    flatten4Word_map_natOfChars, all_isSome_map_some, flatten4N_length_mod, List.length_map,
    filterMap_some_map, quadsOf_flatten4N, dirsOk_flatten4N, Bool.true_and,
    show decide ((1 : Nat) ≤ 1) = true from rfl, show decide ((0 : Nat) ≤ 1) = true from rfl,
    show ((1 : Nat) == 1) = true from rfl, show ((0 : Nat) == 1) = false from rfl, boolWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]


theorem declOfWords_faults {k : Nat} {point : Option Nat} :
    declOfWords (declWordsOf (.faults k point)) = some (.faults k point) := by
  cases point <;> simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, declList, List.map_cons, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]


theorem declOfWords_isolated {n : Nat} :
    declOfWords (declWordsOf (.isolated n)) = some (.isolated n) := by
  simp only [List.filterMap_nil, List.all_nil, List.length_nil, List.filterMap_cons, id_eq, decide_true, List.map_nil, List.all_cons, Option.isSome_some, List.isEmpty_cons, declOfWords, declWordsOf, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, Bool.or_eq_true,
      and_false, false_and, and_true, true_and, or_true, true_or, or_false, false_or,
      ite_true, ite_false]

/-- `declOfWords` reads the printed words of every printable declaration back. -/
theorem declOfWords_printDecl {d : DeclLine} (h : DeclPrintable d) :
    declOfWords (declWordsOf d) = some d := by
  cases d with
  | constTime n => exact declOfWords_constTime
  | budget d n => exact declOfWords_budget
  | memLimit d n => exact declOfWords_memLimit
  | holdLimit l n => exact declOfWords_holdLimit
  | outside c k => exact declOfWords_outside
  | domain c d => exact declOfWords_domain
  | row i => exact declOfWords_row
  | recover atoms => exact declOfWords_recover h
  | release c ch => exact declOfWords_release
  | level d n => exact declOfWords_level
  | reveal c n => exact declOfWords_reveal
  | channel n p l => exact declOfWords_channel
  | deterministic => exact declOfWords_deterministic
  | random q ws => exact declOfWords_random h
  | ends c n p r => exact declOfWords_ends
  | terminates c => exact declOfWords_terminates
  | endless c => exact declOfWords_endless
  | items c => exact declOfWords_items
  | expected c b => exact declOfWords_expected
  | privacy q p r => exact declOfWords_privacy
  | guess q p r k => exact declOfWords_guess
  | protocol ch ts => exact declOfWords_protocol
  | share d n => exact declOfWords_share
  | device d c ps => exact declOfWords_device h
  | deviceBase b => exact declOfWords_deviceBase
  | session ch q side ts => exact declOfWords_session
  | sends c chs => exact declOfWords_sends
  | asks c qs => exact declOfWords_asks
  | faults k point => exact declOfWords_faults
  | os n => exact declOfWords_os
  | label q n => exact declOfWords_label
  | durable b n => exact declOfWords_durable
  | switch d e => exact declOfWords_switch
  | entry c line n => exact declOfWords_entry
  | isolated n => exact declOfWords_isolated
  | opens timing => exact declOfWords_opens


/-- A uniform draw below `n` is declared by its size: every value has the weight one. -/
theorem declOfWords_uniform {q n : Nat} :
    declOfWords ["uniform".toList, numWord q, numWord n] = some (.random q (List.replicate n 1)) := by
  simp only [declOfWords, natOfChars_numWord, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq,
      and_false, false_and, and_true, true_and, ite_true, ite_false]

/-- The declared weights of a uniform draw below `n` add up to `n`, one for each of its `n` values. -/
theorem uniform_weights (n : Nat) : (List.replicate n 1).sum = n ∧ (List.replicate n 1).length = n := by
  refine ⟨?_, List.length_replicate⟩
  rw [List.sum_replicate_nat, Nat.mul_one]
