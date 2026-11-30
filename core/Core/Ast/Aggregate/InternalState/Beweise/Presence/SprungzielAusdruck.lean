/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/SprungzielAusdruck.lean
  Subject:   Static targets of jump instructions in elaborated code, and their
             boundedness inside the fragment that emits them. Expression code
             has no back edges; its one jump, the short-circuit edge of `.logic`,
             targets the end of its own code. No definition, model or pinned
             statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypHerkunftCode
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The non-fall-through executable targets of a command at position `i`, as
    absolute positions. A conditional jump contributes only its taken edge, a
    loop test only its taken edge, and a call its return position; the implicit
    fall-through `i + 1` is deliberately not listed. The variant that includes
    fall-through is `typSprungZiele` in `TypSprungBasis`. -/
def schnittSprungZiele (b : Befehl) (i : Nat) : List Nat :=
  match b with
  | .springe distance => [i + distance]
  | .springeWenn _ _ distance => [i + distance]
  | .zurueckSprung distance => [i - distance]
  | .whileTest _ exit _ => [i + exit]
  | .forAnfang _ _ _ skipEmpty _ _ => [i + skipEmpty]
  | .forTest exit _ => [i + exit]
  | .forNaechster back _ => [i - back]
  | .definiere _ _ _ _ skip _ _ _ => [i + skip]
  | .waehleVariante _ _ _ _ branches => branches.map (fun (offset, _) => i + offset)
  | .rufe .. => [i + 1]
  | _ => []

/-- The backward-distance condition that lets a target shift with its source. -/
def schnittRueckDistanz (b : Befehl) (i : Nat) : Prop :=
  match b with
  | .zurueckSprung back => back ≤ i
  | .forNaechster back _ => back ≤ i
  | _ => True

/-- A valid back edge stays valid after its source is shifted right. -/
theorem schnittRueckDistanz_add (h : schnittRueckDistanz b i) (n : Nat) :
    schnittRueckDistanz b (n + i) := by
  cases b
  case zurueckSprung back =>
      simp only [schnittRueckDistanz] at h ⊢
      omega
  case forNaechster back index =>
      simp only [schnittRueckDistanz] at h ⊢
      omega
  all_goals simp only [schnittRueckDistanz]

/-- A shifted target never lies before the shift. -/
theorem schnittSprungZiele_ge {b : Befehl} {i n t : Nat}
    (hback : schnittRueckDistanz b i) (ht : t ∈ schnittSprungZiele b (n + i)) :
    n ≤ t := by
  cases b
  case springe distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case springeWenn src when distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case zurueckSprung distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      omega
  case whileTest src exit handler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case forAnfang lower upper index skipEmpty shadowed missingHandler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case forTest exit handler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case forNaechster back index =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      omega
  case definiere name ps res g skip m calls eff =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  case waehleVariante src name labels cs branches =>
      simp only [schnittSprungZiele, List.mem_map] at ht
      obtain ⟨⟨offset, bind⟩, mem, eq⟩ := ht
      omega
  case rufe name args bind =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht
      omega
  all_goals simp only [schnittSprungZiele, List.not_mem_nil] at ht

/-- A target list commutes with shifting the source position. -/
theorem schnittSprungZiele_verschoben {b : Befehl} {i n t : Nat}
    (hback : schnittRueckDistanz b i) (ht : t ∈ schnittSprungZiele b i) :
    n + t ∈ schnittSprungZiele b (n + i) := by
  cases b
  case springe distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case springeWenn src when distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case zurueckSprung distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      subst t
      simp only [schnittRueckDistanz] at hback
      omega
  case whileTest src exit handler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case forAnfang lower upper index skipEmpty shadowed missingHandler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case forTest exit handler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case forNaechster back index =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      subst t
      simp only [schnittRueckDistanz] at hback
      omega
  case definiere name ps res g skip m calls eff =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case waehleVariante src name labels cs branches =>
      simp only [schnittSprungZiele, List.mem_map] at ht ⊢
      obtain ⟨⟨offset, bind⟩, mem, rfl⟩ := ht
      exact ⟨⟨offset, bind⟩, mem, by omega⟩
  case rufe name args bind =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  all_goals simp only [schnittSprungZiele, List.not_mem_nil] at ht

/-- The inverse shift recovers the unshifted target. -/
theorem schnittSprungZiele_verschoben_zurueck {b : Befehl} {i n t : Nat}
    (hback : schnittRueckDistanz b i) (ht : n + t ∈ schnittSprungZiele b (n + i)) :
    t ∈ schnittSprungZiele b i := by
  cases b
  case springe distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case springeWenn src when distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case zurueckSprung distance =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      exact Nat.add_left_cancel ht
  case whileTest src exit handler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case forAnfang lower upper index skipEmpty shadowed missingHandler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case forTest exit handler =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case forNaechster back index =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      simp only [schnittRueckDistanz] at hback
      rw [Nat.add_sub_assoc hback n] at ht
      exact Nat.add_left_cancel ht
  case definiere name ps res g skip m calls eff =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  case waehleVariante src name labels cs branches =>
      simp only [schnittSprungZiele, List.mem_map] at ht ⊢
      obtain ⟨⟨offset, bind⟩, mem, eq⟩ := ht
      exact ⟨⟨offset, bind⟩, mem, by omega⟩
  case rufe name args bind =>
      simp only [schnittSprungZiele, List.mem_singleton] at ht ⊢
      omega
  all_goals simp only [schnittSprungZiele, List.not_mem_nil] at ht

/-- Every target stays inside the code and every back edge is valid. -/
def schnittZieleBeschraenkt (code : List Befehl) : Prop :=
  ∀ i b, code[i]? = some b →
    (∀ t ∈ schnittSprungZiele b i, t ≤ code.length) ∧ schnittRueckDistanz b i

theorem schnittZieleBeschraenkt.nil : schnittZieleBeschraenkt [] := by
  intro i b lookup
  simp only [List.getElem?_nil, reduceCtorEq] at lookup

theorem schnittZieleBeschraenkt.ohneZiel (b : Befehl)
    (h : schnittSprungZiele b 0 = []) : schnittZieleBeschraenkt [b] := by
  intro i cmd lookup
  cases i with
  | zero =>
      have eq : b = cmd := Option.some.inj (by simpa using lookup)
      subst cmd
      constructor
      · intro t ht
        rw [h] at ht
        cases ht
      · cases b <;> simp only [schnittSprungZiele, schnittRueckDistanz, Nat.zero_sub] at h ⊢
        case forNaechster back index => cases h
        case zurueckSprung back => cases h
  | succ i => simp only [List.getElem?_cons_succ, List.getElem?_nil,
      reduceCtorEq] at lookup

theorem schnittZieleBeschraenkt.append {a b : List Befehl}
    (ha : schnittZieleBeschraenkt a) (hb : schnittZieleBeschraenkt b) :
    schnittZieleBeschraenkt (a ++ b) := by
  intro i cmd lookup
  by_cases left : i < a.length
  · have inA : a[i]? = some cmd := (List.getElem?_append_left left).symm.trans lookup
    obtain ⟨boundA, backA⟩ := ha i cmd inA
    refine ⟨?_, backA⟩
    intro t ht
    have le := boundA t ht
    simp only [List.length_append]
    omega
  · have iEq : i = a.length + (i - a.length) := by omega
    have inB : b[i - a.length]? = some cmd := by
      rw [List.getElem?_append_right (Nat.le_of_not_gt left)] at lookup
      exact lookup
    obtain ⟨boundB, backB⟩ := hb (i - a.length) cmd inB
    have backCombined : schnittRueckDistanz cmd i := by
      rw [iEq]
      exact schnittRueckDistanz_add backB a.length
    refine ⟨?_, backCombined⟩
    intro t ht
    have hge : a.length ≤ t := schnittSprungZiele_ge backB (iEq ▸ ht)
    have ht0 : t - a.length ∈ schnittSprungZiele cmd (i - a.length) := by
      apply schnittSprungZiele_verschoben_zurueck backB
      rw [Nat.add_sub_of_le hge]
      exact iEq ▸ ht
    have le0 := boundB (t - a.length) ht0
    simp only [List.length_append]
    omega

/-- The one jump an expression emits: the short-circuit edge of `.logic`. Its
    taken target is the end of the whole expression; its fall-through is one
    past the jump, still inside the code. -/
private theorem ausdruckGut_logic (slot : Nat) (op : Logic)
    (left right : Expr scope .bool)
    (hl : schnittZieleBeschraenkt (expr slot left).code)
    (hr : schnittZieleBeschraenkt (expr slot right).code) :
    schnittZieleBeschraenkt
      (((expr slot left).code ++
        [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]) ++
        (expr slot right).code) := by
  intro i b lookup
  constructor
  · intro t ht
    by_cases hL : i < (expr slot left).code.length
    · have outer : i < ((expr slot left).code ++
          [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega
      have h1 := lookup
      rw [List.getElem?_append_left outer] at h1
      have inL : (expr slot left).code[i]? = some b := by
        simpa only [List.getElem?_append_left hL] using h1
      have le := (hl i b inL).1 t ht
      simp only [List.length_append, List.length_cons, List.length_nil,
        Nat.zero_add, Nat.add_zero]
      omega
    · have hiL : (expr slot left).code.length ≤ i := by omega
      by_cases hSw : i = (expr slot left).code.length
      · subst i
        have eqb : b = Befehl.springeWenn slot op.skips
            ((expr slot right).code.length + 1) := by
          have here : ((expr slot left).code ++
              [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)])[
                (expr slot left).code.length]? =
              some (Befehl.springeWenn slot op.skips
                ((expr slot right).code.length + 1)) := by
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
          have outer : (expr slot left).code.length < ((expr slot left).code ++
              [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
            omega
          have h1 := lookup
          rw [List.getElem?_append_left outer] at h1
          exact Option.some.inj (h1.symm.trans here)
        subst b
        simp only [schnittSprungZiele, List.mem_cons, List.mem_singleton,
          List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;>
          simp only [List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add, Nat.add_zero] <;> omega
      · have hiSw : (expr slot left).code.length + 1 ≤ i := by omega
        let j := i - ((expr slot left).code.length + 1)
        have outerLe : ((expr slot left).code ++
            [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length ≤ i := by
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          omega
        have h1 := lookup
        rw [List.getElem?_append_right outerLe] at h1
        have inR : (expr slot right).code[j]? = some b := by
          simpa only [j, List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add] using h1
        have hback := (hr j b inR).2
        have jEq : i = (expr slot left).code.length + 1 + j := by omega
        have hge : (expr slot left).code.length + 1 ≤ t := by
          apply schnittSprungZiele_ge hback
          exact jEq ▸ ht
        have ht0 : t - ((expr slot left).code.length + 1) ∈ schnittSprungZiele b j := by
          apply schnittSprungZiele_verschoben_zurueck hback
          rw [Nat.add_sub_of_le hge]
          exact jEq ▸ ht
        have le0 := (hr j b inR).1 (t - ((expr slot left).code.length + 1)) ht0
        simp only [List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add, Nat.add_zero]
        omega
  · by_cases hL : i < (expr slot left).code.length
    · have outer : i < ((expr slot left).code ++
          [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        omega
      have h1 := lookup
      rw [List.getElem?_append_left outer] at h1
      have inL : (expr slot left).code[i]? = some b := by
        simpa only [List.getElem?_append_left hL] using h1
      exact (hl i b inL).2
    · have hiL : (expr slot left).code.length ≤ i := by omega
      by_cases hSw : i = (expr slot left).code.length
      · subst i
        have eqb : b = Befehl.springeWenn slot op.skips
            ((expr slot right).code.length + 1) := by
          have here : ((expr slot left).code ++
              [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)])[
                (expr slot left).code.length]? =
              some (Befehl.springeWenn slot op.skips
                ((expr slot right).code.length + 1)) := by
            simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero]
          have outer : (expr slot left).code.length < ((expr slot left).code ++
              [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length := by
            simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
            omega
          have h1 := lookup
          rw [List.getElem?_append_left outer] at h1
          exact Option.some.inj (h1.symm.trans here)
        subst b
        simp only [schnittRueckDistanz]
      · have hiSw : (expr slot left).code.length + 1 ≤ i := by omega
        let j := i - ((expr slot left).code.length + 1)
        have outerLe : ((expr slot left).code ++
            [Befehl.springeWenn slot op.skips ((expr slot right).code.length + 1)]).length ≤ i := by
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
          omega
        have h1 := lookup
        rw [List.getElem?_append_right outerLe] at h1
        have inR : (expr slot right).code[j]? = some b := by
          simpa only [j, List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add] using h1
        have jEq : i = (expr slot left).code.length + 1 + j := by omega
        have backCombined : schnittRueckDistanz b i := by
          rw [jEq]
          exact schnittRueckDistanz_add (hr j b inR).2
            ((expr slot left).code.length + 1)
        exact backCombined

theorem expr_zieleBeschraenkt (slot : Nat) (tree : Expr scope type) :
    schnittZieleBeschraenkt (expr slot tree).code := by
  refine @Expr.rec scope
    (fun _ t => ∀ slot, schnittZieleBeschraenkt (expr slot t).code)
    (fun _ t => ∀ slot, schnittZieleBeschraenkt (itemCode slot t).code)
    (fun _ _ t => ∀ slot, schnittZieleBeschraenkt (labeledCode slot t).code)
    (fun _ t => ∀ slot, schnittZieleBeschraenkt (caseCode slot t).code)
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue
    type tree slot
  case logic =>
    intros
    rename_i op left right leftIH rightIH slot
    simp only [expr, Fragment.anhaengen, Fragment.einzel]
    exact ausdruckGut_logic slot op left right (leftIH slot) (rightIH slot)
  all_goals
    intros
    try simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen,
      Fragment.einzel]
    repeat' first
      | apply schnittZieleBeschraenkt.append
      | exact schnittZieleBeschraenkt.nil
      | solve_by_elim
      | apply schnittZieleBeschraenkt.ohneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]

end Gabbro.Core.Ast.InternalState
