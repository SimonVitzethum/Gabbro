/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypAusdruckBeweis.lean
  Subject:   The scalar and text forms of the guard-free typed expression walk. Guards
             carried by the elaborated type are discharged from that type; the two text
             index forms consume the explicit checker bounds. No definition, model or
             pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypAusdruck

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog ExpressionAggregates

variable {scope : Scope} {env : Umgebung scope} {slot : Nat}

private theorem textReadback (capacity : Nat) (text : TextValue capacity) :
    wertAls (.text capacity) ⟨.text capacity, text⟩ = some text := by
  cases text with
  | mk bytes bound =>
    simp only [wertAls, dif_pos bound]
    rfl

theorem typ_literal (value : Nat) : TypAusdruck env slot (.lit value) :=
  TypBewachter.wert ((Expr.lit value).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_negativeLit (value : Nat) : TypAusdruck env slot (.negativeLit value) :=
  TypBewachter.wert ((Expr.negativeLit value).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_trueLit : TypAusdruck env slot (.trueLit (scope := scope)) :=
  TypBewachter.wert ((Expr.trueLit (scope := scope)).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_falseLit : TypAusdruck env slot (.falseLit (scope := scope)) :=
  TypBewachter.wert ((Expr.falseLit (scope := scope)).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_variable (ref : Local scope type) (visible : ref.visible)
    (ordinary : ordinaryLocal ref.binding.name) :
    TypAusdruck env slot (.variable ref visible ordinary) := by
  refine TypBewachter.wert (env ref) ?_
  intro pre post frame position active loaded _
  have found : frame.lokale[ref.index]? = some (some (⟨type, env ref⟩ : Dynamisch)) :=
    loaded ref.index ⟨type, env ref⟩ (by
      simp only [Expr.LeseAnforderungen, List.mem_singleton])
  simp only [Expr.wert, Befehl.auswerten, Rahmen.schreibe, found,
    Option.join, Option.bind_some, id_eq]

theorem typ_neg (operand : TypAusdruck env slot tree) : TypAusdruck env slot (.neg tree) := by
  refine TypBewachter.einOperand operand ((Expr.neg tree).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue] at entry
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, entry, Option.bind_some,
    alsGanzzahl, Option.map_some, Ganzzahl.pack]

theorem typ_not (operand : TypAusdruck env slot tree) : TypAusdruck env slot (.not tree) := by
  refine TypBewachter.einOperand operand ((Expr.not tree).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue] at entry
  simp only [Expr.wert, Befehl.auswerten, entry, Option.bind_some, alsBoolean, Option.map_some]
  rfl

theorem typ_arithmetic (op : Arith) (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) b) : TypAusdruck env slot (.binary op a b) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.binary op a b).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, first, second, Option.bind_some,
    alsGanzzahl, bind, Option.bind, pure, Ganzzahl.pack]
  rfl

theorem typ_div (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) (b : Expr scope (.int lo hi)))
    (nonzero : Divisor lo hi) : TypAusdruck env slot (.div a b nonzero) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.div a b nonzero).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  have admitted : 1 ≤ lo ∨ hi ≤ -1 := nonzero
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, first, second, Option.bind_some,
    alsGanzzahl, bind, Option.bind, pure, dif_pos admitted]

theorem typ_compare (op : Compare) (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) b) : TypAusdruck env slot (.compare op a b) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.compare op a b).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  simp only [Expr.wert, Befehl.auswerten, Rahmen.zahl, first, second, Option.bind_some,
    alsGanzzahl, bind, Option.bind, pure]

theorem typ_textLiteral (decoded : List Char) : TypAusdruck env slot (.textLiteral decoded) :=
  TypBewachter.wert ((Expr.textLiteral decoded).wert env) (fun _ _ _ _ _ _ _ => rfl)

theorem typ_textConcat (left : TypAusdruck env slot a)
    (right : TypAusdruck env (slot + 1) b) : TypAusdruck env slot (.textConcat a b) := by
  refine TypBewachter.zweiOperandenWert left right ((Expr.textConcat a b).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  simp only [Expr.wert, Befehl.auswerten, first, second, Option.bind_some,
    textReadback _ (a.wert env), textReadback _ (b.wert env), bind, Option.bind, pure]

theorem typ_textLength (operand : TypAusdruck env slot tree) :
    TypAusdruck env slot (.textLength tree) := by
  refine TypBewachter.einOperand operand ((Expr.textLength tree).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue] at entry
  simp only [Expr.wert, Befehl.auswerten, entry, Option.bind_some,
    textReadback _ (tree.wert env), Option.map_some]
  rfl

theorem typ_textIndex {base : Expr scope (.text capacity)} {offset : Expr scope (.int lo hi)}
    (baseFree : base.WaechterFrei env) (offsetFree : offset.WaechterFrei env)
    (bound : (if (offset.wert env).wert < 0 then (base.wert env).bytes.size
      else (offset.wert env).wert.toNat) < (base.wert env).bytes.size)
    (baseTyp : TypAusdruck env slot base) (offsetTyp : TypAusdruck env (slot + 1) offset) :
    TypAusdruck env slot (.textIndex base offset) := by
  refine TypBewachter.zweiOperandenWert baseTyp offsetTyp ((Expr.textIndex base offset).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨first, second⟩
  simp only [TemporaryValue] at first second
  let text := base.wert env
  let index := (offset.wert env).wert
  have nonnegative : ¬ index < 0 := by
    intro negative
    have negative' : (offset.wert env).wert < 0 := by simpa only [index] using negative
    have impossible : (base.wert env).bytes.size < (base.wert env).bytes.size := by
      simpa only [if_pos negative'] using bound
    exact (Nat.lt_irrefl _ impossible)
  have fits : index.toNat < text.bytes.size := by
    simpa only [if_neg nonnegative, text, index] using bound
  have read : text.bytes[index.toNat]? = some (text.bytes[index.toNat]'fits) :=
    getElem?_pos text.bytes index.toNat fits
  dsimp only [index, text] at nonnegative read
  simp only [Befehl.auswerten, Id.run, Rahmen.zahl, first, second, Option.bind_some,
    textReadback _ (base.wert env), alsGanzzahl, Expr.wert, if_neg nonnegative, read,
    Option.getD_some]
  rfl

theorem typ_substring {base : Expr scope (.text capacity)}
    {first : Expr scope (.int lo₁ hi₁)} {last : Expr scope (.int lo₂ hi₂)}
    (bound : 0 ≤ (first.wert env).wert ∧ (first.wert env).wert ≤ (last.wert env).wert ∧
      (last.wert env).wert ≤ ((base.wert env).bytes.size : Int))
    (baseTyp : TypAusdruck env slot base) (firstTyp : TypAusdruck env (slot + 1) first)
    (lastTyp : TypAusdruck env (slot + 2) last) :
    TypAusdruck env slot (.substring base first last) := by
  let left := (expr slot base).code ++ (expr (slot + 1) first).code
  let middle := (expr (slot + 2) last).code
  let observedBase := TemporaryValue slot (base.wert env)
  let observedFirst := TemporaryValue (slot + 1) (first.wert env)
  let observedLast := TemporaryValue (slot + 2) (last.wert env)
  have operands : TypBewachter slot (left ++ middle)
      (base.LeseAnforderungen env ++ first.LeseAnforderungen env ++ last.LeseAnforderungen env)
      (fun _ => True)
      (fun frame => observedBase frame ∧ observedFirst frame ∧ observedLast frame) := by
    have combined : TypBewachter slot ((expr slot base).code ++ (expr (slot + 1) first).code)
        (base.LeseAnforderungen env ++ first.LeseAnforderungen env) (fun _ => True)
        (fun frame => TemporaryValue slot (base.wert env) frame ∧
          TemporaryValue (slot + 1) (first.wert env) frame) :=
      TypBewachter.zweiOperanden baseTyp firstTyp
    have lastReady : TypBewachter (slot + 2) middle (last.LeseAnforderungen env)
        (fun frame => TemporaryValue slot (base.wert env) frame ∧
          TemporaryValue (slot + 1) (first.wert env) frame)
        (observedLast) := by
      refine TypBewachter.eingang lastTyp (fun _ _ => ?_)
      exact trivial
    refine TypBewachter.anhaengen combined lastReady ?_ ?_ (by omega) ?_
    · intro frame h i v mem
      exact h i v (by
        have split : (i, v) ∈ base.LeseAnforderungen env ∨ (i, v) ∈ first.LeseAnforderungen env := by
          simpa only [List.mem_append] using mem
        simp only [List.mem_append]
        exact Or.inl split)
    · intro frame h i v mem
      exact h i v (by
        simp only [List.mem_append]
        exact Or.inr mem)
    · intro previous after values final preserve
      exact ⟨(preserve slot (by omega)).trans values.1,
        (preserve (slot + 1) (by omega)).trans values.2, final⟩
  refine TypBewachter.anhaengen operands
    (TypBewachter.wert ((Expr.substring base first last).wert env) ?_)
    (fun _ h => h) (fun _ h => h) (Nat.le_refl _) (fun _ _ _ found _ => found)
  intro pre post frame position active loaded entry
  rcases entry with ⟨baseValue, firstValue, lastValue⟩
  simp only [observedBase, observedFirst, observedLast, TemporaryValue] at baseValue firstValue lastValue
  let text := base.wert env
  let lower := (first.wert env).wert
  let upper := (last.wert env).wert
  have allowed : 0 ≤ (first.wert env).wert ∧ (first.wert env).wert ≤ (last.wert env).wert ∧
      (last.wert env).wert ≤ ((base.wert env).bytes.size : Int) := by
    simpa only [lower, upper, text] using bound
  simp only [Befehl.auswerten, Id.run, Rahmen.zahl, baseValue, firstValue, lastValue,
    Option.bind_some, textReadback _ (base.wert env), alsGanzzahl, Expr.wert, if_pos allowed]
  rfl

theorem typ_optionIsSome (ref : Local scope (indexOptionType count)) (visible : ref.visible)
    (ordinary : ordinaryLocal ref.binding.name) :
    TypAusdruck env slot (.optionIsSome ref visible ordinary) := by
  refine TypBewachter.einOperand (typ_variable ref visible ordinary)
    ((Expr.optionIsSome ref visible ordinary).wert env) ?_
  intro pre post frame position active loaded entry
  simp only [TemporaryValue, Expr.wert] at entry
  simp only [Expr.wert, Befehl.auswerten, entry, Option.bind_some, indexOptionType,
    wertAls, dif_pos rfl, bind, Option.bind, pure, dif_pos trivial]

theorem typ_arrayIndex {element : Ty .value} {count : Nat} {lo hi : Int}
    {base : Expr scope (.array element count)} {index : Expr scope (.int lo hi)}
    (lower : 0 ≤ lo) (upper : hi < (count : Int))
    (baseTyp : TypAusdruck env slot base) (indexTyp : TypAusdruck env (slot + 1) index) :
    TypAusdruck env slot (Expr.arrayIndex (count := count) (lo := lo) (hi := hi) base index lower upper) := by
  refine TypBewachter.zweiOperandenWert baseTyp indexTyp
    ((Expr.arrayIndex (count := count) (lo := lo) (hi := hi) base index lower upper).wert env) ?_
  intro pre post frame position active loaded entry
  rcases entry with ⟨baseValue, indexValue⟩
  simp only [TemporaryValue] at baseValue indexValue
  have nonnegative : ¬ (index.wert env).wert < 0 :=
    Int.not_lt_of_ge (Int.le_trans lower (index.wert env).unten)
  let position := indexPosition (index.wert env) lower upper
  have inside : (index.wert env).wert.toNat < count := position.isLt
  simp only [Befehl.auswerten, Rahmen.zahl, baseValue, indexValue, Option.bind_some,
    wertAls_selbst (base.wert env), alsGanzzahl, if_neg nonnegative, dif_pos inside,
    Expr.wert, indexPosition, bind, Option.bind, pure]

end Gabbro.Core.Ast.InternalState
