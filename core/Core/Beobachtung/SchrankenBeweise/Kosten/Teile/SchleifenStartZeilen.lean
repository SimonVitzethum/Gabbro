module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The largest static pass bound recorded at a test address. -/
def grenzenMax : List (Nat × SchleifenGrenze) → Nat → Nat
  | [], _ => 0
  | (pc, bound) :: rest, target => max (if pc = target then bound.paesse else 0) (grenzenMax rest target)

theorem grenzenMax_mem {table : List (Nat × SchleifenGrenze)} {pc : Nat}
    {bound : SchleifenGrenze} (mem : (pc, bound) ∈ table) :
    bound.paesse ≤ grenzenMax table pc := by
  induction table with
  | nil => cases mem
  | cons head tail ih =>
    rcases head with ⟨q, row⟩
    simp only [List.mem_cons] at mem
    simp only [grenzenMax]
    rcases mem with same | tail
    · cases same
      rw [if_pos rfl]
      exact Nat.le_max_left _ _
    · exact (ih tail).trans (Nat.le_max_right _ _)

theorem grenzenMax_append (a b : List (Nat × SchleifenGrenze)) (pc : Nat) :
    grenzenMax (a ++ b) pc = max (grenzenMax a pc) (grenzenMax b pc) := by
  induction a with
  | nil => simp only [List.nil_append, grenzenMax, Nat.zero_max]
  | cons head tail ih =>
    rcases head with ⟨q, row⟩
    simp only [List.cons_append, grenzenMax, ih]
    exact (max_assoc _ _ _).symm

theorem grenzenMax_shift (a : List (Nat × SchleifenGrenze)) (pc shift : Nat) :
    grenzenMax (a.map (fun (q, row) => (q + shift, row))) (pc + shift) = grenzenMax a pc := by
  induction a with
  | nil => simp only [List.map_nil, grenzenMax]
  | cons head tail ih =>
    rcases head with ⟨q, row⟩
    simp only [List.map_cons, grenzenMax]
    by_cases h : q = pc
    · subst q
      rw [if_pos rfl, if_pos rfl, ih]
    · have hne : q + shift ≠ pc + shift := by omega
      rw [if_neg hne, if_neg h, ih]

theorem kostenRestZeile_wert_zahle (row : KostenRestZeile) (n : Nat) (counts : Nat → Option Nat) :
    (row.zahle n).wert counts = row.wert counts + n := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
  omega

private theorem vor_get (tail : KostenRestZeile) (n i : Nat) (hi : i < n) :
    (tail.vor n)[i]? = some (tail.zahle (n - i)) := by
  simp only [KostenRestZeile.vor, List.getElem?_map, List.getElem?_range hi, Option.map_some]

/-- No instruction of this code opens a statically bounded loop. -/
def OhneStart (code : List Befehl) : Prop :=
  ∀ b ∈ code, kostenTaktart b ≠ .schleifenStart

theorem OhneStart.nil : OhneStart [] := by
  intro _ h
  cases h

theorem OhneStart.append {a b : List Befehl} (left : OhneStart a) (right : OhneStart b) :
    OhneStart (a ++ b) := by
  intro instr mem
  rcases List.mem_append.mp mem with inside | inside
  · exact left instr inside
  · exact right instr inside

theorem OhneStart.einzeln {b : Befehl} (h : kostenTaktart b ≠ .schleifenStart) : OhneStart [b] := by
  intro c mem
  rw [List.mem_singleton] at mem
  simpa only [mem] using h

theorem OhneStart.not_at {code : List Befehl} {i : Nat} {b : Befehl}
    (free : OhneStart code) (head : code[i]? = some b) (start : kostenTaktart b = .schleifenStart) : False :=
  free b (List.mem_iff_getElem?.mpr ⟨i, head⟩) start

private theorem expr_ohneStart (slot : Nat) (e : Expr scope ty) : OhneStart (expr slot e).code := by
  refine @Expr.rec scope
    (fun _ tree => ∀ slot, OhneStart (expr slot tree).code)
    (fun _ items => ∀ slot, OhneStart (itemCode slot items).code)
    (fun _ _ items => ∀ slot, OhneStart (labeledCode slot items).code)
    (fun _ payload => ∀ slot, OhneStart (caseCode slot payload).code)
    ?lit ?binary ?trueLit ?falseLit ?«variable» ?negativeLit ?neg ?not ?div ?compare ?logic
    ?arrayValue ?arrayIndex ?tupleValue ?tupleField ?recordValue ?recordField ?variantValue
    ?textLiteral ?textConcat ?textIndex ?substring ?textLength ?optionIsSome
    ?itemsEmpty ?itemsNext ?labeledEmpty ?labeledNext ?payloadNullary ?payloadValue ty e slot
  all_goals
    simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen, Fragment.einzel, Fragment.leer]
  case lit => exact OhneStart.einzeln (by decide)
  case binary =>
    intro slot left right ihl ihr
    exact OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
      (OhneStart.einzeln (by decide))
  case trueLit => exact OhneStart.einzeln (by decide)
  case falseLit => exact OhneStart.einzeln (by decide)
  case «variable» => exact OhneStart.einzeln (by decide)
  case negativeLit => exact OhneStart.einzeln (by decide)
  case neg =>
    intro slot operand ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case not =>
    intro slot operand ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case div =>
    intro slot left right ihl ihr
    exact OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
      (OhneStart.einzeln (by decide))
  case compare =>
    intro slot left right ihl ihr
    exact OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
      (OhneStart.einzeln (by decide))
  case logic =>
    intro slot left right ihl ihr
    exact OhneStart.append (OhneStart.append (ihl slot) (OhneStart.einzeln (by decide))) (ihr slot)
  case arrayValue =>
    intro slot items ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case arrayIndex =>
    intro slot base index ihb ihi
    exact OhneStart.append (OhneStart.append (ihb slot) (ihi (slot + 1)))
      (OhneStart.einzeln (by decide))
  case tupleValue =>
    intro slot first second rest ihf ihs ihr
    exact OhneStart.append
      (OhneStart.append (OhneStart.append (ihf slot) (ihs (slot + 1))) (ihr (slot + 2)))
      (OhneStart.einzeln (by decide))
  case tupleField =>
    intro slot base ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case recordValue =>
    intro slot args ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case recordField =>
    intro slot base ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case variantValue =>
    intro slot payload ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case textLiteral => exact OhneStart.einzeln (by decide)
  case textConcat =>
    intro slot left right ihl ihr
    exact OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
      (OhneStart.einzeln (by decide))
  case textIndex =>
    intro slot base offset ihb iho
    exact OhneStart.append (OhneStart.append (ihb slot) (iho (slot + 1)))
      (OhneStart.einzeln (by decide))
  case substring =>
    intro slot base first last ihb ihf ihl
    exact OhneStart.append
      (OhneStart.append (OhneStart.append (ihb slot) (ihf (slot + 1))) (ihl (slot + 2)))
      (OhneStart.einzeln (by decide))
  case textLength =>
    intro slot base ih
    exact OhneStart.append (ih slot) (OhneStart.einzeln (by decide))
  case optionIsSome => exact OhneStart.einzeln (by decide)
  case itemsEmpty => exact OhneStart.nil
  case itemsNext =>
    intro slot head tail ihh iht
    exact OhneStart.append (ihh slot) (iht (slot + 1))
  case labeledEmpty => exact OhneStart.nil
  case labeledNext =>
    intro slot label head tail ihh iht
    exact OhneStart.append (ihh slot) (iht (slot + 1))
  case payloadNullary => exact OhneStart.nil
  case payloadValue =>
    intro slot expression ih
    exact ih slot

private theorem args_ohneStart (slot : Nat) (args : List (TypedExpr scope)) :
    OhneStart (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => simpa only [argsCode, Fragment.leer] using OhneStart.nil
  | cons arg args ih =>
    simpa only [argsCode, Fragment.anhaengen] using
      OhneStart.append (expr_ohneStart slot arg.2) (ih (slot + 1))

/-- At a loop-start instruction the profile row is the static reservation and
    the row after the instruction is the installed counter's reservation. -/
def StartZeilenFolge (code : List Befehl) (rows : KostenRestProfil)
    (table : List (Nat × SchleifenGrenze)) : Prop :=
  rows.length = code.length ∧
  (∀ i src distance, i < code.length → code[i]? = some (.setzePasszahl src distance) →
     ∃ (base : KostenRestZeile) (cond cleanup body passes : Nat),
       rows[i]? = some (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)) ∧
       rows[i + 1]? = some
         ((KostenRestZeile.mk (1 + cleanup + base.fest) ((i + distance, body + 1 + cond + 1) :: base.paesse)).zahle cond) ∧
       grenzenMax table (i + distance) = passes) ∧
  (∀ i low upper index skip shadow missing, i < code.length →
     code[i]? = some (.forAnfang low upper index skip shadow missing) →
     ∃ (base : KostenRestZeile) (body passes : Nat),
       rows[i]? = some (base.zahle (schleifenTestRest 0 body 1 passes + 1)) ∧
       rows[i + 1]? = some (KostenRestZeile.mk (2 + base.fest) ((i + 1, body + 2) :: base.paesse)) ∧
       rows[i + skip]? = some base ∧
       skip = body + 4 ∧ grenzenMax table (i + 1) = passes)

theorem StartZeilenFolge.ohne {code : List Befehl} {rows : KostenRestProfil}
    {table : List (Nat × SchleifenGrenze)} (free : OhneStart code) (len : rows.length = code.length) :
    StartZeilenFolge code rows table := by
  refine ⟨len, ?_, ?_⟩
  · intro i src distance bound head
    exact (free _ (List.mem_iff_getElem?.mpr ⟨i, head⟩) (by rfl)).elim
  · intro i lo hi index skip sh mi bound head
    exact (free _ (List.mem_iff_getElem?.mpr ⟨i, head⟩) (by rfl)).elim

theorem StartZeilenFolge.vor (tail : KostenRestZeile) (code : List Befehl)
    (table : List (Nat × SchleifenGrenze)) (h : OhneStart code) :
    StartZeilenFolge code (tail.vor code.length) table := by
  exact .ohne h (by simp only [KostenRestZeile.vor, List.length_map, List.length_range])

end Gabbro.Core.Beobachtung
