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
  | (pc, bound) :: rest, at => max (if pc = at then bound.paesse else 0) (grenzenMax rest at)

theorem grenzenMax_mem {table : List (Nat × SchleifenGrenze)} {pc : Nat}
    {bound : SchleifenGrenze} (mem : (pc, bound) ∈ table) :
    bound.paesse ≤ grenzenMax table pc := by
  induction table with
  | nil => cases mem
  | cons (q, row) rest ih =>
    simp only [List.mem_cons] at mem
    simp only [grenzenMax]
    rcases mem with same | tail
    · cases same
      exact le_max_left _ _
    · exact (le_max_right _ _).trans (ih tail)

theorem grenzenMax_append (a b : List (Nat × SchleifenGrenze)) (pc : Nat) :
    grenzenMax (a ++ b) pc = max (grenzenMax a pc) (grenzenMax b pc) := by
  induction a with
  | nil => simp only [List.nil_append, grenzenMax, Nat.zero_max]
  | cons (q, row) rest ih =>
    simp only [List.cons_append, grenzenMax, ih]
    exact (max_assoc _ _ _).symm

theorem grenzenMax_shift (a : List (Nat × SchleifenGrenze)) (pc shift : Nat) :
    grenzenMax (a.map (fun (q, row) => (q + shift, row))) (pc + shift) = grenzenMax a pc := by
  induction a with
  | nil => simp only [List.map_nil, grenzenMax]
  | cons (q, row) rest ih =>
    simp only [List.map_cons, grenzenMax]
    have eq : q + shift = pc + shift ↔ q = pc := Nat.add_right_cancel_iff
    rw [eq, ih]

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

theorem OhneStart.single {b : Befehl} (h : kostenTaktart b ≠ .schleifenStart) : OhneStart [b] := by
  intro c mem
  rw [List.mem_singleton] at mem
  simpa only [mem] using h

theorem OhneStart.not_at {code : List Befehl} {i : Nat} {b : Befehl}
    (free : OhneStart code) (head : code[i]? = some b) (start : kostenTaktart b = .schleifenStart) : False :=
  free b (List.mem_iff_getElem?.mpr ⟨i, head⟩) start

/-- The two instructions that open a statically bounded loop. -/
def ohneStartBefehl (b : Befehl) : Prop := kostenTaktart b ≠ .schleifenStart

private theorem ohneStartBefehl_einzel {b : Befehl} (h : ohneStartBefehl b) :
    ∀ c, c ∈ [b] → ohneStartBefehl c := by
  intro c mem
  rw [List.mem_singleton] at mem
  simpa only [mem] using h

private theorem ohneStartBefehl_literal (slot : Nat) (v : Int) : ohneStartBefehl (.literal slot v) := by
  simp only [ohneStartBefehl, kostenTaktart]

private theorem ohneStartBefehl_blockEnde (n : Nat) : ohneStartBefehl (.blockEnde n) := by
  simp only [ohneStartBefehl, kostenTaktart]

mutual

private theorem expr_ohneStart (slot : Nat) (e : Expr scope ty) : OhneStart (expr slot e).code := by
  induction e generalizing slot with
  | lit v => exact ⟨fun c mem => ohneStartBefehl_einzel (ohneStartBefehl_literal slot v) c mem⟩
  | binary _ l r ihl ihr =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | trueLit => exact ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | falseLit => exact ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | variable ref _ _ => exact ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | negativeLit v => exact ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | neg e ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | not e ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | div l r _ ihl ihr =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | compare _ l r ihl ihr =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | logic _ l r ihl ihr =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihl slot)
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩) (ihr slot)
  | arrayValue items _ _ ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | arrayIndex base index _ _ ihb ihi =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihb slot) (ihi (slot + 1)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | tupleValue first second rest ihf ihs ihr =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (OhneStart.append (ihf slot) (ihs (slot + 1))) (ihr (slot + 2)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | tupleField base _ _ ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | recordValue args _ _ _ _ _ iha =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (iha slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | recordField base _ _ _ _ _ ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | variantValue payload _ _ _ _ _ ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | textLiteral _ => exact ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | textConcat l r ihl ihr =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihl slot) (ihr (slot + 1)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | textIndex base offset ihb iho =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (ihb slot) (iho (slot + 1)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | substring base first last ihb ihf ihl =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (OhneStart.append (OhneStart.append (ihb slot) (ihf (slot + 1))) (ihl (slot + 2)))
        ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | textLength base ih =>
    simpa only [expr, Fragment.anhaengen, Fragment.einzel] using
      OhneStart.append (ih slot) ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩
  | optionIsSome ref _ _ => exact ⟨fun c mem => ohneStartBefehl_einzel (by simp only [ohneStartBefehl, kostenTaktart]) c mem⟩

private theorem itemCode_ohneStart (slot : Nat) (items : ExprItems scope types) :
    OhneStart (itemCode slot items).code := by
  induction items generalizing slot with
  | empty => simp only [itemCode, Fragment.leer]; exact ⟨fun _ h => h⟩
  | next head tail ih =>
    simpa only [itemCode, Fragment.anhaengen] using OhneStart.append (expr_ohneStart slot head) (ih (slot + 1))

private theorem labeledCode_ohneStart (slot : Nat) (items : LabeledItems scope labels types) :
    OhneStart (labeledCode slot items).code := by
  induction items generalizing slot with
  | empty => simp only [labeledCode, Fragment.leer]; exact ⟨fun _ h => h⟩
  | next _ head tail ih =>
    simpa only [labeledCode, Fragment.anhaengen] using OhneStart.append (expr_ohneStart slot head) (ih (slot + 1))

private theorem caseCode_ohneStart (slot : Nat) (payload : CasePayload scope payload) :
    OhneStart (caseCode slot payload).code := by
  cases payload with
  | nullary => simp only [caseCode, Fragment.leer]; exact ⟨fun _ h => h⟩
  | value e => exact expr_ohneStart slot e

end

private theorem args_ohneStart (slot : Nat) (args : List (TypedExpr scope)) :
    OhneStart (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => simp only [argsCode, Fragment.leer]; exact ⟨fun _ h => h⟩
  | cons arg args ih =>
    simpa only [argsCode, Fragment.anhaengen] using OhneStart.append (expr_ohneStart slot arg.2) (ih (slot + 1))

/-- A profile follows its code: at every loop-start instruction the row is the
    static reservation, the successor row is reached by the installed counter,
    and an empty range lands on the enclosing continuation row. -/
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

private theorem StartZeilenFolge.ohne {code : List Befehl} {rows : KostenRestProfil}
    {table : List (Nat × SchleifenGrenze)} (free : OhneStart code) (len : rows.length = code.length) :
    StartZeilenFolge code rows table := by
  refine ⟨len, ?_, ?_⟩
  · intro i src distance bound head
    exact (free _ (List.mem_iff_getElem?.mpr ⟨i, head⟩) (by simp only [ohneStartBefehl, kostenTaktart])).elim
  · intro i lo hi index skip sh mi bound head
    exact (free _ (List.mem_iff_getElem?.mpr ⟨i, head⟩) (by simp only [ohneStartBefehl, kostenTaktart])).elim

private theorem StartZeilenFolge.vor (tail : KostenRestZeile) (code : List Befehl)
    (table : List (Nat × SchleifenGrenze)) (h : OhneStart code) :
    StartZeilenFolge code (tail.vor code.length) table := by
  exact .ohne h (by simp only [KostenRestZeile.vor, List.length_map, List.length_range])

end Gabbro.Core.Beobachtung
