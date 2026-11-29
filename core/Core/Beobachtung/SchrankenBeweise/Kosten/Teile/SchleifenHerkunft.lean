module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
import Core.Ast.Program.Control

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem setzePasszahl_nichtAusdruck (src dist room : Nat) :
    ¬ (Befehl.setzePasszahl src dist).Ausdrucksschritt room := by
  intro step
  let value : Ganzzahl := ⟨0, 0, ⟨0, le_rfl, le_rfl⟩⟩
  let r : Rahmen := { Rahmen.start [] with
    temp := fun i => if i = src then some (Ganzzahl.pack value) else none }
  have read : r.zahl src = some value := by
    simp only [Rahmen.zahl, r, if_true, Option.bind_some, Ganzzahl.pack, alsGanzzahl]
  have effect := step.2 r
  simp only [Befehl.auswerten, read, Id.run] at effect
  rcases effect with ⟨_, _, preserves⟩ | halted
  · have counters := congrArg Rahmen.zaehler preserves
    have atDist := congrFun counters dist
    simp only [r, Rahmen.start, Nat.zero_add, Function.update_self] at atDist
    cases atDist
  · cases halted

private def OhneSetup (code : List Befehl) : Prop :=
  (∀ src dist, Befehl.setzePasszahl src dist ∉ code) ∧
    (∀ (lo hi : Nat) (idx : Ty .value) (skip : Nat) (shadow missing : Bool),
      Befehl.forAnfang lo hi idx skip shadow missing ∉ code)

private theorem OhneSetup.nil : OhneSetup [] := by
  constructor
  · intro src dist present
    cases present
  · intro lo hi idx skip shadow missing present
    cases present

private theorem OhneSetup.append (a : OhneSetup left) (b : OhneSetup right) :
    OhneSetup (left ++ right) := by
  constructor
  · intro src dist present
    exact (List.mem_append.mp present).elim (a.1 src dist) (b.1 src dist)
  · intro lo hi idx skip shadow missing present
    exact (List.mem_append.mp present).elim
      (a.2 lo hi idx skip shadow missing) (b.2 lo hi idx skip shadow missing)

private theorem OhneSetup.single
    (noSet : ∀ src dist, Befehl.setzePasszahl src dist ≠ b)
    (noFor : ∀ (lo hi : Nat) (idx : Ty .value) (skip : Nat) (shadow missing : Bool),
      Befehl.forAnfang lo hi idx skip shadow missing ≠ b) :
    OhneSetup [b] := by
  constructor
  · intro src dist present
    exact noSet src dist (List.mem_singleton.mp present)
  · intro lo hi idx skip shadow missing present
    exact noFor lo hi idx skip shadow missing (List.mem_singleton.mp present)

private theorem expr_ohneSetup (slot : Nat) (e : Expr scope type) :
    OhneSetup (expr slot e).code := by
  refine (@Expr.rec scope
    (fun _ t => ∀ slot, OhneSetup (expr slot t).code)
    (fun _ t => ∀ slot, OhneSetup (itemCode slot t).code)
    (fun _ _ t => ∀ slot, OhneSetup (labeledCode slot t).code)
    (fun _ t => ∀ slot, OhneSetup (caseCode slot t).code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ type e) slot
  all_goals
    intros
    simp only [expr, itemCode, labeledCode, caseCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    apply_rules [OhneSetup.nil, OhneSetup.append, OhneSetup.single]
    all_goals solve
      | intro src dist h; cases h
      | intro lo hi idx skip shadow missing h; cases h
      | intro skip shadow missing h; cases h

private theorem OhneSetup.not_at {code : List Befehl} {pc src dist : Nat} (free : OhneSetup code)
    (atPC : code[pc]? = some (.setzePasszahl src dist)) : False :=
  free.1 src dist (List.mem_iff_getElem?.mpr ⟨pc, atPC⟩)

private theorem OhneSetup.not_atFor {code : List Befehl} {pc lo hi skip : Nat}
    {idx : Ty .value} {shadow missing : Bool}
    (free : OhneSetup code)
    (atPC : code[pc]? = some (.forAnfang lo hi idx skip shadow missing)) : False :=
  free.2 lo hi idx skip shadow missing (List.mem_iff_getElem?.mpr ⟨pc, atPC⟩)


/-- A whileBounded occurrence recovered at an instruction address: the source
    data, the surrounding fragments that reproduce code and loop table, and the
    position of the operand entry. -/
private def SetupFund (p : Fragment) (pc src dist : Nat) : Prop :=
  ∃ (scope : Scope) (result : Option (Ty .value)) (lo hi : Int)
    (condition : Expr scope .bool) (bound : Expr scope (.int lo hi))
    (static : bound.static) (nonneg : 0 ≤ lo) (handler : Identifier)
    (body : BracedBlock result scope) (pre post : Fragment),
    src = 0 ∧ dist = (expr 0 condition).code.length + 1 ∧
    p.code = ((pre.anhaengen (stmt (.whileBounded condition bound static nonneg handler body))).anhaengen post).code ∧
    p.schleifen = ((pre.anhaengen (stmt (.whileBounded condition bound static nonneg handler body))).anhaengen post).schleifen ∧
    pc = (pre.code ++ (expr 0 bound).code).length

private theorem schleifen_shift_comp (a b : Nat) (l : List (Nat × SchleifenGrenze)) :
    l.map ((fun x => (x.1 + a, x.2)) ∘ (fun x => (x.1 + b, x.2))) =
      l.map (fun x => (x.1 + (a + b), x.2)) := by
  induction l with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨pc, grenze⟩
      simp only [List.map_cons, ih, Function.comp_apply]
      ac_rfl

private theorem schleifen_assoc (a b c : Fragment) :
    (a.anhaengen (b.anhaengen c)).schleifen = ((a.anhaengen b).anhaengen c).schleifen := by
  simp only [Fragment.anhaengen, List.map_append, List.append_assoc]
  congr 1
  rw [List.map_map, schleifen_shift_comp]
  simp only [List.length_append]

/-- A recovered occurrence survives a following fragment. -/
private theorem SetupFund.links {a b : Fragment} {pc src dist : Nat}
    (found : SetupFund a pc src dist) : SetupFund (a.anhaengen b) pc src dist := by
  obtain ⟨scope, result, lo, hi, condition, bound, static, nonneg, handler, body, pre, post,
    srcEq, distEq, code, table, pos⟩ := found
  refine ⟨scope, result, lo, hi, condition, bound, static, nonneg, handler, body,
    pre, post.anhaengen b, srcEq, distEq, ?_, ?_, pos⟩
  · simp only [Fragment.anhaengen, code, List.append_assoc]
  · rw [schleifen_assoc]
    simp only [Fragment.anhaengen]
    rw [table, code]
    simp only [Fragment.anhaengen]

private theorem schleifen_map_zero (l : List (Nat × SchleifenGrenze)) :
    l.map (fun x => (x.1 + 0, x.2)) = l := by
  induction l with
  | nil => rfl
  | cons entry rest ih =>
      rcases entry with ⟨pc, grenze⟩
      simp only [List.map_cons]
      rw [Nat.add_zero, ih]

/-- The setup emitted by a whileBounded statement itself: no other occurrence
    lies at that address, so the source data is recovered without a walk. -/
private theorem SetupFund.whileOwn {scope result lo hi} (condition : Expr scope .bool)
    (bound : Expr scope (.int lo hi)) (static : bound.static) (nonneg : 0 ≤ lo)
    (handler : Identifier) (body : BracedBlock result scope) {src dist : Nat}
    (head : (stmt (.whileBounded condition bound static nonneg handler body)).code[(expr 0 bound).code.length]? =
      some (.setzePasszahl src dist)) :
    SetupFund (stmt (.whileBounded condition bound static nonneg handler body))
      (expr 0 bound).code.length src dist := by
  let test := expr 0 condition
  let inner := bracedBlock body
  let setup := Befehl.setzePasszahl 0 (test.code.length + 1)
  let tail := test.code ++ [whileInstruction condition inner handler] ++
    inner.code ++ [.zurueckSprung (test.code.length + inner.code.length + 1)]
  have layout : (stmt (.whileBounded condition bound static nonneg handler body)).code =
      (expr 0 bound).code ++ (setup :: tail) := by
    simp only [stmt, Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, test, inner, setup, tail,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  rw [layout, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at head
  have eqSet : Befehl.setzePasszahl src dist = setup := Option.some.inj head.symm
  dsimp only [setup, test] at eqSet
  cases eqSet
  refine ⟨scope, result, lo, hi, condition, bound, static, nonneg, handler, body,
    Fragment.leer, Fragment.leer, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [Fragment.anhaengen, Fragment.leer, List.nil_append, List.append_nil]
  · simp only [Fragment.anhaengen, Fragment.leer, List.nil_append, List.map_nil, List.append_nil]
    simpa only [List.length_nil] using (schleifen_map_zero _).symm
  · simp only [Fragment.leer, List.nil_append, List.length_nil, Nat.zero_add]

end Gabbro.Core.Beobachtung
