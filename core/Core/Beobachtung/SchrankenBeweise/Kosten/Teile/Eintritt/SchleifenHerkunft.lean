module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Eintritt.Laufwaechter

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
import Core.Ast.Program.Control
import Core.Ast.Semantik.Runtime.Atom.Rein
import Core.Ast.Semantik.Runtime.Befehl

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


private theorem bindeRegion_nichtAusdruck (receiver : Nat) (init : RegionInitializer) (room : Nat) :
    ¬ (Befehl.bindeRegion receiver init).Ausdrucksschritt room := by
  intro step
  let r : Rahmen := Rahmen.start []
  have effect := step.2 r
  simp only [Befehl.auswerten, Rahmen.bindeRegion, Id.run, Id.run_pure, r, Rahmen.start,
    List.map_nil, List.getElem?_nil, Option.join_none, Option.bind_none, Rahmen.halt] at effect
  rcases effect with ⟨_, _, preserves⟩ | halted
  · have stopped := congrArg Rahmen.stopp preserves
    change some Abschluss.ungueltigerBereich = none at stopped
    cases stopped
  · have stopped := congrArg Rahmen.stopp halted
    change some Abschluss.ungueltigerBereich = some Abschluss.ungueltigerWert at stopped
    cases stopped

private theorem auswerten_live_unabhaengig (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (noRegion : ∀ receiver init, b ≠ .bindeRegion receiver init) :
    b.auswerten r live = b.auswerten r := by
  cases b <;> try rfl
  case bindeRegion receiver init => exact (noRegion receiver init rfl).elim

/-- Project a crash-free interval to a typed, checked operand evaluation.
    The frame transfer must agree throughout the supplied code slice. -/
theorem kostenQuellpraefix_vonEintritt
    {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {c : Kontext} {s : Zustand}
    {scope : Scope} {pre operand post : List Befehl} {entryInfo : Rahmen → Prop}
    (accepted : Annahme.Akzeptiert (einheitMitSchranken P u))
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (atCut : ρ.zeit.zustand t = some s)
    (layout : (programm u.baum).code = (pre ++ operand) ++ post)
    (transfer : ∀ instruction ∈ operand, ∀ r live value,
      Befehl.uebertrag instruction r live value = Befehl.auswerten instruction r)
    (position : (s.lokal c).pc = (pre ++ operand).length)
    (entryWitness :
      ∃ (a : Nat) (entry : Zustand) (env : Umgebung scope),
        a ≤ t ∧ ρ.zeit.zustand a = some entry ∧ FensterOhneAbsturzAussage P u ρ a t ∧
        (entry.lokal c).pc = pre.length ∧ (entry.lokal c).Aktiv ∧
        (entry.lokal c).traegt env ∧ entryInfo (entry.lokal c) ∧ (s.lokal c).Aktiv ∧
        (∀ t', a ≤ t' → t' < t → ∀ {s' : Zustand} {spurv : SchrittSpur Zelle Int},
          ρ.zeit.zustand t' = some s' → ρ.zeit.spur t' = some (.kontext c (), spurv) →
          pre.length ≤ (s'.lokal c).pc ∧ (s'.lokal c).pc < pre.length + operand.length)) :
    KostenQuellpraefix ρ t c (s.lokal c) scope pre operand entryInfo := by
  rcases entryWitness with ⟨a, entry, env, lower, loaded, window, entryPC, entryActive,
    typed, info, active, withinOperand⟩
  have localStep : ∀ t', a ≤ t' → t' < t → ∀ {s' : Zustand} {spurv : SchrittSpur Zelle Int}
      {instruction : Befehl},
      ρ.zeit.zustand t' = some s' → ρ.zeit.spur t' = some (.kontext c (), spurv) →
      (programm u.baum).code[(s'.lokal c).pc]? = some instruction →
      (s'.lokal c).pc < (pre ++ operand).length ∧
        ∀ value, instruction.uebertrag (s'.lokal c) s'.regionLive value =
          instruction.auswerten (s'.lokal c) := by
    intro t' lowerTick upperTick s' spurv instruction cut tick lookup
    have bounds := withinOperand t' lowerTick upperTick cut tick
    have insidePrefix : (s'.lokal c).pc < (pre ++ operand).length := by
      simpa only [List.length_append] using bounds.2
    refine ⟨insidePrefix, ?_⟩
    have prefixLookup : (pre ++ operand)[(s'.lokal c).pc]? =
        some instruction := by
      rw [layout] at lookup
      exact (List.getElem?_append_left insidePrefix).symm.trans lookup
    have operandLookup : operand[(s'.lokal c).pc - pre.length]? =
        some instruction := by
      simpa only [List.getElem?_append_right bounds.1] using prefixLookup
    exact transfer instruction (List.mem_of_getElem? operandLookup) (s'.lokal c) s'.regionLive
  have equal : a + (t - a) = t := Nat.add_sub_of_le lower
  have checked : (entry.lokal c).WaechterHalten (pre ++ operand) := by
    apply window.rahmenWaechter accepted run loaded layout localStep (n := t - a)
    · exact le_of_eq equal
    · simpa only [equal] using atCut
    · exact active
    · exact List.getElem?_eq_none (le_of_eq position.symm)
  have walk : Rahmen.Lauf (pre ++ operand) (entry.lokal c) (s.lokal c) := by
    apply window.rahmenLauf loaded layout localStep (n := t - a)
    · exact le_of_eq equal
    · simpa only [equal] using atCut
    · exact active
  exact ⟨a, entry, env, lower, loaded, window, entryPC, entryActive, typed, info, checked, walk,
    position⟩

/-- An operand expression evaluates identically at the machine and frame cuts. -/
theorem kostenOperand_uebertrag (slot : Nat) (operand : Expr scope type)
    (instruction : Befehl) (member : instruction ∈ (expr slot operand).code)
    (r : Rahmen) (live : Nat → Bool) (value : Int) :
    instruction.uebertrag r live value = instruction.auswerten r := by
  have noRegion : ∀ receiver init, instruction ≠ .bindeRegion receiver init := by
    intro receiver init same
    obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp member
    subst instruction
    exact bindeRegion_nichtAusdruck receiver init _ ((expr_ausdruckscode slot operand) i _ found)
  have neutral := auswerten_live_unabhaengig instruction r live noRegion
  simpa only [neutral] using
    Befehl.uebertrag_privat instruction ((expr_rein slot operand) instruction member) r live value

/-- Project the actual evaluation of both range endpoints. Slots zero and one
    use the same frame-only transfer proof, even when the expressions branch. -/
theorem kostenRangeQuellpraefix_vonEintritt
    {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {c : Kontext} {s : Zustand}
    {scope : Scope} {low lowHi highLo high : Int}
    (lower : Expr scope (.int low lowHi)) (upper : Expr scope (.int highLo high))
    {pre post : List Befehl}
    (accepted : Annahme.Akzeptiert (einheitMitSchranken P u))
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (atCut : ρ.zeit.zustand t = some s)
    (layout : (programm u.baum).code = (pre ++ ((expr 0 lower).code ++ (expr 1 upper).code)) ++ post)
    (position : (s.lokal c).pc = (pre ++ ((expr 0 lower).code ++ (expr 1 upper).code)).length)
    (entryWitness :
      ∃ (a : Nat) (entry : Zustand) (env : Umgebung scope),
        a ≤ t ∧ ρ.zeit.zustand a = some entry ∧ FensterOhneAbsturzAussage P u ρ a t ∧
        (entry.lokal c).pc = pre.length ∧ (entry.lokal c).Aktiv ∧
        (entry.lokal c).traegt env ∧ (s.lokal c).Aktiv ∧
        (∀ t', a ≤ t' → t' < t → ∀ {s' : Zustand} {spurv : SchrittSpur Zelle Int},
          ρ.zeit.zustand t' = some s' → ρ.zeit.spur t' = some (.kontext c (), spurv) →
          pre.length ≤ (s'.lokal c).pc ∧
            (s'.lokal c).pc < pre.length + ((expr 0 lower).code ++ (expr 1 upper).code).length)) :
    KostenQuellpraefix ρ t c (s.lokal c) scope pre ((expr 0 lower).code ++ (expr 1 upper).code)
      (fun _ => True) := by
  refine kostenQuellpraefix_vonEintritt accepted run atCut layout ?_ position ?_
  · intro instruction member r live value
    rcases List.mem_append.mp member with left | right
    · exact kostenOperand_uebertrag 0 lower instruction left r live value
    · exact kostenOperand_uebertrag 1 upper instruction right r live value
  · obtain ⟨a, entry, env, lowerTick, loaded, window, entryPC, active, typed, finalActive, within⟩ :=
      entryWitness
    exact ⟨a, entry, env, lowerTick, loaded, window, entryPC, active, typed, trivial, finalActive, within⟩

/-- Project the actual evaluation of the bounded while's pass count. -/
theorem kostenWhileQuellpraefix_vonEintritt
    {P : Plattform} {u : UnitMitSchranken}
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)} {t : Nat} {c : Kontext} {s : Zustand}
    {scope : Scope} {result : Option (Ty .value)} {lo hi : Int}
    {condition : Expr scope .bool} {bound : Expr scope (.int lo hi)}
    (static : bound.static) (nonneg : 0 ≤ lo) {handler : Identifier}
    {body : BracedBlock result scope} {pre post : Fragment}
    (accepted : Annahme.Akzeptiert (einheitMitSchranken P u))
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    (atCut : ρ.zeit.zustand t = some s)
    (code : (programm u.baum).code =
      ((pre.anhaengen (stmt (.whileBounded condition bound static nonneg handler body))).anhaengen post).code)
    (position : (s.lokal c).pc = (pre.code ++ (expr 0 bound).code).length)
    (entryWitness :
      ∃ (a : Nat) (entry : Zustand) (env : Umgebung scope),
        a ≤ t ∧ ρ.zeit.zustand a = some entry ∧ FensterOhneAbsturzAussage P u ρ a t ∧
        (entry.lokal c).pc = pre.code.length ∧ (entry.lokal c).Aktiv ∧
        (entry.lokal c).traegt env ∧ (s.lokal c).Aktiv ∧
        (∀ t', a ≤ t' → t' < t → ∀ {s' : Zustand} {spurv : SchrittSpur Zelle Int},
          ρ.zeit.zustand t' = some s' → ρ.zeit.spur t' = some (.kontext c (), spurv) →
          pre.code.length ≤ (s'.lokal c).pc ∧
            (s'.lokal c).pc < pre.code.length + (expr 0 bound).code.length)) :
    KostenQuellpraefix ρ t c (s.lokal c) scope pre.code (expr 0 bound).code (fun _ => True) := by
  let test := expr 0 condition
  let inner := bracedBlock body
  let setup := Befehl.setzePasszahl 0 (test.code.length + 1)
  let tail := test.code ++ [whileInstruction condition inner handler] ++ inner.code ++
    [.zurueckSprung (test.code.length + inner.code.length + 1)] ++ post.code
  have layout : (programm u.baum).code = (pre.code ++ (expr 0 bound).code) ++ (setup :: tail) := by
    simpa only [stmt, Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, test, inner, setup, tail,
      List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using code
  apply kostenQuellpraefix_vonEintritt accepted run atCut layout (kostenOperand_uebertrag 0 bound) position
  obtain ⟨a, entry, env, lower, loaded, window, entryPC, active, typed, finalActive, within⟩ := entryWitness
  exact ⟨a, entry, env, lower, loaded, window, entryPC, active, typed, trivial, finalActive, within⟩

end Gabbro.Core.Beobachtung
