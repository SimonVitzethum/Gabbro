module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.SchleifenPassGrenze
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyF
public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The test addresses recorded by a fragment's loop table, in emission order. -/
abbrev schleifenPcs (p : Fragment) : List Nat :=
  p.schleifen.map fun entry => entry.1

/-- A loop table is well formed when its test addresses are pairwise distinct
    and each address lies inside the code of the fragment that owns the table. -/
def schleifenOk (p : Fragment) : Prop :=
  (schleifenPcs p).Nodup ∧ ∀ pc ∈ schleifenPcs p, pc < p.code.length

private theorem schleifenOk_of_schleifen_code {p q : Fragment}
    (hs : p.schleifen = q.schleifen) (hc : p.code = q.code) (hq : schleifenOk q) :
    schleifenOk p := by
  unfold schleifenOk at hq ⊢
  simp only [schleifenPcs] at hq ⊢
  rw [hs, hc]
  exact hq

private theorem nodup_append_shift {front back : List Nat} (shift : Nat)
    (hfront : front.Nodup) (hback : back.Nodup)
    (below : ∀ x ∈ front, x < shift) :
    (front ++ back.map (fun x => x + shift)).Nodup := by
  induction front with
  | nil =>
      have inj : Function.Injective (fun x : Nat => x + shift) :=
        fun x y h => Nat.add_right_cancel h
      simpa only [List.nil_append] using (List.Nodup.map inj hback)
  | cons x xs ih =>
      obtain ⟨notIn, tailNodup⟩ := List.nodup_cons.mp hfront
      have belowTail : ∀ y ∈ xs, y < shift := fun y hy => below y (List.mem_cons_of_mem x hy)
      have tail := ih tailNodup belowTail
      apply List.nodup_cons.mpr
      refine ⟨?_, tail⟩
      intro mem
      rcases List.mem_append.mp mem with mem | memMap
      · exact notIn mem
      · obtain ⟨y, hy, eq⟩ := List.mem_map.mp memMap
        have hx : x < shift := below x (show x ∈ x :: xs from List.mem_cons_self)
        omega

private theorem schleifenOk_anhaengen {a b : Fragment} (ha : schleifenOk a) (hb : schleifenOk b) :
    schleifenOk (a.anhaengen b) := by
  rcases ha with ⟨haN, haB⟩
  rcases hb with ⟨hbN, hbB⟩
  have pcs : schleifenPcs (a.anhaengen b) =
      schleifenPcs a ++ (schleifenPcs b).map (fun pc => pc + a.code.length) := by
    simp only [schleifenPcs, Fragment.anhaengen, List.map_append, List.map_map]
    congr 1
  constructor
  · rw [pcs]
    exact nodup_append_shift a.code.length haN hbN haB
  · intro pc mem
    rw [pcs, List.mem_append] at mem
    rcases mem with mem | mem
    · have lt := haB pc mem
      simp only [Fragment.anhaengen, List.length_append]
      omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp mem
      have lt := hbB q hq
      simp only [Fragment.anhaengen, List.length_append]
      omega

private theorem schleifenOk_leer : schleifenOk Fragment.leer := by
  refine ⟨?_, ?_⟩
  · change ([] : List Nat).Nodup
    exact List.nodup_nil
  · intro pc mem
    change pc ∈ ([] : List Nat) at mem
    exact (List.not_mem_nil mem).elim

private theorem schleifenOk_einzel (b : Befehl) : schleifenOk (Fragment.einzel b) := by
  refine ⟨?_, ?_⟩
  · change ([] : List Nat).Nodup
    exact List.nodup_nil
  · intro pc mem
    change pc ∈ ([] : List Nat) at mem
    exact (List.not_mem_nil mem).elim

private theorem schleifenOk_leerCode (code : List Befehl) :
    schleifenOk ({ Fragment.leer with code := code }) := by
  refine ⟨?_, ?_⟩
  · change ([] : List Nat).Nodup
    exact List.nodup_nil
  · intro pc mem
    change pc ∈ ([] : List Nat) at mem
    exact (List.not_mem_nil mem).elim

private theorem schleifenOk_branch (b : Befehl) (g : SchleifenGrenze) :
    schleifenOk ({ Fragment.einzel b with schleifen := [(0, g)] }) := by
  refine ⟨?_, ?_⟩
  · change ([0] : List Nat).Nodup
    exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · intro pc mem
    change pc ∈ ([0] : List Nat) at mem
    have eq : pc = 0 := List.mem_singleton.mp mem
    subst pc
    change 0 < [b].length
    simp only [List.length_singleton]
    omega

private theorem schleifenOk_mitScope {p : Fragment} {scope : Scope} (hp : schleifenOk p) :
    schleifenOk (p.mitScope scope) := by
  exact schleifenOk_of_schleifen_code rfl rfl hp

private theorem schleifenOk_mitGrenzen {p : Fragment} {before after : Scope} (hp : schleifenOk p) :
    schleifenOk (p.mitGrenzen before after) := by
  exact schleifenOk_of_schleifen_code rfl rfl hp

private theorem schleifenOk_expr (slot : Nat) (e : Expr scope type) : schleifenOk (expr slot e) := by
  refine (@Expr.rec scope
    (fun _ t => ∀ slot, schleifenOk (expr slot t))
    (fun _ t => ∀ slot, schleifenOk (itemCode slot t))
    (fun _ _ t => ∀ slot, schleifenOk (labeledCode slot t))
    (fun _ t => ∀ slot, schleifenOk (caseCode slot t))
    ?_     ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    type e) slot
  all_goals
    intros
    simp only [expr, itemCode, labeledCode, caseCode]
  all_goals
    apply_rules [schleifenOk_leer, schleifenOk_einzel, schleifenOk_anhaengen]
    all_goals assumption

private theorem schleifenOk_expr_value (value : Expr scope type) : schleifenOk (expr 0 value) :=
  schleifenOk_expr 0 value

private theorem schleifenOk_expr_then (value : Expr scope type) (b : Befehl) :
    schleifenOk ((expr 0 value).anhaengen (Fragment.einzel b)) :=
  schleifenOk_anhaengen (schleifenOk_expr 0 value) (schleifenOk_einzel b)

private theorem schleifenOk_argsCode (slot : Nat) (args : List (TypedExpr scope)) :
    schleifenOk (argsCode slot args) := by
  induction args generalizing slot with
  | nil => exact schleifenOk_leer
  | cons value rest ih =>
      exact schleifenOk_anhaengen (schleifenOk_expr slot value.2) (ih (slot + 1))

private theorem schleifenOk_callCode (call : DirectCall scope) (bind : Option (Ty .value)) :
    schleifenOk (callCode call bind) := by
  exact schleifenOk_anhaengen (schleifenOk_argsCode 0 call.args) (schleifenOk_einzel _)

private theorem schleifenOk_optionOperand (slot : Nat) (value : OptionInitializer scope count) :
    schleifenOk (optionOperand slot value) := by
  cases value with
  | absent => exact schleifenOk_leer
  | present value _ => exact schleifenOk_expr slot value

private theorem schleifenOk_optionCode (slot : Nat) (value : OptionInitializer scope count) :
    schleifenOk (optionCode slot value) := by
  exact schleifenOk_anhaengen (schleifenOk_optionOperand slot value) (schleifenOk_einzel _)

private theorem schleifenOk_releaseFragment (channel source : Nat) (secret : Bool)
    (projection : ReleaseProjektion) : schleifenOk (releaseFragment channel source secret projection) := by
  exact schleifenOk_of_schleifen_code rfl rfl (schleifenOk_einzel _)

private theorem schleifenOk_narrowFailureCode (failure : NarrowFailure result scope) :
    schleifenOk (narrowFailureCode failure) := by
  cases failure with
  | void _ => exact schleifenOk_einzel _
  | value _ payload _ =>
      exact schleifenOk_anhaengen (schleifenOk_expr 0 payload) (schleifenOk_einzel _)

private theorem schleifenOk_narrowCode (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) : schleifenOk (narrowCode source lower upper failure) := by
  simp only [narrowCode]
  exact schleifenOk_anhaengen
    (schleifenOk_anhaengen (schleifenOk_leerCode _) (schleifenOk_narrowFailureCode failure))
    (schleifenOk_einzel _)

private theorem schleifenOk_accessCode (form : Access before after) : schleifenOk (accessCode form) := by
  cases form with
  | load _ _ _ _ _ _ _ index _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_einzel _))
        (schleifenOk_einzel _)
  | store _ _ _ index value _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_expr 1 value))
        (schleifenOk_einzel _)
  | swap _ _ _ _ _ _ _ index value _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_expr 1 value))
          (schleifenOk_einzel _))
        (schleifenOk_einzel _)
  | vergleicheTausche _ _ _ _ _ _ _ index expected neu _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen
            (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_expr 1 expected))
            (schleifenOk_expr 2 neu))
          (schleifenOk_einzel _))
        (schleifenOk_einzel _)
  | holeUndAddiere _ _ _ _ _ _ _ index betrag _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_expr 1 betrag))
          (schleifenOk_einzel _))
        (schleifenOk_einzel _)
  | erwarte _ _ _ _ _ _ _ index _ _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_einzel _))
        (schleifenOk_einzel _)
  | veroeffentliche _ _ _ index value _ =>
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen (schleifenOk_expr 0 index) (schleifenOk_expr 1 value))
        (schleifenOk_einzel _)
  | zaun _ =>
      exact schleifenOk_einzel _

private theorem schleifenOk_prepend {rest : MatchCode} {arm : Fragment}
    (hrest : schleifenOk rest.body) (harm : schleifenOk arm) (payloadScope : Option Scope) :
    schleifenOk (rest.prepend arm payloadScope).body := by
  cases payloadScope with
  | none =>
      simp only [MatchCode.prepend]
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen harm (schleifenOk_einzel _)) hrest
  | some scope =>
      simp only [MatchCode.prepend]
      exact schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen harm (schleifenOk_mitScope (schleifenOk_einzel _)))
          (schleifenOk_einzel _)) hrest

mutual

theorem schleifenOk_stmt (tree : Stmt result before after) : schleifenOk (stmt tree) :=
  match tree with
  | .letValue _ _ value => schleifenOk_mitScope (schleifenOk_expr_then value _)
  | .assignVar _ _ _ value _ => schleifenOk_mitScope (schleifenOk_expr_then value _)
  | @Stmt.ret _ _ _ _ _ value _ => schleifenOk_mitScope (schleifenOk_expr_then value _)
  | .ite condition yes no =>
      schleifenOk_mitScope (schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen (schleifenOk_expr_then condition _) (schleifenOk_bracedBlock yes))
          (schleifenOk_einzel _))
        (schleifenOk_bracedBlock no))
  | .retVoid _ => schleifenOk_mitScope (schleifenOk_einzel _)
  | .letMutable _ _ _ _ value _ => schleifenOk_mitScope (schleifenOk_expr_then value _)
  | .directCall call => schleifenOk_mitScope (schleifenOk_callCode call none)
  | .bindDirect _ _ written _ call => schleifenOk_mitScope (schleifenOk_callCode call (some written.type))
  | .whileBounded condition bound _ _ handler body =>
      schleifenOk_mitScope (schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen
            (schleifenOk_anhaengen
              (schleifenOk_expr_then bound (.setzePasszahl 0 ((expr 0 condition).code.length + 1)))
              (schleifenOk_expr 0 condition))
            (schleifenOk_branch (whileInstruction condition (bracedBlock body) handler)
              (SchleifenGrenze.whileBounded bound)))
          (schleifenOk_bracedBlock body))
        (schleifenOk_einzel _))
  | @Stmt.forRange _ _ _ _ _ _ name _ lo hi _ overflow body =>
      schleifenOk_mitScope (schleifenOk_anhaengen
        (schleifenOk_anhaengen
          (schleifenOk_anhaengen
            (schleifenOk_anhaengen
              (schleifenOk_anhaengen
                (schleifenOk_anhaengen (schleifenOk_expr 0 lo) (schleifenOk_expr 1 hi))
                (schleifenOk_einzel _))
              (schleifenOk_mitScope (schleifenOk_branch
                (forInstruction (bracedBlock body) overflow) (SchleifenGrenze.forRange lo hi))))
            (schleifenOk_bracedBlock body))
          (schleifenOk_mitScope (schleifenOk_einzel _)))
        (schleifenOk_mitScope (schleifenOk_einzel _)))
  | .tupleBind _ _ _ value => schleifenOk_mitScope (schleifenOk_expr_then value _)
  | .assignField (name := _) (labels := _) (types := _) _ _ _ _ _ _ value _ =>
      schleifenOk_mitScope (schleifenOk_expr_then value _)
  | .letMutableValue _ _ value => schleifenOk_mitScope (schleifenOk_expr_then value _)
  | .variantMatch value arms =>
      schleifenOk_mitScope (schleifenOk_anhaengen (schleifenOk_expr_then value _)
        (schleifenOk_variantArms arms))
  | .letOption _ _ _ _ _ value => schleifenOk_mitScope
      (schleifenOk_anhaengen (schleifenOk_optionCode 0 value) (schleifenOk_einzel _))
  | .retOption _ value => schleifenOk_mitScope
      (schleifenOk_anhaengen (schleifenOk_optionCode 0 value) (schleifenOk_einzel _))
  | .letRegion _ _ _ _ _ _ => schleifenOk_mitScope (schleifenOk_einzel _)
  | .forever _ body => schleifenOk_mitScope
      (schleifenOk_anhaengen (schleifenOk_bracedBlock body) (schleifenOk_einzel _))
  | .access form => schleifenOk_mitScope (schleifenOk_accessCode form)
  | .emit _ _ _ => schleifenOk_mitScope (schleifenOk_einzel _)
  | .release channel value _ projection _ =>
      schleifenOk_mitScope (schleifenOk_releaseFragment channel value.index value.binding.secret projection)
  | .narrowElse source _ _ lower upper _ failure =>
      schleifenOk_mitScope (schleifenOk_narrowCode source lower upper failure)

theorem schleifenOk_block (tree : Block result before after) : schleifenOk (block tree) :=
  match tree with
  | .done => schleifenOk_leer
  | .step first rest => schleifenOk_anhaengen (schleifenOk_stmt first) (schleifenOk_block rest)

theorem schleifenOk_bracedBlock (tree : BracedBlock result before) :
    schleifenOk (bracedBlock tree) :=
  match tree with
  | @BracedBlock.braces _ _ after body =>
      schleifenOk_mitScope (scope := after)
        (schleifenOk_anhaengen (schleifenOk_block body) (schleifenOk_einzel _))

theorem schleifenOk_variantArms (tree : VariantArms result scope allowed labels payloads) :
    schleifenOk (variantArms tree).body :=
  match tree with
  | .done => schleifenOk_leer
  | .nullary _ _ body rest =>
      schleifenOk_prepend (schleifenOk_variantArms rest) (schleifenOk_bracedBlock body) none
  | .payload (type := type) _ binder _ body rest =>
      schleifenOk_prepend (schleifenOk_variantArms rest) (schleifenOk_bracedBlock body)
        (some (payloadBinding binder type :: scope))
  | .wildcard body _ _ => schleifenOk_bracedBlock body
termination_by structural tree
end

private theorem schleifenOk_measurePrologue (m : Option (Measure scope)) :
    schleifenOk (measurePrologue m) := by
  cases m with
  | none => exact schleifenOk_leer
  | some m =>
      exact schleifenOk_anhaengen (schleifenOk_expr 0 m.expression) (schleifenOk_einzel _)

private theorem schleifenOk_functionCode (result : Option WrittenType) (measure : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) : schleifenOk (functionCode result measure body) := by
  exact schleifenOk_mitScope
    (schleifenOk_anhaengen
      (schleifenOk_anhaengen (schleifenOk_measurePrologue measure) (schleifenOk_bracedBlock body))
      (schleifenOk_einzel _))

private theorem schleifenOk_asyncFunctionFragment (name : Identifier) (params : List (Ty .value))
    (result : Option (Ty .value)) (globals : Nat) (effects : Option (List CarrierEffect))
    (body : Fragment) (hbody : schleifenOk body) :
    schleifenOk (asyncFunctionFragment name params result globals effects body) := by
  simp only [asyncFunctionFragment, asyncPollBody]
  exact schleifenOk_anhaengen (schleifenOk_einzel _)
    (schleifenOk_anhaengen (schleifenOk_leerCode _) hbody)

theorem schleifenOk_decl (tree : Decl before after) : schleifenOk (decl tree) := by
  match tree with
  | .constant _ _ _ _ value _ _ =>
      simp only [decl]
      exact schleifenOk_anhaengen (schleifenOk_expr 0 value) (schleifenOk_einzel _)
  | .function name _ parameters result _ measure body _ _ effects _ =>
      simp only [decl]
      exact schleifenOk_anhaengen (schleifenOk_einzel _)
        (schleifenOk_functionCode result measure body)
  | .record _ _ _ _ _ => exact schleifenOk_einzel _
  | .tagged _ _ _ _ _ _ => exact schleifenOk_einzel _
  | .table item => exact schleifenOk_einzel _
  | .effectGroup item => exact schleifenOk_einzel _
  | .environment name abi row _ =>
      exact schleifenOk_of_schleifen_code rfl rfl (schleifenOk_einzel _)
  | .asyncFunction a =>
      simp only [decl]
      exact schleifenOk_mitScope
        (schleifenOk_asyncFunctionFragment a.1.name
          (a.1.parameters.map fun p => (Parameter.written p).type)
          (writtenResult a.1.result) before.length (declaredEffects a.1.effects)
          (functionCode a.1.result none a.1.body)
          (schleifenOk_functionCode a.1.result none a.1.body))

theorem schleifenOk_unitBody (tree : UnitBody before after) : schleifenOk (unitBody tree) := by
  match tree with
  | .done => exact schleifenOk_leer
  | .step first rest => exact schleifenOk_anhaengen (schleifenOk_decl first) (schleifenOk_unitBody rest)

theorem schleifenOk_programm (tree : Ast.Unit) : schleifenOk (programm tree) := by
  simp only [programm]
  exact schleifenOk_anhaengen
    (schleifenOk_anhaengen
      (schleifenOk_unitBody tree.2)
      (schleifenOk_mitScope (schleifenOk_einzel _)))
    (schleifenOk_mitScope (schleifenOk_einzel _))

/-- Statement (1): a unit's loop table records at most one row per test address. -/
theorem programm_schleifen_eindeutig (u : Ast.Unit) : (schleifenPcs (programm u)).Nodup :=
  (schleifenOk_programm u).1

private theorem grenzenMax_eq_zero_of_not_mem {table : List (Nat × SchleifenGrenze)} {pc : Nat}
    (absent : ∀ bound : SchleifenGrenze, (pc, bound) ∉ table) : grenzenMax table pc = 0 := by
  induction table with
  | nil => rfl
  | cons head tail ih =>
      rcases head with ⟨q, row⟩
      simp only [grenzenMax]
      have hq : q ≠ pc := by
        intro eq
        subst q
        exact absent row (show (pc, row) ∈ (pc, row) :: tail from List.mem_cons_self)
      rw [if_neg hq]
      rw [ih (by
        intro bound here
        exact absent bound (List.mem_cons_of_mem _ here))]
      omega

/-- With a unique test address, the largest recorded bound at that address is
    exactly the pass count of the single row stored there. -/
theorem grenzenMax_eq_of_nodup {table : List (Nat × SchleifenGrenze)} {pc : Nat}
    {row : SchleifenGrenze} (nodup : (table.map fun entry => entry.1).Nodup)
    (mem : (pc, row) ∈ table) : grenzenMax table pc = row.paesse := by
  induction table with
  | nil => cases mem
  | cons head tail ih =>
      rcases head with ⟨q, first⟩
      simp only [List.map_cons] at nodup
      obtain ⟨notIn, tailNodup⟩ := List.nodup_cons.mp nodup
      simp only [grenzenMax]
      simp only [List.mem_cons] at mem
      by_cases eq : q = pc
      · subst q
        have rowEq : first = row := by
          rcases mem with same | inTail
          · exact (congrArg Prod.snd same).symm
          · have : pc ∈ tail.map (fun entry : Nat × SchleifenGrenze => entry.1) :=
              List.mem_map.mpr ⟨(pc, row), inTail, rfl⟩
            exact (notIn this).elim
        subst first
        rw [if_pos rfl]
        have absent : ∀ bound : SchleifenGrenze, (pc, bound) ∉ tail := by
          intro bound here
          have : pc ∈ tail.map (fun entry : Nat × SchleifenGrenze => entry.1) :=
            List.mem_map.mpr ⟨(pc, bound), here, rfl⟩
          exact notIn this
        rw [grenzenMax_eq_zero_of_not_mem absent]
        omega
      · rw [if_neg eq]
        have inTail : (pc, row) ∈ tail := by
          rcases mem with same | inTail
          · exact (eq (congrArg Prod.fst same).symm).elim
          · exact inTail
        rw [ih tailNodup inTail]
        omega

/-- Statement (2): the static pass count of a loop statement equals the largest
    row at its test address, so every admitted counter value is bounded by it. -/
theorem schleifenStart_passBound_ausEindeutigkeit (u : Ast.Unit) {test passes : Nat}
    (row : SchleifenGrenze) (mem : (test, row) ∈ (programm u).schleifen)
    (equal : passes = row.paesse) :
    ∀ n, (kostenGrenzen u).zaehler test n → n ≤ passes := by
  intro n admitted
  have bound : n ≤ grenzenMax (programm u).schleifen test :=
    kostenGrenzen_zaehler_le_grenzenMax u admitted
  rw [grenzenMax_eq_of_nodup (programm_schleifen_eindeutig u) mem] at bound
  omega

/-- Statement (3): a counter installed at a loop setup is fresh for the pass
    keys inherited from enclosing loops. The inherited keys lie outside the
    slice that contains the setup and its test. -/
theorem schleifenStart_paesse_fresh {pc codeLen test : Nat} {base : KostenRestZeile}
    (frei : PassFrei pc codeLen base) (inside : pc ≤ test) (before : test < pc + codeLen) :
    ∀ p ∈ base.paesse, p.1 ≠ test := by
  intro p mem eq
  rcases frei p mem with left | right <;> omega

end Gabbro.Core.Beobachtung
