module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.FreiVorWeitergabe

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual

/-- A fragment is loop-fresh when every loop statement inside it has all keys
    from enclosing loops strictly before its own test address. `keys` records
    the test addresses of the loops enclosing this fragment; `pc` is the
    fragment's first emitted position. The pass multipliers are immaterial. -/
def freieSchleifenStmt (pc : Nat) (keys : List Nat) (tree : Stmt result before after) : Prop :=
  match tree with
  | .whileBounded condition bound _ _ _ body =>
      let init := (expr 0 bound).code.length + 1
      let cond := (expr 0 condition).code.length
      let test := pc + init + cond
      let bodyPc := pc + init + cond + 1
      (∀ p ∈ keys, p < pc) ∧
      (∀ p ∈ keys, p ≠ test) ∧
      freieSchleifenBraced bodyPc (test :: keys) body
  | .forRange _ _ lower upper _ _ body =>
      let init := (expr 0 lower).code.length + (expr 1 upper).code.length + 1
      let test := pc + init
      let bodyPc := pc + init + 1
      (∀ p ∈ keys, p < pc) ∧
      (∀ p ∈ keys, p ≠ test) ∧
      freieSchleifenBraced bodyPc (test :: keys) body
  | .ite condition yes no =>
      let headLen := (expr 0 condition).code.length + 1
      let yesPc := pc + headLen
      let noPc := yesPc + (bracedBlock yes).code.length + 1
      (∀ p ∈ keys, p < pc) ∧
      freieSchleifenBraced yesPc keys yes ∧
      freieSchleifenBraced noPc keys no
  | .variantMatch value arms =>
      let headLen := (expr 0 value).code.length + 1
      let armPc := pc + headLen
      (∀ p ∈ keys, p < pc) ∧
      freieSchleifenArms armPc keys arms
  | _ => ∀ p ∈ keys, p < pc

def freieSchleifenBlock (pc : Nat) (keys : List Nat) (tree : Block result before after) : Prop :=
  match tree with
  | .done => True
  | .step first rest =>
      freieSchleifenStmt pc keys first ∧
      freieSchleifenBlock (pc + (stmt first).code.length) keys rest

def freieSchleifenBraced (pc : Nat) (keys : List Nat) (tree : BracedBlock result before) : Prop :=
  match tree with
  | .braces body => freieSchleifenBlock pc keys body

def freieSchleifenArms (pc : Nat) (keys : List Nat)
    (tree : VariantArms result scope allowed labels payloads) : Prop :=
  match tree with
  | .done => True
  | .nullary _ _ body rest =>
      freieSchleifenBraced pc keys body ∧
      freieSchleifenArms (pc + (bracedBlock body).code.length + 1) keys rest
  | .payload _ _ _ body rest =>
      freieSchleifenBraced pc keys body ∧
      freieSchleifenArms (pc + (bracedBlock body).code.length + 2) keys rest
  | .wildcard body _ _ => freieSchleifenBraced pc keys body
termination_by structural tree
end

mutual

theorem freieSchleifenStmt_of_frei (tree : Stmt result before after) (pc : Nat)
    (keys : List Nat) (entry : ∀ p ∈ keys, p < pc) : freieSchleifenStmt pc keys tree :=
  match tree with
  | .whileBounded condition bound _ _ _ body => by
      let init := (expr 0 bound).code.length + 1
      let cond := (expr 0 condition).code.length
      have inside : pc ≤ pc + init + cond := by omega
      have shift : pc ≤ pc + init + cond + 1 := by omega
      have bodyEntry : ∀ p ∈ (pc + init + cond) :: keys, p < pc + init + cond + 1 := by
        intro p mem
        simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · omega
        · exact Nat.lt_of_lt_of_le (entry p mem) shift
      dsimp only [freieSchleifenStmt]
      exact ⟨entry, freiVor_fresh entry inside,
        freieSchleifenBraced_of_frei body (pc + init + cond + 1)
          ((pc + init + cond) :: keys) bodyEntry⟩
  | .forRange _ _ lower upper _ _ body => by
      let init := (expr 0 lower).code.length + (expr 1 upper).code.length + 1
      have inside : pc ≤ pc + init := by omega
      have shift : pc ≤ pc + init + 1 := by omega
      have bodyEntry : ∀ p ∈ (pc + init) :: keys, p < pc + init + 1 := by
        intro p mem
        simp only [List.mem_cons] at mem
        rcases mem with rfl | mem
        · omega
        · exact Nat.lt_of_lt_of_le (entry p mem) shift
      dsimp only [freieSchleifenStmt]
      exact ⟨entry, freiVor_fresh entry inside,
        freieSchleifenBraced_of_frei body (pc + init + 1)
          ((pc + init) :: keys) bodyEntry⟩
  | .ite condition yes no => by
      let yesPc := pc + (expr 0 condition).code.length + 1
      let noPc := yesPc + (bracedBlock yes).code.length + 1
      have yesShift : pc ≤ yesPc := by omega
      have noShift : pc ≤ noPc := by omega
      have yesEntry : ∀ p ∈ keys, p < yesPc :=
        fun p mem => Nat.lt_of_lt_of_le (entry p mem) yesShift
      have noEntry : ∀ p ∈ keys, p < noPc :=
        fun p mem => Nat.lt_of_lt_of_le (entry p mem) noShift
      dsimp only [freieSchleifenStmt]
      exact ⟨entry, freieSchleifenBraced_of_frei yes yesPc keys yesEntry,
        freieSchleifenBraced_of_frei no noPc keys noEntry⟩
  | .variantMatch value arms => by
      let armPc := pc + (expr 0 value).code.length + 1
      have shift : pc ≤ armPc := by omega
      have armEntry : ∀ p ∈ keys, p < armPc :=
        fun p mem => Nat.lt_of_lt_of_le (entry p mem) shift
      dsimp only [freieSchleifenStmt]
      exact ⟨entry, freieSchleifenArms_of_frei arms armPc keys armEntry⟩
  | .letValue .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .assignVar .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .ret .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .retVoid .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .letMutable .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .directCall .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .bindDirect .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .tupleBind .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .assignField .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .letMutableValue .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .letOption .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .retOption .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .letRegion .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .forever .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .access .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .emit .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .release .. => by
      dsimp only [freieSchleifenStmt]
      exact entry
  | .narrowElse .. => by
      dsimp only [freieSchleifenStmt]
      exact entry

theorem freieSchleifenBlock_of_frei (tree : Block result before after) (pc : Nat)
    (keys : List Nat) (entry : ∀ p ∈ keys, p < pc) : freieSchleifenBlock pc keys tree :=
  match tree with
  | .done => True.intro
  | .step first rest => by
      have shift : pc ≤ pc + (stmt first).code.length := by omega
      have restEntry : ∀ p ∈ keys, p < pc + (stmt first).code.length :=
        fun p mem => Nat.lt_of_lt_of_le (entry p mem) shift
      exact ⟨freieSchleifenStmt_of_frei first pc keys entry,
        freieSchleifenBlock_of_frei rest (pc + (stmt first).code.length) keys restEntry⟩

theorem freieSchleifenBraced_of_frei (tree : BracedBlock result before) (pc : Nat)
    (keys : List Nat) (entry : ∀ p ∈ keys, p < pc) : freieSchleifenBraced pc keys tree :=
  match tree with
  | .braces body => freieSchleifenBlock_of_frei body pc keys entry

theorem freieSchleifenArms_of_frei (tree : VariantArms result scope allowed labels payloads)
    (pc : Nat) (keys : List Nat) (entry : ∀ p ∈ keys, p < pc) :
    freieSchleifenArms pc keys tree :=
  match tree with
  | .done => True.intro
  | .nullary _ _ body rest => by
      have shift : pc ≤ pc + (bracedBlock body).code.length + 1 := by omega
      have restEntry : ∀ p ∈ keys, p < pc + (bracedBlock body).code.length + 1 :=
        fun p mem => Nat.lt_of_lt_of_le (entry p mem) shift
      exact ⟨freieSchleifenBraced_of_frei body pc keys entry,
        freieSchleifenArms_of_frei rest (pc + (bracedBlock body).code.length + 1) keys restEntry⟩
  | .payload _ _ _ body rest => by
      have shift : pc ≤ pc + (bracedBlock body).code.length + 2 := by omega
      have restEntry : ∀ p ∈ keys, p < pc + (bracedBlock body).code.length + 2 :=
        fun p mem => Nat.lt_of_lt_of_le (entry p mem) shift
      exact ⟨freieSchleifenBraced_of_frei body pc keys entry,
        freieSchleifenArms_of_frei rest (pc + (bracedBlock body).code.length + 2) keys restEntry⟩
  | .wildcard body _ _ => freieSchleifenBraced_of_frei body pc keys entry
termination_by structural tree
end

/-- The unit's function return row carries no inherited pass key, so every loop
    statement reachable from it is fresh without any further assumption. -/
theorem schleifenStart_paesse_fresh_unit (pc prolog : Nat)
    (body : BracedBlock result scope) : freieSchleifenBraced (pc + prolog) [] body := by
  apply freieSchleifenBraced_of_frei
  intro p mem
  simp only [List.not_mem_nil] at mem

end Gabbro.Core.Beobachtung
