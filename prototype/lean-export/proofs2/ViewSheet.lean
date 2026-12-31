import Base
import Floats
import Scalars
import self
import Wp

/-! # The view crate: the sheet, in what it keeps

`sheet.begin` (called by `view.declaration` first) resets the
statement, expression and step streams, the counts and the depths,
and puts `no_lens` in place, keeping every table and word list;
`sheet.empty` already stands begun. `sheet.leave` only lowers the
depth. `sheet.type_of` reads the type table inside `VARIABLES`.
The variable operations (`fresh`, `bring`, `find`, …) and the
declaration writers below them are not proved here yet. -/
open Gab'

abbrev SheetT := Prog.«.scratch-syntax/lean-export/crates/view.sheet».«Sheet»

theorem nothing_correct :
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«nothing» ()).«used» = 0 ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«nothing» ()).«word» =
      List.replicate
        (Prog.«.scratch-syntax/lean-export/crates/tree.tree».«WORDS»).toNat 0 :=
  ⟨rfl, rfl⟩

theorem no_place_correct :
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_place» ()).«root» = 0 ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_place» ()).«from» = 0 ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_place» ()).«to» = 0 :=
  ⟨rfl, rfl, rfl⟩

theorem no_lens_correct :
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_lens» ()).«len» = 0 ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_lens» ()).«lent» = false ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_lens» ()).«at» =
      List.replicate
        (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«LENDERS»).toNat
        (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_place» ()) :=
  ⟨rfl, rfl, rfl⟩

/-- What `begin` leaves: the streams and counts reset, the tables
and word lists stand. -/
def Begun (v0 v : SheetT) : Prop :=
  v.«o».«used» = 0 ∧ v.«x».«used» = 0 ∧ v.«s».«used» = 0 ∧
  v.«steps» = 0 ∧ v.«variables» = 1 ∧ v.«depth» = 0 ∧ v.«lents» = 0 ∧
  v.«base» = 0 ∧ v.«lates» = 0 ∧ v.«loops» = 0 ∧ v.«rows_from» = 0 ∧
  v.«lens» = Prog.«.scratch-syntax/lean-export/crates/view.sheet».«no_lens» () ∧
  v.«o».«word» = v0.«o».«word» ∧ v.«x».«word» = v0.«x».«word» ∧
  v.«s».«word» = v0.«s».«word» ∧
  v.«step» = v0.«step» ∧ v.«name» = v0.«name» ∧ v.«serial» = v0.«serial» ∧
  v.«is» = v0.«is» ∧ v.«root» = v0.«root» ∧ v.«from» = v0.«from» ∧
  v.«to» = v0.«to» ∧ v.«back» = v0.«back» ∧ v.«next» = v0.«next» ∧
  v.«put» = v0.«put» ∧ v.«there» = v0.«there» ∧ v.«lent» = v0.«lent» ∧
  v.«gives» = v0.«gives» ∧ v.«item» = v0.«item» ∧ v.«fails» = v0.«fails» ∧
  v.«late» = v0.«late» ∧ v.«late_error» = v0.«late_error» ∧
  v.«late_with» = v0.«late_with» ∧ v.«label» = v0.«label» ∧
  v.«flag» = v0.«flag» ∧ v.«waits» = v0.«waits» ∧
  v.«lent_claim» = v0.«lent_claim» ∧ v.«wanting» = v0.«wanting»

theorem begin_correct (v : SheetT) :
    Begun v (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«begin» v).2 := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«begin»
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem empty_begun :
    Begun (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«empty» ())
      (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«empty» ()) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«empty»
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem leave_correct (v : SheetT) (d : Int) :
    (d ≤ v.«depth» →
      (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave» v d).2.«depth» = d) ∧
    (¬ d ≤ v.«depth» →
      (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave» v d).2.«depth» =
        v.«depth») ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave» v d).2.«name» =
      v.«name» ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave» v d).2.«is» =
      v.«is» ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave» v d).2.«o» =
      v.«o» ∧
    (Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave» v d).2.«there» =
      v.«there» := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«leave»
  by_cases h : d ≤ v.«depth»
  · rw [ite_eq_left h]
    dsimp only
    exact ⟨fun _ => rfl, fun hn => absurd h hn, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right h]
    dsimp only
    exact ⟨fun hn => absurd hn h, fun _ => rfl, rfl, rfl, rfl, rfl⟩

theorem type_of_correct (v : SheetT) (x : Int) :
    (if x ≥ Prog.«.scratch-syntax/lean-export/crates/view.sheet».«VARIABLES» then 0
      else v.«is»[x]!) =
    Prog.«.scratch-syntax/lean-export/crates/view.sheet».«type_of» v x := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«type_of»
  refine Gab'.body_of (Q := fun r =>
    (if x ≥ Prog.«.scratch-syntax/lean-export/crates/view.sheet».«VARIABLES» then 0
      else v.«is»[x]!) = r) ?_
  rw [Gab'.wp_next_ite]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Gab'.wp_next, Gab'.wp_ret]
    rw [ite_eq_left h]
  · simp only [Gab'.wp_next_go, Gab'.wp_ret]
    rw [ite_eq_right h]

abbrev RoomT := Prog.«.scratch-syntax/lean-export/crates/infer.room».«Room»

abbrev TroubleT := Prog.«.scratch-syntax/lean-export/crates/view.sheet».«Trouble»

/-- `declaration` outside the program fails with `full` and
touches nothing. -/
theorem declaration_full (r : RoomT) (v : SheetT)
    (o : Prog.«.scratch-syntax/lean-export/crates/tree.tree».«Words») (i : Int)
    (h : i ≥ Prog.«.scratch-syntax/lean-export/crates/program.tables».«ITEMS») :
    Prog.«.scratch-syntax/lean-export/crates/view.view».«declaration» r v i o =
      ((.error Prog.«.scratch-syntax/lean-export/crates/view.sheet».«Trouble».«full» : Except TroubleT Bool), r, v, o) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.view».«declaration»
  rw [ite_eq_left h]
  simp only [Gab'.body, Gab'.next]


/-- `bring` at a full depth fails with `full` and stands. -/
theorem bring_full (v : SheetT) (x : Int)
    (h : v.«depth» ≥ Prog.«.scratch-syntax/lean-export/crates/view.sheet».«VARIABLES») :
    Prog.«.scratch-syntax/lean-export/crates/view.sheet».«bring» v x =
      ((.error Prog.«.scratch-syntax/lean-export/crates/view.sheet».«Trouble».«full» :
        Except TroubleT Unit), v) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«bring»
  rw [ite_eq_left h]
  simp only [Gab'.body, Gab'.next]

/-- `bring` below a full depth puts `x` at the depth place and
steps the depth up; everything else stands. -/
theorem bring_ok (v : SheetT) (x : Int)
    (h : ¬ v.«depth» ≥ Prog.«.scratch-syntax/lean-export/crates/view.sheet».«VARIABLES») :
    Prog.«.scratch-syntax/lean-export/crates/view.sheet».«bring» v x =
      ((.ok () : Except TroubleT Unit),
        (v.«set'there» (Gab'.set v.«there» v.«depth» x)).«set'depth» (v.«depth» + 1)) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«bring»
  rw [ite_eq_right h]
  simp only [Gab'.body, Gab'.next]

/-- `fresh` at a full variable count fails with `full` and stands. -/
theorem fresh_full (v : SheetT) (name t : Int)
    (h : v.«variables» ≥ Prog.«.scratch-syntax/lean-export/crates/view.sheet».«VARIABLES») :
    Prog.«.scratch-syntax/lean-export/crates/view.sheet».«fresh» v name t =
      ((.error Prog.«.scratch-syntax/lean-export/crates/view.sheet».«Trouble».«full» :
        Except TroubleT Int), v) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/view.sheet».«fresh»
  dsimp only
  rw [ite_eq_left h]
  simp only [Gab'.body, Gab'.next]


#print axioms begin_correct
#print axioms empty_begun
#print axioms leave_correct
#print axioms type_of_correct
#print axioms declaration_full
#print axioms bring_full
#print axioms bring_ok
#print axioms fresh_full
