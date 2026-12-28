module

public import Core.Lang.M0a.Proofs.NonVacuous.Rows
public import Core.Trusted.Proofs.Platform.Hardware

/-
  Refused texts whose header selects every row an accepted text of any shape must select, and the hardware on which all
  of these rows hold and every declared party is confined: what breaks a leg there is the text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- The header `ds` with the blind host contract and every row. -/
def fullHead (ds : List DeclLine) : List DeclLine := ds ++ DeclLine.os 1 :: everyRow.map .row

/-- The host contract the header selects. -/
def osIn (ds : List DeclLine) : Nat := ds.foldl (fun b d => match d with | .os n => n | _ => b) 0

/-- The fault envelope the header declares. -/
def faultsIn (ds : List DeclLine) : Option (Nat × Option Nat) :=
  ds.foldl (fun o d => match d with | .faults n p => some (n, p) | _ => o) none

/-- The header selects what the goal asks of an accepted text of its shape. -/
def rowsOk (ds : List DeclLine) : Bool :=
  confinedIn ds && (everyRow.all fun i => (rowsIn ds).contains i || i == 3 && (faultsIn ds).isSome) &&
    !(rowsIn ds).contains 8 && (osIn ds).beq 1 &&
    (rowsIn ds).all fun i => (i % 32 != 4 || 0 < i / 32) && (i % 32 != 6 || i / 32 == 1) && i % 32 != 16 && i % 32 != 8

/-- A refused text with the header `ds` that selects what the goal asks of an accepted one. -/
def fullOk (ds : List DeclLine) (ss : List Stmt) : Bool := pinOk ds ss && soloOk ds && rowsOk ds

/-- A header without the row that rules out faults of memory. -/
def faultyHead (ds : List DeclLine) : List DeclLine := headBut (ds ++ [.os 1]) 3

/-- Some hardware with a keyed hash. -/
noncomputable def keyedHw : Hw := { Hw.CryptoOk_erfuellbar.choose with pool := none }

theorem keyedHw_ok : keyedHw.CryptoOk := Hw.CryptoOk_erfuellbar.choose_spec

/-- Hardware on which every row holds, for the text `p`. -/
noncomputable def fullHw (p : String) : Hw :=
  goodHw keyedHw (((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false) (stage.decl p).level
    (stage.decl p).reveal

/-- A row about something else than crashes holds whether the hardware may crash or not. -/
theorem holds_crashes {h : Hw} {i : Nat} (x : Bool) (h8 : i % 32 ≠ 8) (hh : (catalogue i).holds h) :
    (catalogue i).holds { h with crashes := x } := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hh ⊢
  generalize i % 32 = k at hlt h8 hh ⊢
  match k, hlt with
  | 8, _ => exact absurd rfl h8
  | 5, _ | 13, _ | 22, _ | 24, _ =>
    have hh : Row.holds (if i / 32 = 1 then _ else _) _ := hh
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hh ⊢
      exact hh
    · rw [if_neg ha] at hh ⊢
      exact hh
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 9, _ | 10, _ | 11, _ | 12, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _
  | 31, _ => exact hh
  | n + 32, h => omega

/-- A row about something else than faults of memory holds whether the hardware has them or not. -/
theorem holds_faults {h : Hw} {i : Nat} (x : Bool) (h8 : i % 32 ≠ 3) (hh : (catalogue i).holds h) :
    (catalogue i).holds { h with faults := x } := by
  have hlt : i % 32 < 32 := Nat.mod_lt _ (by omega)
  unfold catalogue at hh ⊢
  generalize i % 32 = k at hlt h8 hh ⊢
  match k, hlt with
  | 3, _ => exact absurd rfl h8
  | 5, _ | 13, _ | 22, _ | 24, _ =>
    have hh : Row.holds (if i / 32 = 1 then _ else _) _ := hh
    show Row.holds (if i / 32 = 1 then _ else _) _
    by_cases ha : i / 32 = 1
    · rw [if_pos ha] at hh ⊢
      exact hh
    · rw [if_neg ha] at hh ⊢
      exact hh
  | 0, _ | 1, _ | 2, _ | 4, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 14, _ | 15, _ | 16, _ | 17, _
  | 18, _ | 19, _ | 20, _ | 21, _ | 23, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _
  | 31, _ => exact hh
  | n + 32, h => omega

/-- Hardware on which every row holds that does not rule out crashes (`x`), for the text `p`. -/
noncomputable def refHw (p : String) (x : Bool) : Hw := { fullHw p with crashes := x }

theorem refHw_steady (p : String) (x : Bool) : PlainHw (refHw p x) := ⟨rfl, rfl, rfl, rfl⟩

theorem fullHw_plain (p : String) : PlainHw (fullHw p) := ⟨rfl, rfl, rfl, rfl⟩

/-- The rows of a header that names none about crashes or a bound below one are ones the hardware keeps. -/
theorem HeadIs.keeps {p : String} (P : HeadIs ds p) (h : (rowsIn ds).all (fun i =>
    (i % 32 != 4 || 0 < i / 32) && (i % 32 != 6 || i / 32 == 1) && i % 32 != 16 && i % 32 != 8) = true) :
    ∀ i ∈ rowsOfText p, Kept i ∧ i % 32 ≠ 8 := by
  intro i hi
  rw [P.rows] at hi
  obtain ⟨h9, h8⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i hi)
  obtain ⟨h9, h16⟩ := Bool.and_eq_true_iff.mp h9
  obtain ⟨h4, h6⟩ := Bool.and_eq_true_iff.mp h9
  refine ⟨⟨fun e => ?_, fun e => ?_, fun e => absurd e (bne_iff_ne.mp h16)⟩, bne_iff_ne.mp h8⟩
  · rcases Bool.or_eq_true_iff.mp h4 with h | h
    · exact absurd e (bne_iff_ne.mp h)
    · exact decide_eq_true_iff.mp h
  · rcases Bool.or_eq_true_iff.mp h6 with h | h
    · exact absurd e (bne_iff_ne.mp h)
    · exact beq_iff_eq.mp h

/-- The rows of such a header are ones the hardware keeps, and none is about crashes. -/
theorem HeadIs.kept {p : String} (P : HeadIs ds p) (h : rowsOk ds = true) :
    ∀ i ∈ rowsOfText p, Kept i ∧ i % 32 ≠ 8 := P.keeps (Bool.and_eq_true_iff.mp h).2

theorem HeadIs.selects {p : String} (P : HeadIs ds p) (h : rowsOk ds = true) : Selects stage p := by
  obtain ⟨h, h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h3, h4⟩ := Bool.and_eq_true_iff.mp h
  have r : ∀ {i}, (everyRow.contains i && i != 3) = true → i ∈ rowsOfText p := fun hi => by
    obtain ⟨hi, hj⟩ := Bool.and_eq_true_iff.mp hi
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 _ (List.contains_iff_mem.mp hi)) with h | h
    · exact P.has h
    · exact absurd (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1) (bne_iff_ne.mp hj)
  have r3 : (stage.decl p).faults = none → 3 ∈ rowsOfText p := fun h => by
    have h : (declLines p).foldl _ none = none := h
    rw [P.lines] at h
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h4 3 (List.contains_iff_mem.mp rfl)) with h' | h'
    · exact P.has h'
    · have h' := (Bool.and_eq_true_iff.mp h').2
      rw [show faultsIn ds = none from h] at h'
      cases h'
  have t : TimingStated p := ⟨fun _ => P.time, fun _ => r rfl⟩
  have f : FrequencyStated p := ⟨fun _ => P.freq, fun _ => r rfl⟩
  have two : ∀ {i}, i ∈ [29, 30] → i ∈ rowsOfText p := fun hi => by
    rw [P.rows]; exact List.mem_append_right _ hi
  have s29 : 29 ∈ rowsOfText p := two (.head _)
  have s30 : 30 ∈ rowsOfText p := two (.tail _ (.head _))
  refine ⟨?_, ⟨fun _ => r rfl, fun _ => r rfl, r3, fun _ => r rfl, fun _ => r rfl,
    fun _ => ⟨t, r rfl, r rfl, r rfl, r rfl, f⟩, fun _ => ⟨t, r rfl, r rfl, P.os (Nat.eq_of_beq_eq_true h6), f⟩,
    P.outside h3, fun _ => ⟨r rfl, r rfl, r rfl, r rfl, s30⟩, fun _ => ⟨1, r rfl⟩,
    fun _ => ⟨P.hasNot (Bool.not_eq_true' _ |>.mp h5), r rfl⟩⟩⟩
  intro i hi
  simp only [alwaysRows, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact r rfl | exact s29 | exact s30

/-- What `fullOk` gives. -/
structure Full (ds : List DeclLine) (ss : List Stmt) : Prop where
  pin : Pin ds ss
  solo : Solo ds ss
  steady : ∀ i ∈ alwaysRows, i ∈ stage.rowsOf (refText ds ss)
  forced : ForcedRows stage (refText ds ss)
  holds : stage.rowsHold (refText ds ss) (fullHw (refText ds ss))
  crash : ∀ x, stage.rowsHold (refText ds ss) (refHw (refText ds ss) x)

theorem full_of (h : fullOk ds ss = true) : Full ds ss := by
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have P := pin_of h1
  have S := P.head.selects h3
  have row : ∀ i ∈ rowsOfText (refText ds ss), (catalogue i).holds (fullHw (refText ds ss)) ∧ i % 32 ≠ 8 :=
    fun i hi => ⟨goodHw_row keyedHw_ok _ _ _ (P.head.kept h3 i hi).1, (P.head.kept h3 i hi).2⟩
  exact ⟨P, solo_of P.ok h2, S.1, S.2,
    ⟨fun i hi => (row i hi).1, goodHw_platform _ _ _ _, rfl, rfl, rfl, rfl, rfl⟩,
    fun x => ⟨fun i hi => holds_crashes x (row i hi).2 (row i hi).1,
      ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Hardware on which every row holds that does not rule out faults of memory (`f`), for the text `p`. -/
noncomputable abbrev shakyHw (p : String) (f : Bool) : Hw := { fullHw p with faults := f }

theorem Full.shaky (F : Full ds ss) (h : ((rowsIn ds).all fun i => i % 32 != 3) = true) (f : Bool) :
    stage.rowsHold (refText ds ss) (shakyHw (refText ds ss) f) :=
  ⟨fun i hi => holds_faults f (bne_iff_ne.mp (List.all_eq_true.mp h i (F.pin.rows ▸ hi))) (F.holds.1 i hi),
    ⟨⟨9, by omega, rfl⟩, fun _ _ _ => Nat.one_pos⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Such a text is a refused one that selects what an accepted text of its shape must. -/
theorem Full.refused (F : Full ds ss) (x : Bool) :
    RefusedOn stage (refText ds ss) (refHw (refText ds ss) x) :=
  ⟨F.pin.no, F.pin.well, ⟨F.steady, F.forced⟩, F.crash x, rfl⟩

/-- A run with its steps is a run. -/
theorem reaches_of_by {Sys Ev : Type} {step : Sys → Option Ev → Sys → Prop} {u v : Sys} {es : List (Option Ev)}
    (h : ReachesBy step u es v) : Reaches step u v := by
  induction h with
  | refl => exact .refl _
  | cons e h1 _ ih => exact .cons e h1 ih

end Gabbro.Core.Lang.M0a
