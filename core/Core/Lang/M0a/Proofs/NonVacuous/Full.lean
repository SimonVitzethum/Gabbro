module

public import Core.Lang.M0a.Proofs.NonVacuous.Rows
public import Core.Lang.M0a.Proofs.Refuted.Hardware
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

/-- A refused text with the header `ds` that selects what the goal asks of an accepted one. -/
def fullOk (ds : List DeclLine) (ss : List Stmt) : Bool :=
  pinOk ds ss && soloOk ds && confinedIn ds && everyRow.all (rowsIn ds).contains && !(rowsIn ds).contains 8 &&
    (osIn ds).beq 1 &&
    (rowsIn ds).all fun i => (i % 32 != 4 || 0 < i / 32) && (i % 32 != 6 || i / 32 == 1) && i % 32 != 16

/-- The rows every accepted text selects, whatever it holds. -/
def steadyRows : List Nat := [7, 18, 19, 24, 25, 26, 27, 29, 30, 31]

/-- Some hardware with a keyed hash. -/
noncomputable def keyedHw : Hw := Hw.CryptoOk_erfuellbar.choose

theorem keyedHw_ok : keyedHw.CryptoOk := Hw.CryptoOk_erfuellbar.choose_spec

/-- Hardware on which every row holds, for the text `p`. -/
noncomputable def fullHw (p : String) : Hw :=
  goodHw keyedHw (((S.osCatalogue (osOfText p)).map fun c => c.io.blind).getD false) (stage.decl p).level
    (stage.decl p).reveal

theorem fullHw_plain (p : String) : PlainHw (fullHw p) := ⟨rfl, rfl, rfl⟩

/-- What `fullOk` gives. -/
structure Full (ds : List DeclLine) (ss : List Stmt) : Prop where
  pin : Pin ds ss
  solo : Solo ds ss
  steady : ∀ i ∈ steadyRows, i ∈ stage.rowsOf (refText ds ss)
  forced : ForcedRows stage (refText ds ss)
  holds : stage.rowsHold (refText ds ss) (fullHw (refText ds ss))

theorem full_of (h : fullOk ds ss = true) : Full ds ss := by
  obtain ⟨h, h7⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have P := pin_of h1
  have r : ∀ {i}, everyRow.contains i = true → i ∈ rowsOfText (refText ds ss) := fun hi =>
    P.has (List.all_eq_true.mp h4 _ (List.contains_iff_mem.mp hi))
  have t : TimingStated (refText ds ss) := ⟨fun _ => P.time, fun _ => r rfl⟩
  have f : FrequencyStated (refText ds ss) := ⟨fun _ => P.freq, fun _ => r rfl⟩
  have two : ∀ {i}, i ∈ [29, 30] → i ∈ rowsOfText (refText ds ss) := fun hi => by
    rw [P.rows]; exact List.mem_append_right _ hi
  have s29 : 29 ∈ rowsOfText (refText ds ss) := two (.head _)
  have s30 : 30 ∈ rowsOfText (refText ds ss) := two (.tail _ (.head _))
  refine ⟨P, solo_of P.ok h2, ?_, ⟨fun _ => r rfl, fun _ => r rfl, fun _ => r rfl, fun _ => r rfl, fun _ => r rfl,
    fun _ => ⟨t, r rfl, r rfl, r rfl, r rfl, f⟩, fun _ => ⟨t, r rfl, r rfl, P.os (Nat.eq_of_beq_eq_true h6), f⟩,
    P.outside h3, fun _ => ⟨r rfl, r rfl, r rfl, r rfl, s30⟩, fun _ => ⟨1, r rfl⟩,
    fun _ => ⟨P.hasNot (Bool.not_eq_true' _ |>.mp h5), r rfl⟩⟩,
    ⟨fun i hi => ?_, goodHw_platform _ _ _ _, rfl, rfl, rfl, rfl⟩⟩
  · intro i hi
    simp only [steadyRows, List.mem_cons, List.not_mem_nil, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact r rfl | exact s29 | exact s30
  · have hi : i ∈ rowsOfText (refText ds ss) := hi
    rw [P.rows] at hi
    have h8 := List.all_eq_true.mp h7 i hi
    obtain ⟨h8, h16⟩ := Bool.and_eq_true_iff.mp h8
    obtain ⟨h4', h6'⟩ := Bool.and_eq_true_iff.mp h8
    have k : Kept i := by
      refine ⟨fun e => ?_, fun e => ?_, fun e => absurd e (bne_iff_ne.mp h16)⟩
      · rcases Bool.or_eq_true_iff.mp h4' with h | h
        · exact absurd e (bne_iff_ne.mp h)
        · exact decide_eq_true_iff.mp h
      · rcases Bool.or_eq_true_iff.mp h6' with h | h
        · exact absurd e (bne_iff_ne.mp h)
        · exact beq_iff_eq.mp h
    exact goodHw_row keyedHw_ok _ _ _ k

end Gabbro.Core.Lang.M0a
