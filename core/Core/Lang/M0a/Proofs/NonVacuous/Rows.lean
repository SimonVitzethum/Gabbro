module

public import Core.Lang.M0a.Proofs.Refuted.Solo
public import Core.Trusted.Goal.StatementBase

/-
  A refused text that selects every row but the ones left out: the rows, the host contract and what the goal forces are
  read off its header by computation.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- The rows the header selects. -/
def rowsIn (ds : List DeclLine) : List Nat :=
  (ds.flatMap fun d => match d with
    | .row i => [i]
    | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30]

/-- Every row a text with a secret, a key, a device, a clock and a durable region needs, with the bound 1. -/
def everyRow : List Nat :=
  [36, 3, 5, 7, 9, 10, 11, 12, 13, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 37]

/-- A header that selects every row but `i`, before it the declarations `ds`. -/
def headBut (ds : List DeclLine) (i : Nat) : List DeclLine :=
  ds ++ (everyRow.filter fun j => j != i).map DeclLine.row

/-- No channel is named open. -/
def closedIn (ds : List DeclLine) : Bool := ds.all fun d => match d with
  | .opens _ => false
  | _ => true

/-- Each outside party and each device of the header is confined. -/
def confinedIn (ds : List DeclLine) : Bool := ds.all fun d => match d with
  | .outside c _ => (rowsIn ds).contains (32 * (c % 2 ^ 64))
  | .device _ c _ => (rowsIn ds).contains (32 * (busSide c % 2 ^ 64))
  | _ => true

/-- The header of the text `p` is `ds`, and it names no channel open. -/
structure HeadIs (ds : List DeclLine) (p : String) : Prop where
  lines : declLines p = ds
  rows : rowsOfText p = rowsIn ds
  time : opensTiming p = false
  freq : opensFrequency p = false

theorem head_is {p : String} (hl : declLines p = ds) (h : closedIn ds = true) : HeadIs ds p := by
  have hc : ∀ d ∈ ds, ∀ t, d ≠ .opens t := by
    rintro d hd t rfl
    exact Bool.false_ne_true (List.all_eq_true.mp h _ hd)
  refine ⟨hl, ?_, ?_, ?_⟩
  · unfold rowsOfText
    rw [hl]
    rfl
  · unfold opensTiming
    rw [hl]
    refine List.any_eq_false.mpr fun d hd h => ?_
    cases d <;> first | exact hc _ hd _ rfl | cases h
  · unfold opensFrequency
    rw [hl]
    refine List.any_eq_false.mpr fun d hd h => ?_
    cases d <;> first | exact hc _ hd _ rfl | cases h

namespace HeadIs

variable {p : String}

theorem has (P : HeadIs ds p) {i : Nat} (h : (rowsIn ds).contains i = true) : i ∈ rowsOfText p := by
  rw [P.rows]
  exact List.contains_iff_mem.mp h

theorem hasNot (P : HeadIs ds p) {i : Nat} (h : (rowsIn ds).contains i = false) : i ∉ rowsOfText p := by
  rw [P.rows]
  exact fun hi => Bool.false_ne_true (h.symm.trans (List.contains_iff_mem.mpr hi))

/-- The host contract the header selects. -/
theorem os (P : HeadIs ds p) {n : Nat} (h : ds.foldl (fun b d => match d with | .os n => n | _ => b) 0 = n) :
    osOfText p = n := by
  unfold osOfText
  rw [P.lines]
  exact h

/-- An outside party of the text is a declared one or the bus side of a declared device. -/
theorem party (P : HeadIs ds p) {c : Ctx} (h : (stage.decl p).outside c = true) :
    (∃ k, .outside c k ∈ ds) ∨ ∃ dv c' ps, .device dv c' ps ∈ ds ∧ busSide c' = c := by
  have h : (declLines p).any _ = true := h
  rw [P.lines] at h
  obtain ⟨d, hd, h⟩ := List.any_eq_true.mp h
  cases d <;> first | cases h | skip
  · exact .inl ⟨_, beq_iff_eq.mp h ▸ hd⟩
  · exact .inr ⟨_, _, _, hd, beq_iff_eq.mp h⟩

theorem outside (P : HeadIs ds p) (h : confinedIn ds = true) : ForcedOutside stage p := by
  intro c hc
  rcases P.party hc with ⟨k, hd⟩ | ⟨dv, c', ps, hd, rfl⟩
  · exact P.has (List.all_eq_true.mp h _ hd)
  · exact P.has (List.all_eq_true.mp h _ hd)

end HeadIs

/-- What makes a text a refused one for the pins of the rows. -/
def pinOk (ds : List DeclLine) (ss : List Stmt) : Bool :=
  refOk ds ss && closedIn ds && ss.any fun s => !(stmtOperands s).isEmpty

/-- A refused text of the pins of the rows. -/
structure Pin (ds : List DeclLine) (ss : List Stmt) : Prop where
  ok : refOk ds ss = true
  no : ¬ stage.accepts (refText ds ss)
  well : WellFormedText (refText ds ss)
  lines : declLines (refText ds ss) = ds
  rows : rowsOfText (refText ds ss) = rowsIn ds
  time : opensTiming (refText ds ss) = false
  freq : opensFrequency (refText ds ss) = false

theorem pin_of (h : pinOk ds ss = true) : Pin ds ss := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  obtain ⟨s, hs, h4⟩ := List.any_eq_true.mp h1.2
  have hl := (readable_of h2.1).declLines
  have H := head_is hl h2.2
  refine ⟨h2.1, fun h => ?_, refText_well h2.1, hl, H.rows, H.time, H.freq⟩
  have h : accepts (refText ds ss) = true := h
  rw [refText_refused h2.1 hs fun h5 => by rw [h5] at h4; cases h4] at h
  cases h

namespace Pin

theorem head (P : Pin ds ss) : HeadIs ds (refText ds ss) := ⟨P.lines, P.rows, P.time, P.freq⟩

theorem has (P : Pin ds ss) {i : Nat} (h : (rowsIn ds).contains i = true) : i ∈ rowsOfText (refText ds ss) :=
  P.head.has h

theorem hasNot (P : Pin ds ss) {i : Nat} (h : (rowsIn ds).contains i = false) : i ∉ rowsOfText (refText ds ss) :=
  P.head.hasNot h

theorem timing (P : Pin ds ss) (h : (rowsIn ds).contains 5 = true) : TimingStated (refText ds ss) :=
  ⟨fun _ => P.time, fun _ => P.has h⟩

theorem frequency (P : Pin ds ss) (h : (rowsIn ds).contains 37 = true) : FrequencyStated (refText ds ss) :=
  ⟨fun _ => P.freq, fun _ => P.has h⟩

theorem os (P : Pin ds ss) {n : Nat} (h : ds.foldl (fun b d => match d with | .os n => n | _ => b) 0 = n) :
    osOfText (refText ds ss) = n := P.head.os h

theorem party (P : Pin ds ss) {c : Ctx} (h : (stage.decl (refText ds ss)).outside c = true) :
    (∃ k, .outside c k ∈ ds) ∨ ∃ dv c' ps, .device dv c' ps ∈ ds ∧ busSide c' = c := P.head.party h

theorem outside (P : Pin ds ss) (h : confinedIn ds = true) : ForcedOutside stage (refText ds ss) := P.head.outside h

/-- No row bounds the duration of an instruction. -/
theorem unbounded (P : Pin ds ss) (h : (rowsIn ds).all (fun i => i % 32 != 4) = true) (m : Nat) :
    32 * m + 4 ∉ rowsOfText (refText ds ss) := by
  rw [P.rows]
  exact fun hm => bne_iff_ne.mp (List.all_eq_true.mp h _ hm) (Nat.mul_add_mod 32 m 4)

end Pin

end Gabbro.Core.Lang.M0a
