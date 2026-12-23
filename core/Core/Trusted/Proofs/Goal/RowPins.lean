module

public import Core.Trusted.Goal.StatementNonVacuous
public import Core.Trusted.Proofs.Goal.PinText

/-
  What a text of pin lines declares: the rows its lines select and nothing else that forces a row (`pin_quiet`), so
  the pins of `CodeModel.NonVacuous` (`Goal.BlindContract`, `Goal.Row28Pin`, `Goal.RowPins2`, `Goal.Row34Pins`,
  `Code.DurablePin`) read every component off the list of lines.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

theorem pin_printable {ds : List DeclLine} (h : ds.all pinLine = true) : ∀ d ∈ ds, DeclPrintable d := by
  intro d hd
  have h1 := List.all_eq_true.mp h d hd
  cases d <;> first | exact True.intro | cases h1

theorem pin_declLines {ds : List DeclLine} (h : ds.all pinLine = true) : declLines (printDeclText ds) = ds :=
  declLines_printDeclText (pin_printable h)

/-- A fold over lines none of which it reads leaves its start. -/
theorem foldl_unread {β : Type} {f : β → DeclLine → β} {q : DeclLine → Bool} {ds : List DeclLine}
    (hf : ∀ d, q d = true → ∀ o, f o d = o) (h : ds.all q = true) (o : β) : ds.foldl f o = o := by
  induction ds generalizing o with
  | nil => rfl
  | cons d ds ih =>
      obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
      rw [List.foldl_cons, hf d h1]
      exact ih h2 o

/-- The rows the lines `ds` select. -/
def rowsOfLines (ds : List DeclLine) : List Nat :=
  (ds.flatMap fun d => match d with
    | .row i => [i]
    | .constTime n => [32 * n + 6]
    | .isolated n => [32 * n + 1, 32 * n + 2, 14]
    | _ => []) ++ [29, 30]

theorem pin_rows {ds : List DeclLine} (h : ds.all pinLine = true) :
    rowsOfText (printDeclText ds) = rowsOfLines ds := by
  unfold rowsOfText
  rw [pin_declLines h]
  rfl

theorem pin_row {ds : List DeclLine} {k : Nat} (h : ds.all pinLine = true) (hk : (rowsOfLines ds).contains k = true) :
    k ∈ rowsOfText (printDeclText ds) := by
  rw [pin_rows h]
  exact List.contains_iff_mem.mp hk

theorem pin_no_row {ds : List DeclLine} {k : Nat} (h : ds.all pinLine = true)
    (hk : (rowsOfLines ds).contains k = false) : k ∉ rowsOfText (printDeclText ds) := by
  rw [pin_rows h]
  exact fun h1 => Bool.false_ne_true (hk.symm.trans (List.contains_iff_mem.mpr h1))

theorem pin_os {ds : List DeclLine} (h : ds.all pinLine = true) :
    osOfText (printDeclText ds) = ds.foldl (fun b d => match d with | .os n => n | _ => b) 0 := by
  unfold osOfText
  rw [pin_declLines h]
  rfl

theorem pin_devices {ds : List DeclLine} (h : ds.all pinLine = true) : devicesOfText (printDeclText ds) = [] := by
  unfold devicesOfText
  rw [pin_declLines h, List.filterMap_eq_nil_iff.mpr]
  · rfl
  · intro d hd
    have h1 := List.all_eq_true.mp h d hd
    cases d <;> first | rfl | cases h1

/-- A pin text names no channel through the clock frequency open. -/
theorem pin_frequency {ds : List DeclLine} (h : ds.all pinLine = true) : opensFrequency (printDeclText ds) = false := by
  unfold opensFrequency
  rw [pin_declLines h]
  refine List.any_eq_false.mpr fun d hd => ?_
  have h1 := List.all_eq_true.mp h d hd
  cases d <;> first | exact Bool.false_ne_true | cases h1

/-- Nor through the time of its operands. -/
theorem pin_openTiming {ds : List DeclLine} (h : ds.all pinLine = true) : opensTiming (printDeclText ds) = false := by
  unfold opensTiming
  rw [pin_declLines h]
  refine List.any_eq_false.mpr fun d hd => ?_
  have h1 := List.all_eq_true.mp h d hd
  cases d <;> first | exact Bool.false_ne_true | cases h1

theorem pin_timing {ds : List DeclLine} (h : ds.all pinLine = true) (hk : (rowsOfLines ds).contains 5 = true) :
    TimingStated (printDeclText ds) :=
  ⟨fun _ => pin_openTiming h, fun _ => pin_row h hk⟩

theorem pin_stated {ds : List DeclLine} (h : ds.all pinLine = true) (hk : (rowsOfLines ds).contains 37 = true) :
    FrequencyStated (printDeclText ds) :=
  ⟨fun _ => pin_frequency h, fun _ => pin_row h hk⟩

/-- The model that refuses every text and elaborates each to the code `f`. -/
def pinModel (f : Nat → Option Instr) : CodeModel where
  elaborate := fun _ => ⟨f, fun _ => 0⟩
  accepts := fun _ => false
  siteOf := fun _ _ => none
  srules := ⟨fun _ => [""], fun _ => []⟩

/-- The components of `ForcedRows` a pin text over code without keyed operations meets whatever rows it selects. -/
structure QuietText (M : CodeModel) (p : String) : Prop where
  session : ForcedSession20 M p
  random : ForcedRandom17 M p
  guess : ForcedGuess17 M p
  crypto : ¬ CryptoTrigger M p
  outside : ForcedOutside M p
  devices : ForcedDevices M p
  faults : (M.decl p).faults = none

theorem pin_code {f : Nat → Option Instr} {ds : List DeclLine} (h : ds.all pinLine = true) :
    ((pinModel f).code (printDeclText ds)).instr = f := by
  show (Gabbro.Core.LibAB.withDevices ((pinModel f).elaborate (printDeclText ds)) (deviceBaseOfText (printDeclText ds))
    (devicesOfText (printDeclText ds))).instr = f
  rw [pin_devices h]
  rfl

theorem pin_quiet {f : Nat → Option Instr} (hf : ∀ pc i, f pc = some i → ∃ r, i = .clock r) {ds : List DeclLine}
    (h : ds.all pinLine = true) : QuietText (pinModel f) (printDeclText ds) := by
  have hdl := pin_declLines h
  have hout : ∀ c, ((pinModel f).decl (printDeclText ds)).outside c = false := by
    intro c
    show (declLines (printDeclText ds)).any (fun d => match d with
        | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false) = false
    rw [hdl]
    refine List.any_eq_false.mpr fun d hd => ?_
    have h1 := List.all_eq_true.mp h d hd
    cases d <;> first | exact Bool.false_ne_true | cases h1
  refine ⟨?_, ?_, ?_, ?_, fun c hc => absurd ((hout c).symm.trans hc) Bool.false_ne_true, ?_, ?_⟩
  · rintro ⟨ch, q, side, ts, h1⟩
    have h2 : (declLines (printDeclText ds)).foldl (fun o d => match d with
      | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none = none := by
      rw [hdl]
      exact foldl_unread (q := pinLine) (fun d hd o => by cases d <;> first | rfl | cases hd) h none
    cases h2.symm.trans h1
  · rintro ⟨q, h1⟩
    refine absurd (?_ : (declLines (printDeclText ds)).foldl (fun o d => match d with
      | .random q' ws => if q' = q then ws else o | _ => o) [] = []) h1
    rw [hdl]
    exact foldl_unread (q := pinLine) (fun d hd o => by cases d <;> first | rfl | cases hd) h []
  · rintro ⟨q, a, b, k, h1⟩
    have h2 : (declLines (printDeclText ds)).foldl (fun o d => match d with
      | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none = none := by
      rw [hdl]
      exact foldl_unread (q := pinLine) (fun d hd o => by cases d <;> first | rfl | cases hd) h none
    cases h2.symm.trans h1
  · intro h1
    unfold CryptoTrigger at h1
    rw [pin_code h] at h1
    rcases h1 with ⟨pc, r, k, d, pu, h2⟩ | ⟨pc, k, n, pu, al, h2⟩ | ⟨pc, k, d, h2⟩ |
      ⟨pc, k, sz, lb, pu, ly, ex, h2⟩ | ⟨pc, k, st, sz, lb, pu, ly, ex, h2⟩ <;>
      (obtain ⟨r, h3⟩ := hf _ _ h2; cases h3)
  · rintro (h1 | ⟨c, hc⟩)
    · exact absurd (pin_devices h) h1
    · exact absurd ((hout c).symm.trans hc) Bool.false_ne_true
  · change (Decl.ofText (printDeclText ds)).faults = none
    unfold Decl.ofText
    dsimp only
    rw [hdl]
    exact foldl_unread (q := pinLine) (fun d hd o => by cases d <;> first | rfl | cases hd) h none

theorem no_code (pc : Nat) (i : Instr) (h : (fun _ => none : Nat → Option Instr) pc = some i) : ∃ r, i = .clock r := by
  cases h

/-- Without a clock instruction nothing forces row 28. -/
theorem pin_clock {ds : List DeclLine} (h : ds.all pinLine = true) :
    ForcedClock28 (pinModel fun _ => none) (printDeclText ds) := by
  rintro ⟨pc, r, h1⟩
  rw [pin_code h] at h1
  cases h1

/-- A pin line but for a budget. -/
def noBudget : DeclLine → Bool
  | .budget .. => false
  | d => pinLine d

/-- A pin line but for a durable region. -/
def noDurable : DeclLine → Bool
  | .durable .. => false
  | d => pinLine d

theorem pin_bounded {M : CodeModel} {ds : List DeclLine} (h : ds.all pinLine = true) (h' : ds.all noBudget = true) :
    ForcedBounded4 M (printDeclText ds) := by
  rintro (⟨c, n, h1⟩ | ⟨l, n, h1⟩)
  · have h2 : (declLines (printDeclText ds)).foldl (fun o d => match d with
      | .budget d' m => if d' = c then some m else o | _ => o) none = none := by
      rw [pin_declLines h]
      exact foldl_unread (q := noBudget) (fun d hd o => by cases d <;> first | rfl | cases hd) h' none
    cases h2.symm.trans h1
  · have h2 : (declLines (printDeclText ds)).foldl (fun o d => match d with
      | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none := by
      rw [pin_declLines h]
      exact foldl_unread (q := pinLine) (fun d hd o => by cases d <;> first | rfl | cases hd) h none
    cases h2.symm.trans h1

theorem pin_durable {M : CodeModel} {ds : List DeclLine} (h : ds.all pinLine = true) (h' : ds.all noDurable = true) :
    ForcedDurable M (printDeclText ds) := by
  intro h1
  refine absurd ?_ h1
  unfold durableOfText
  rw [pin_declLines h]
  exact foldl_unread (q := noDurable) (fun d hd o => by cases d <;> first | rfl | cases hd) h' none

/-- A pin text with question `0` at label `1` holds a secret. -/
theorem pin_secret {M : CodeModel} {ds : List DeclLine} (h : ds.all pinLine = true)
    (hl : ds.foldl (fun n d => match d with | .label q m => if q = 0 then m else n | _ => n) 0 = 1) :
    SecretTrigger M (printDeclText ds) := by
  refine Or.inl ⟨0, fun h1 => ?_⟩
  have h2 := (Nat.or_eq_zero_iff.mp h1).1
  rw [pin_declLines h] at h2
  exact Nat.one_ne_zero (hl.symm.trans h2)

/-- The blind text with `os 1` declared and row 31 missing. -/
def blindDsOs : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27, .row 37,
    .label 0 1, .os 1]

theorem blindDsOs_declLines : declLines (printDeclText blindDsOs) = blindDsOs := pin_declLines rfl

theorem blindDsOs_wellFormed : WellFormedText (printDeclText blindDsOs) :=
  printDeclText_wellFormed (List.cons_ne_nil _ _) rfl
    (nodup_of_apart (l := [(20, 0), (19, 0)]) rfl)

end Gabbro.Core.Goal
