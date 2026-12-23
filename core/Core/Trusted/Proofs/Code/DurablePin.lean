module

public import Core.Trusted.Proofs.Goal.RowPins

/- Satisfiability of the row-11 pin of `CodeModel.NonVacuous` minus `¬M.accepts`: a well-formed text that declares a
   durable region S can map and every row `GabbroGoal` forces but row 11. Refusal is the concrete model's business. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- Row 11's pin text: every forced row but it, and two durable words. -/
def pin11Ds : List DeclLine :=
  [.row 3, .row 5, .row 7, .row 12, .row 15, .row 18, .row 19, .row 24, .row 25, .row 26, .row 27,
    .label 0 1, .os 1, .row 31, .durable (2 ^ 29) 2]

theorem pin11Ds_mem : ∀ d ∈ pin11Ds, d = .row 3 ∨ d = .row 5 ∨ d = .row 7 ∨ d = .row 12 ∨
    d = .row 15 ∨ d = .row 18 ∨ d = .row 19 ∨ d = .row 24 ∨ d = .row 25 ∨ d = .row 26 ∨
    d = .row 27 ∨ d = .row 31 ∨ d = .label 0 1 ∨ d = .os 1 ∨ d = .budget 0 10 ∨ d = .durable (2 ^ 29) 2 := by
  intro d hd
  simp only [pin11Ds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat' (first | exact Or.inl rfl | apply Or.inr | exact rfl))

theorem pin11Ds_printable : ∀ d ∈ pin11Ds, DeclPrintable d := by
  intro d hd
  simp only [pin11Ds, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact True.intro

theorem pin11Ds_declLines : declLines (printDeclText pin11Ds) = pin11Ds :=
  declLines_printDeclText pin11Ds_printable

theorem pin11Ds_rows : rowsOfText (printDeclText pin11Ds) =
    [3, 5, 7, 12, 15, 18, 19, 24, 25, 26, 27, 31, 29, 30] := by
  unfold rowsOfText
  rw [pin11Ds_declLines]
  rfl

theorem pin11Ds_wellFormed : WellFormedText (printDeclText pin11Ds) :=
  printDeclText_wellFormed_durable (List.cons_ne_nil _ _) pin11Ds_mem (by
    show ([(20, 0), (19, 0), (21, 0)] : List (Nat × Nat)).Nodup
    refine List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr ⟨fun h => ?_, List.nodup_cons.mpr
      ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h <;> omega)

/-- The last component of `CodeModel.NonVacuousTail` minus `¬M.accepts`: a text with a durable region and every forced
    row but row 11 (`rowsOf` reads the rows of the text). -/
theorem row11Pin_erfuellbar : ∃ (M : CodeModel) (p : String),
    WellFormedText p ∧ durableOfText p ≠ none ∧ durableMappableS p ∧ 8 ∉ rowsOfText p ∧ 11 ∉ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧
    26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ 29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut11 M p := by
  have hd := pin11Ds_declLines
  obtain ⟨M, p, rfl, hwf, hall, hout, hforced⟩ := pin_of_wellFormed (ds := pin11Ds) (missing := 11)
    pin11Ds_wellFormed
    (fun ch => by
      show (declLines (printDeclText pin11Ds)).foldl (fun o d => match d with
        | .session ch' q side ts => if ch' = ch then some (q, side, ts) else o | _ => o) none = none
      rw [hd]; rfl)
    (fun q => by
      show (declLines (printDeclText pin11Ds)).foldl (fun o d => match d with
        | .random q' ws => if q' = q then ws else o | _ => o) [] = []
      rw [hd]; rfl)
    (fun q => by
      show (declLines (printDeclText pin11Ds)).foldl (fun o d => match d with
        | .guess q' p r k => if q' = q then some (p, r, k) else o | _ => o) none = none
      rw [hd]; rfl)
    (fun c => by
      show (declLines (printDeclText pin11Ds)).any (fun d => match d with
        | .outside c' _ => c' == c | .device _ c' _ => busSide c' == c | _ => false) = false
      rw [hd]; rfl)
    (by
      show ((declLines (printDeclText pin11Ds)).filterMap (fun d => match d with
          | .device dv c ps => some (dv, c, (paramsOf ps).normalize) | _ => none)).foldl
        (fun acc x => if acc.any (fun y => y.2.1 == x.2.1) then acc else acc ++ [x]) [] = []
      rw [hd]; rfl)
    (fun c => by
      show (declLines (printDeclText pin11Ds)).foldl (fun o d => match d with
        | .budget d' m => if d' = c then some m else o | _ => o) none = none
      rw [hd]; rfl)
    (fun l => by
      show (declLines (printDeclText pin11Ds)).foldl (fun o d => match d with
        | .holdLimit l' m => if l' = l then some m else o | _ => o) none = none
      rw [hd]; rfl)
    (by
      show (declLines (printDeclText pin11Ds)).foldl (fun b d => match d with
        | .os n => n | _ => b) 0 = 1
      rw [hd]; rfl)
    (by
      rw [pin11Ds_rows]
      intro k hk _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
      omega)
    (by
      rw [pin11Ds_rows]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega)
    (Or.inl rfl)
  have hm : ∀ k ∈ [7, 18, 19, 24, 25, 26, 27, 29, 31], k ∈ rowsOfText (printDeclText pin11Ds) := by
    rw [pin11Ds_rows]
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hm
  obtain ⟨h7, h18, h19, h24, h25, h26, h27, h29, h31⟩ := hm
  refine ⟨M, _, hwf, ?_, ?_, ?_, hout, h7, h18, h19, h24, h25, h26, h27, h29, h31, hforced⟩
  · unfold durableOfText
    rw [hd]
    exact Option.some_ne_none _
  · intro b n h
    rw [declsOf_printDeclText pin11Ds_printable] at h
    obtain ⟨d, h', h⟩ := List.mem_map.mp h
    cases h
    have h' := pin11Ds_mem _ h'
    simp only [reduceCtorEq, false_or, DeclLine.durable.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨by omega, by omega, by omega, by omega⟩
  · rw [pin11Ds_rows]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end Gabbro.Core.Goal
