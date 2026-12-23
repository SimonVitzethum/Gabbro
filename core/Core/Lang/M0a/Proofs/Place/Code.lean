module

public import Core.Lang.M0a.Proofs.Place.Placed

/-
  The code of a core text is the code of its tree, after one empty address for each line of the header.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem length_instrs_code (ρ : Nat → Reg) (t : Reg) (k : KCode) : ∀ j a, (k.instrs ρ t j a).length = k.size := by
  induction k with
  | done => exact fun _ _ => rfl
  | set r e k ih => intro j a; rw [KCode.instrs, List.length_append, List.length_map, length_instrs, ih, KCode.size]
  | atom s k ih => intro j a; rw [KCode.instrs, List.length_cons, ih, KCode.size]
  | cond r t k iht ihk | loop r t k iht ihk =>
    intro j a
    rw [KCode.instrs, List.length_append, List.length_cons, List.length_cons, List.length_cons, iht, ihk, KCode.size]
    omega
  | alt r t e k iht ihe ihk =>
    intro j a
    rw [KCode.instrs, List.length_append, List.length_append, List.length_cons, List.length_cons, List.length_cons,
      List.length_cons, iht, ihe, ihk, KCode.size]
    omega

theorem sum_bad (text : String) (h : List HLine) :
    ((h.map fun _ => LineForm.bad).map (sizeIn text)).sum = h.length := by
  induction h with
  | nil => rfl
  | cons l h ih => rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons]; exact Nat.add_comm _ _

/-- What the elaboration places for a core text: nothing for the header, then the instructions of the tree. -/
theorem placed_core {h : List HLine} (hh : h ≠ []) (k : KCode) :
    placed (coreText h k) = h.map (fun _ => (none, none)) ++
      (k.instrs (wordReg (coreText h k)) (tempBase (coreText h k)) h.length h.length).map placedOf := by
  generalize ht : coreText h k = text
  have hf : lineForms text = h.map (fun _ => LineForm.bad) ++ (k.forms ++ []) := by
    rw [← ht, lineForms_core hh, List.append_nil]
    rfl
  have hk := placed_forms text k _ _ _ hf
  rw [List.length_map, sum_bad] at hk
  have : ∀ (h h' : List HLine), lineForms text = h'.map (fun _ => LineForm.bad) ++ (h.map (fun _ => .bad) ++ k.forms) →
      gather (placeAt text (lineForms text)) h'.length h.length = h.map fun _ => (none, none) := by
    intro h
    induction h with
    | nil => exact fun _ _ => rfl
    | cons l h ih =>
      intro h' hf
      rw [List.length_cons, gather, placeAt_mid text (n := h'.length) hf (List.length_map _).symm]
      have := ih (h' ++ [l]) (by rw [hf, List.map_append, List.append_assoc]; rfl)
      rw [List.length_append] at this
      rw [show h'.length + 1 = h'.length + [l].length from rfl, this]
      rfl
  have hg := this h [] (by rw [hf, List.append_nil, List.map_nil, List.nil_append])
  rw [List.length_nil] at hg
  have hl : (lineForms text).length = h.length + k.len := by
    rw [hf, List.append_nil, List.length_append, List.length_map, length_forms]
  rw [placed_eq, hl, gather_add, hg, Nat.zero_add, hk]

theorem elaborateText_instr (text : String) (a : Nat) :
    (elaborateText text).instr a = ((placed text)[a]?).bind Prod.fst := rfl

/-- The instruction of a core text at address `a`. -/
theorem instr_core {h : List HLine} (hh : h ≠ []) (k : KCode) (a : Nat) :
    (elaborateText (coreText h k)).instr a = if a < h.length then none else
      ((k.instrs (wordReg (coreText h k)) (tempBase (coreText h k)) h.length h.length)[a - h.length]?).map Prod.fst := by
  rw [elaborateText_instr, placed_core hh]
  split
  · rename_i hl
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hl), List.getElem?_map]
    cases h[a]? <;> rfl
  · rename_i hl
    rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, List.getElem?_map]
    cases (k.instrs _ _ _ _)[a - h.length]? <;> rfl

/-- The line of the statement at address `a` of a core text. -/
theorem lineOfAddr_core {h : List HLine} (hh : h ≠ []) (k : KCode) (a : Nat) :
    lineOfAddr (coreText h k) a = if a < h.length then none else
      ((k.instrs (wordReg (coreText h k)) (tempBase (coreText h k)) h.length h.length)[a - h.length]?).bind
        Prod.snd := by
  rw [lineOfAddr, placed_core hh]
  split
  · rename_i hl
    rw [List.getElem?_append_left (by rw [List.length_map]; exact hl), List.getElem?_map]
    cases h[a]? <;> rfl
  · rename_i hl
    rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, List.getElem?_map]
    cases (k.instrs _ _ _ _)[a - h.length]? <;> rfl

theorem addrOfText_core {h : List HLine} (hh : h ≠ []) (k : KCode) : addrOfText (coreText h k) h.length = h.length := by
  have hf : lineForms (coreText h k) = h.map (fun _ => LineForm.bad) ++ k.forms := lineForms_core hh k
  exact (addrIn_at (coreText h k) hf (List.length_map _).symm).trans (sum_bad _ h)

end Gabbro.Core.Lang.M0a
