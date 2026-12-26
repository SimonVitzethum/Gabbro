module

public import Core.Lang.M0a.Proofs.Decls.Single
public import Core.Lang.M0a.Proofs.Decls.Taken
public import Core.Lang.M0a.Proofs.Decls.Program
public import Core.Lang.M0a.Proofs.Image.Place
public import Core.Lang.M0a.Proofs.Image.Read
public import Core.Lang.M0a.Proofs.Image.Whole

/-
  The conjuncts of the goal that speak of the code of an image alone: the forms of every text make it up, the code
  of a program's text is the image of its tree, and is not longer than a multiple of the text.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core.Goal
open Gabbro.Core

variable {size : Nat → Nat} {m : Around} {tmp : Nat} {p : Prog}

theorem text_pos (l : KLine) : 0 < l.text.length := List.length_pos_iff.mpr fun he => by
  have := headerLine_text l
  rw [he] at this
  exact Bool.noConfusion this

theorem exprText_pos : ∀ e : KExpr, 0 < e.text.length
  | .lit n => List.length_pos_iff.mpr (decimal_ne_nil n)
  | .reg _ | .bin _ _ _ => Nat.succ_pos _

theorem length_opI (o : ArithOp) (z : Bool) : (opI o z).length ≤ 9 := by
  cases o <;> cases z <;> exact Nat.le_of_ble_eq_true rfl

/-- A multiple of a positive number is at least the factor. -/
theorem le_times (N : Nat) {x : Nat} (h : 0 < x) : N ≤ N * x := Nat.le_mul_of_pos_right N h

theorem length_evalI {N : Nat} (hN : 6 ≤ N) : ∀ (e : KExpr) (t : Nat), (e.evalI t).length ≤ N * e.text.length
  | .lit n, _ => Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 5) hN) (le_times N (exprText_pos (.lit n)))
  | .reg r, _ => Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 5) hN) (le_times N (exprText_pos (.reg r)))
  | .bin o a b, t => by
    have h1 := length_evalI hN a t
    have h2 := length_evalI hN b (t + 1)
    have h3 := length_opI o b.mayZero
    have h4 : (KExpr.bin o a b).text.length = a.text.length + b.text.length + 5 := by
      simp only [KExpr.text, List.length_append, List.length_cons, List.length_nil]
      omega
    have h5 : 15 ≤ N * (4 + 1) := Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.mul_le_mul_right (4 + 1) hN)
    rw [h4, KExpr.evalI, Nat.mul_add, Nat.mul_add]
    generalize N * (4 + 1) = q at h5 ⊢
    generalize N * a.text.length = x at h1 ⊢
    generalize N * b.text.length = y at h2 ⊢
    split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

theorem length_atom (a : Atom) (l : Nat) : (a.image size m l).length ≤ 28 := by
  cases a
  case more x h =>
    show (m.more x l).length ≤ 28
    unfold Around.more
    cases m.yard with
    | none => exact Nat.zero_le _
    | some y =>
      cases x with
      | allocL a s =>
        show (((y.cell a).map (placeI · s a l)).getD []).length ≤ 28
        cases y.cell a <;> exact Nat.le_of_ble_eq_true rfl
      | _ => exact Nat.le_of_ble_eq_true rfl
  case stop =>
    show (m.stop l).length ≤ 28
    unfold Around.stop
    cases m.yard <;> exact Nat.le_of_ble_eq_true rfl
  case load x a i =>
    show (loadBy x a i (m.cell a)).length ≤ 28
    cases m.cell a <;> exact Nat.le_of_ble_eq_true rfl
  case store a i v =>
    show (storeBy a i v (m.cell a)).length ≤ 28
    cases m.cell a <;> exact Nat.le_of_ble_eq_true rfl
  case free a =>
    show (freeBy a (size a) (m.cell a)).length ≤ 28
    cases m.cell a <;> exact Nat.le_of_ble_eq_true rfl
  all_goals exact Nat.le_of_ble_eq_true rfl

/-- The characters of the lines, without the line ends. -/
def KCode.chars (k : KCode) : Nat := (k.lines.map fun l => l.text.length).sum

theorem length_image {N : Nat} (hN : 28 ≤ N) : ∀ (k : KCode) (l : Nat),
    (k.image size m tmp l).length ≤ N * k.chars
  | .done, _ => Nat.zero_le _
  | .set r e k, l => by
    have h1 := length_evalI (Nat.le_trans (Nat.le_add_left 6 22) hN) e tmp
    have h2 := length_image hN k (l + (plain (e.evalI tmp ++ [putI r .rax])).length)
    have h3 : (KLine.set r e).text.length = ((regName r).length + 3) + e.text.length := by
      simp only [KLine.text, List.length_append, List.length_cons]
      omega
    have h4 : (plain (e.evalI tmp ++ [putI r .rax])).length = (e.evalI tmp).length + 1 := by
      rw [plain, List.length_map, List.length_append]
      rfl
    have h5 := le_times N (Nat.succ_pos ((regName r).length + 2))
    simp only [KCode.image, List.length_append, KCode.chars, KCode.lines, List.map_cons, List.sum_cons]
    rw [KCode.chars, h4] at h2
    rw [h3, h4, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_comm _ 1 ▸ Nat.add_le_add
      (Nat.le_trans (Nat.le_trans (Nat.le_add_left 1 27) hN) h5) h1) h2
  | .atom a k, l => by
    have h1 := length_atom (size := size) (m := m) a l
    have h2 := length_image hN k (l + (a.image size m l).length)
    have h3 := le_times N (text_pos (.atom a))
    simp only [KCode.image, List.length_append, KCode.chars, KCode.lines, List.map_cons, List.sum_cons]
    rw [KCode.chars] at h2
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.le_trans (Nat.le_trans h1 hN) h3) h2
  | .cond r t k, l => by
    have h1 := length_image hN t (l + 3)
    have h2 := length_image hN k (l + 3 + (t.image size m tmp (l + 3)).length)
    have h3 := le_times N (text_pos (.ifL r))
    rw [length_cond]
    simp only [KCode.chars, KCode.lines, List.cons_append, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, Nat.mul_add] at h1 h2 ⊢
    omega
  | .alt r t e k, l => by
    have h1 := length_image hN t (l + 3)
    have h5 := length_image hN e (l + 3 + (t.image size m tmp (l + 3)).length + 1)
    have h2 := length_image hN k (l + 3 + (t.image size m tmp (l + 3)).length + 1 +
      (e.image size m tmp (l + 3 + (t.image size m tmp (l + 3)).length + 1)).length)
    have h3 := le_times N (text_pos (.ifL r))
    rw [length_alt]
    simp only [KCode.chars, KCode.lines, List.cons_append, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, Nat.mul_add] at h1 h2 h5 ⊢
    omega
  | .loop r t k, l => by
    have h1 := length_image hN t (l + 3)
    have h2 := length_image hN k (l + 3 + (t.image size m tmp (l + 3)).length + 1)
    have h3 := le_times N (text_pos (.whileL r))
    rw [length_loop]
    simp only [KCode.chars, KCode.lines, List.cons_append, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, Nat.mul_add] at h1 h2 ⊢
    omega

theorem chars_joinLines : ∀ ls : List (List Char), (ls.map List.length).sum ≤ (joinLines ls).length
  | [] => Nat.le_refl _
  | l :: ls => by
    have h := chars_joinLines ls
    rw [List.map_cons, List.sum_cons, joinLines, List.length_append]
    refine Nat.add_le_add_left ?_ _
    cases ls with
    | nil => exact Nat.le_refl _
    | cons l' ls => exact Nat.le_succ_of_le h

/-- The lines have no more characters than the text, and there are no more lines than characters. -/
theorem chars_core (h : List HLine) (k : KCode) :
    k.lines.length ≤ k.chars ∧ k.chars ≤ (coreText h k).toList.length := by
  constructor
  · rw [KCode.chars]
    induction k.lines with
    | nil => exact Nat.le_refl _
    | cons l ls ih =>
      have := text_pos l
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  · refine Nat.le_trans ?_ (coreText_toList h k ▸ chars_joinLines _)
    rw [coreLines, List.map_append, List.sum_append, List.map_map, List.map_map]
    exact Nat.le_add_left _ _

theorem code_lines_ne (p : Prog) : p.code.lines ≠ [] := List.length_pos_iff.mp p.code_ending.lines_ne

/-- A text with a header has it in its first form. -/
theorem headed_text {h : List HLine} (hh : h ≠ []) {k : KCode} {t : String} (ht : t = coreText h k)
    (hk : k.lines ≠ []) :
    (splitText t).1.toList.isEmpty = false := by
  rw [ht, splitText_core hk, String.toList_ofList]
  cases h with
  | nil => exact absurd rfl hh
  | cons l h =>
    rw [List.map_cons, endLines]
    cases joinWords l.words <;> rfl

/-- The code of the text of a program is read back as its tree. -/
theorem readCode_text (hp : p.Accepted) : readCode (splitText p.text).2 = some p.code := by
  rw [hp.text_eq, splitText_core (code_lines_ne p)]
  exact readCode_lines (code_lines_ne p)

theorem reloc_zero (c : SCode) : c.map (fun q => (q.1.reloc 0, q.2)) = c := by
  refine (List.map_congr_left fun q _ => ?_).trans (List.map_id c)
  obtain ⟨i, o⟩ := q
  cases i <;> rfl

/-- The image of the text of a program is the image of its code tree. -/
theorem Prog.Accepted.code_text (hp : p.Accepted) : srules.code p.text = p.code.fullImage := by
  have h : template p.text = p.code.fullImage := by
    rw [template, readCode_text hp, Option.elim_some, headed_text (h := p.headLines) headLines_ne hp.text_eq
      (code_lines_ne p), KCode.alone_of hp.code_plain]
    rfl
  rw [S.Rules.code, srules_forms, formsOf_one hp.noEntry, S.layout, S.layout,
    List.append_nil, reloc_zero, srules_template, h]

/-- **The image of an accepted text is made by the rules alone.** Every code line has a rule, so the call that stands
    for a line without one is only in the code of a refused text. -/
theorem accepted_hasRules {t : String} (h : accepts t = true) :
    refusedLine (splitText t).2 = none ∧ ∃ k, readCode (splitText t).2 = some k ∧ srules.code t = k.fullImage := by
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  exact ⟨refused_none (readCode_text hp), p.code, readCode_text hp, hp.code_text⟩

theorem ownMemory_text (hp : p.Accepted) : ownMemory p.text =
    if p.code.slots = 0 then none else some (ownBase, (8 * p.code.slots + 4095) / 4096 * 4096) := by
  rw [ownMemory, formsOf_one hp.noEntry, List.headD_cons, readCode_text hp, Option.bind_some, KCode.room,
    KCode.words, hp.code_starts, hp.code_latchEnd, List.length_nil, Nat.zero_add, Nat.add_zero,
        List.length_singleton, Nat.sub_self, Nat.mul_zero, Nat.add_zero, pageBytes]

theorem lockMemory_text (hp : p.Accepted) : lockMemory p.text = [] := by
  rw [lockMemory, formsOf_one hp.noEntry, List.headD_cons, readCode_text hp, Option.elim_some, hp.code_latchEnd]
  rfl

/-- The forms make up every text. -/
theorem srules_splits (t : String) : srules.Splits t := splits template t

/-- The size registers are registers of the text. -/
theorem sizeReg_lt {k : KCode} {R : Nat} (hR : 0 < R) (h : k.Inside R) (a : Nat) : k.sizeReg a < R := by
  rw [KCode.sizeReg]
  cases hf : k.lines.findSome? _ with
  | none => exact hR
  | some w =>
    obtain ⟨x, hx, hw⟩ := List.exists_of_findSome?_eq_some hf
    split at hw
    · split at hw
      · cases hw
        refine h.regs w (List.mem_flatMap.mpr ⟨_, hx, ?_⟩)
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · cases hw
    · cases hw

theorem foldl_regs_le {R : Nat} : ∀ (l : List Nat) (a : Nat), a ≤ R → (∀ r ∈ l, r < R) →
    l.foldl (fun m r => max m (r + 1)) a ≤ R
  | [], _, h, _ => h
  | r :: l, a, h, hl => foldl_regs_le l _ (Nat.max_le.mpr ⟨h, hl r List.mem_cons_self⟩)
      fun x hx => hl x (List.mem_cons_of_mem r hx)

/-- The registers of the code of a program are those the memory limit counts. -/
theorem Prog.Lockless.code_inside (hl : p.Lockless) : p.code.Inside (max 1 p.lowBody.2) := by
  rw [p.code_split hl.locks, p.lowBody_main hl.locks]
  exact KCode.Inside.app (by exact ⟨nofun, trivial⟩) (low_inside p.number p.main hl.main [] 0 nofun)

/-- The words of private memory are at most those the memory limit counts for the registers and the expressions. -/
theorem Prog.Lockless.slots_le (hl : p.Lockless) :
    p.code.tmp ≤ p.lowBody.2 ∧ p.code.slots ≤ p.lowBody.2 + p.code.depth := by
  have h : p.code.regCount ≤ max 1 p.lowBody.2 := foldl_regs_le _ 0 (Nat.zero_le _) hl.code_inside.regs
  have h1 : p.code.tmp ≤ p.lowBody.2 := by
    rw [KCode.tmp, cellRegs]
    omega
  exact ⟨h1, Nat.add_le_add_right h1 _⟩

theorem Prog.regs_lines (hn : p.locks = []) : p.lowBody.2 ≤ p.code.lines.length := by
  have := low_lines p.number p.main [] 0
  rw [Nat.zero_add] at this
  rw [p.code_split hn, p.lowBody_main hn, app_lines, List.length_append]
  exact Nat.le_trans this (Nat.le_add_right _ _)

end Gabbro.Core.Lang.M0a
