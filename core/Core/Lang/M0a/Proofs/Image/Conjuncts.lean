module

public import Core.Lang.M0a.Proofs.Decls.Image
public import Core.Lang.M0a.Proofs.Flow.Tree
public import Core.Lang.M0a.Proofs.Image.Program
public import Core.Trusted.Goal.LegsS

/-
  The conjuncts of the goal about the forms and the code of the images of accepted texts, for every model with the
  checker, the elaboration and the rules of this stage.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref
open Gabbro.Core.Goal
open Gabbro.Core

variable {p : Prog}

theorem depth_expr : ∀ e : KExpr, e.depth ≤ e.text.length
  | .lit _ | .reg _ => Nat.zero_le _
  | .bin o a b => by
    have h1 := depth_expr a
    have h2 := depth_expr b
    simp only [KExpr.depth, KExpr.text, List.length_append, List.length_cons, List.length_nil]
    omega

theorem depth_line (l : KLine) : l.depth ≤ l.text.length := by
  cases l with
  | set r e =>
    refine Nat.le_trans (depth_expr e) ?_
    simp only [KLine.text, List.length_append, List.length_cons]
    omega
  | _ => exact Nat.zero_le _

theorem foldl_max_le {b : Nat} : ∀ (l : List Nat) (a : Nat), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], _, h, _ => h
  | x :: l, a, h, hl => foldl_max_le l _ (Nat.max_le.mpr ⟨h, hl x List.mem_cons_self⟩)
      fun y hy => hl y (List.mem_cons_of_mem x hy)

theorem le_sum {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | y :: l, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (le_sum h) (Nat.le_add_left _ _)

theorem depth_chars (k : KCode) : k.depth ≤ k.chars := by
  refine foldl_max_le _ 0 (Nat.zero_le _) fun x hx => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
  exact Nat.le_trans (depth_line l) (le_sum (List.mem_map_of_mem hl))

/-- The sizes of the image: its registers and slots have numbers a displacement can hold. -/
theorem Prog.Accepted.small (hp : p.Accepted) : max 1 p.lowBody.2 ≤ 2 ^ 28 ∧ p.code.tmp + p.code.depth ≤ 2 ^ 28 ∧
    p.code.chars ≤ textLimit ∧ p.lowBody.2 ≤ textLimit := by
  have h1 := (chars_core p.headLines p.code).1
  have h2 : p.code.chars ≤ textLimit := Nat.le_trans (chars_core p.headLines p.code).2 (hp.text_eq ▸ hp.short)
  have h3 := p.regs_lines hp.no_locks
  have h4 := hp.lockless.slots_le.1
  have h5 := depth_chars p.code
  have h6 : textLimit + textLimit ≤ 2 ^ 28 := Nat.le_of_ble_eq_true rfl
  have h7 : 1 ≤ textLimit := Nat.le_of_ble_eq_true rfl
  generalize textLimit = N at h2 h6 h7 ⊢
  generalize 2 ^ 28 = Q at h6 ⊢
  exact ⟨by omega, by omega, h2, by omega⟩

/-- The whole image is the first instructions, the body, and the end of the program. -/
theorem fullImage_code (hn : p.locks = []) : p.code.fullImage = prologue p.code.slots ++
    (p.lowBody.1.image p.code.sizeReg (ownEnd p.code.slots) p.code.tmp (prologue p.code.slots).length ++
      stopI (ownEnd p.code.slots).mark ((prologue p.code.slots).length + (p.lowBody.1.image p.code.sizeReg
        (ownEnd p.code.slots) p.code.tmp (prologue p.code.slots).length).length)) := by
  have h : ∀ (size : Nat → Nat) o tmp l, p.code.image size ⟨o, none⟩ tmp l =
      p.lowBody.1.image size ⟨o, none⟩ tmp l ++ stopI o (l + (p.lowBody.1.image size ⟨o, none⟩ tmp l).length) := by
    intro size o tmp l
    rw [p.code_split hn, image_app]
    exact congrArg (_ ++ ·) (List.append_nil _)
  exact congrArg (_ ++ ·) (h _ _ _ _)

theorem length_prologue (n : Nat) : (prologue n).length ≤ 18 := by
  rw [prologue, prologueAt]
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem Prog.Accepted.image_length (hp : p.Accepted) : p.code.fullImage.length ≤ 2 ^ 32 := by
  have h1 := length_prologue p.code.slots
  have h2 := length_image (size := p.code.sizeReg) (m := ownEnd p.code.slots) (tmp := p.code.tmp)
    (Nat.le_refl 28) p.code (prologue p.code.slots).length
  have h3 := Nat.mul_le_mul_left 28 hp.small.2.2.1
  have h4 : 18 + 28 * textLimit ≤ 2 ^ 32 := Nat.le_of_ble_eq_true rfl
  rw [KCode.fullImage, List.length_append]
  exact Nat.le_trans (Nat.add_le_add h1 (Nat.le_trans h2 h3)) h4

theorem length_stopI (o : Option S.SOp) (l : Nat) : (stopI o l).length = 6 := rfl

/-- Three pieces, the last of which ends in a jump to itself. -/
theorem sits_three {a b : SCode} {o : Option S.SOp} (ha : Sits a 0 a.length)
    (hb : Sits b a.length (a.length + b.length)) :
    Sits (a ++ (b ++ stopI o (a.length + b.length))) 0 (a.length + b.length + 5) := by
  refine Sits.append (fun i x hx => ⟨(ha i x hx).1, fun t ht => ?_⟩) ?_
  · exact Nat.le_trans ((ha i x hx).2 t ht) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  · rw [Nat.zero_add]
    exact Sits.append (fun i x hx => ⟨(hb i x hx).1, fun t ht => Nat.le_trans ((hb i x hx).2 t ht)
      (Nat.le_add_right _ _)⟩) sits_stop

/-- The image of the text of a program in order: every instruction goes on inside it. -/
theorem Prog.Accepted.image_sits (hp : p.Accepted) : ∃ n, p.code.fullImage.length = n + 1 ∧ Sits p.code.fullImage 0 n
    := by
  obtain ⟨hR, hD, _, _⟩ := hp.small
  have hs : ∀ r, InReach (p.code.sizeReg r) := fun r =>
    Nat.lt_of_lt_of_le (sizeReg_lt (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _))
      hp.lockless.code_inside r) hR
  have hd : ∀ x ∈ p.lowBody.1.lines, x.depth ≤ p.code.depth := fun x hx =>
    (foldl_max _ 0).2 _ (List.mem_map_of_mem (by
      rw [p.code_split hp.no_locks, app_lines]
      exact List.mem_append_left _ hx))
  have h := sits_image (m := ownEnd p.code.slots) hR hD hs p.lowBody.1 (prologue p.code.slots).length _
    (p.lowBody_main hp.no_locks ▸ low_inside p.number p.main hp.lockless.main [] 0 nofun) hd (Nat.le_refl _) fun a _ =>
      Around.alone rfl a
  rw [fullImage_code hp.no_locks]
  refine ⟨_, ?_, sits_three (sits_prologue _) h⟩
  rw [List.length_append, List.length_append, length_stopI, ← Nat.add_assoc]

/-- A list of instructions that go on inside it is closed code. -/
theorem closed_of_sits {l : SCode} {n : Nat} (hn : l.length = n + 1) (hs : Sits l 0 n) :
    S.codeClosed fun a => (l[a]?).map Prod.fst := by
  intro pc i hi
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨h1, h2⟩ := hs pc x hx
  refine ⟨h1, fun t ht => ?_⟩
  have ht' : t < l.length := by
    rw [hn]
    exact Nat.lt_succ_of_le (h2 t (by rw [Nat.zero_add]; exact ht))
  have h3 := List.getElem?_eq_getElem ht'
  refine ⟨l[t].1, ?_, (hs t _ h3).1⟩
  show (l[t]?).map Prod.fst = _
  rw [h3, Option.map_some]

theorem image_code (R : S.Rules) (t : String) (d : S.SDecl) (c : S.OsContract) :
    (R.image t d c).code = fun a => ((R.code t)[a]?).map Prod.fst := rfl

theorem Prog.Accepted.image_closed (hp : p.Accepted) (d : S.SDecl) (c : S.OsContract) :
    S.codeClosed (srules.image p.text d c).code := by
  obtain ⟨n, hn, hs⟩ := hp.image_sits
  rw [image_code, hp.code_text]
  exact closed_of_sits hn hs

/-- The one form of the text begins at line `0` and address `0`. -/
theorem Prog.Accepted.formStarts (hp : p.Accepted) :
    S.formStarts srules.template 0 0 (srules.forms p.text) = [(0, 0)] := by
  rw [srules_forms, formsOf_one hp.noEntry]
  rfl

/-- Context `0` begins at address `0` of the image, and no other address begins a context. -/
theorem Prog.Accepted.ctxOf (hp : p.Accepted) (a : Nat × Nat) :
    srules.ctxOf p.text (familiesOfText p.text) a = if a.1 = 0 then some 0 else none := by
  rw [S.Rules.ctxOf, hp.formStarts, List.map_eq_nil_iff.mp hp.noEntry]
  rfl

section model

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules)

include hr

/-- The forms make up every text. -/
theorem image_splits : ∀ t, M.srules.Splits t := fun t => hr ▸ srules_splits t

include ha

/-- The conjuncts of the goal about the code of the images of accepted texts. -/
theorem image_conjuncts : ∀ t, M.accepts t → (M.srules.code t).length ≤ 2 ^ 32 ∧ S.codeClosed (M.simage t).code := by
  intro t h
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  refine ⟨by rw [hr, hp.code_text]; exact hp.image_length, ?_⟩
  rw [CodeModel.simage, hr]
  exact hp.image_closed _ _

end model

end Gabbro.Core.Lang.M0a
