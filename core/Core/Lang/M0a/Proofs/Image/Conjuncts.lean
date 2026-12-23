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
theorem Prog.Ok.small (hp : p.Ok) : max 1 p.lowBody.2 ≤ 2 ^ 28 ∧ p.code.tmp + p.code.depth ≤ 2 ^ 28 ∧
    p.code.chars ≤ textLimit ∧ p.lowBody.2 ≤ textLimit := by
  have h1 := (chars_core p.headLines p.code).1
  have h2 : p.code.chars ≤ textLimit := Nat.le_trans (chars_core p.headLines p.code).2 hp.short
  have h3 := p.regs_lines
  have h4 := p.slots_le.1
  have h5 := depth_chars p.code
  have h6 : textLimit + textLimit ≤ 2 ^ 28 := Nat.le_of_ble_eq_true rfl
  have h7 : 1 ≤ textLimit := Nat.le_of_ble_eq_true rfl
  generalize textLimit = N at h2 h6 h7 ⊢
  generalize 2 ^ 28 = Q at h6 ⊢
  exact ⟨by omega, by omega, h2, by omega⟩

/-- The whole image is the first instructions, the body, and the end of the program. -/
theorem fullImage_code (p : Prog) : p.code.fullImage = prologue p.code.slots ++
    (p.lowBody.1.image p.code.sizeReg (ownEnd p.code.slots) p.code.tmp (prologue p.code.slots).length ++
      stopI (ownEnd p.code.slots) ((prologue p.code.slots).length + (p.lowBody.1.image p.code.sizeReg
        (ownEnd p.code.slots) p.code.tmp (prologue p.code.slots).length).length)) := by
  have h : ∀ (size : Nat → Nat) m tmp l, p.code.image size m tmp l =
      p.lowBody.1.image size m tmp l ++ stopI m (l + (p.lowBody.1.image size m tmp l).length) := by
    intro size m tmp l
    rw [Prog.code, image_app]
    exact congrArg (_ ++ ·) (List.append_nil _)
  rw [KCode.fullImage, h]

theorem length_prologue (n : Nat) : (prologue n).length ≤ 18 := by
  rw [prologue]
  split <;> exact Nat.le_of_ble_eq_true rfl

theorem Prog.Ok.image_length (hp : p.Ok) : p.code.fullImage.length ≤ 2 ^ 32 := by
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
theorem Prog.Ok.image_sits (hp : p.Ok) : ∃ n, p.code.fullImage.length = n + 1 ∧ Sits p.code.fullImage 0 n := by
  obtain ⟨hR, hD, _, _⟩ := hp.small
  have hs : ∀ r, InReach (p.code.sizeReg r) := fun r =>
    Nat.lt_of_lt_of_le (sizeReg_lt (Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)) p.code_inside r) hR
  have hd : ∀ x ∈ p.lowBody.1.lines, x.depth ≤ p.code.depth := fun x hx =>
    (foldl_max _ 0).2 _ (List.mem_map_of_mem (by
      rw [Prog.code, app_lines]
      exact List.mem_append_left _ hx))
  have h := sits_image (m := ownEnd p.code.slots) hR hD hs p.lowBody.1 (prologue p.code.slots).length _
    (low_inside p.number p.body [] 0 nofun) hd (Nat.le_refl _)
  rw [fullImage_code]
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

theorem Prog.Ok.image_closed (hp : p.Ok) (d : S.SDecl) (c : S.OsContract) :
    S.codeClosed (srules.image p.text d c).code := by
  obtain ⟨n, hn, hs⟩ := hp.image_sits
  rw [image_code, code_text]
  exact closed_of_sits hn hs

theorem Prog.Ok.entries (hp : p.Ok) {c l : Nat} (h : (c, l) ∈ entriesOfText p.text) :
    c = 0 ∧ l = p.headLines.length := by
  obtain ⟨d, hd, hc⟩ := List.mem_filterMap.mp h
  have hs := hp.headed d hd
  cases d with
  | entry c' l' =>
    cases hc
    exact hs
  | _ => cases hc

theorem count_endLines : ∀ {ls : List (List Char)}, (∀ l ∈ ls, '\n' ∉ l) →
    ((endLines ls).filter (· == '\n')).length = ls.length
  | [], _ => rfl
  | l :: ls, h => by
    have h1 : l.filter (· == '\n') = [] := List.filter_eq_nil_iff.mpr fun c hc he =>
      h l List.mem_cons_self (beq_iff_eq.mp he ▸ hc)
    have h2 := count_endLines fun x hx => h x (List.mem_cons_of_mem l hx)
    rw [endLines] at h2
    simp only [endLines, List.flatMap_cons, List.filter_append, h1, List.nil_append, List.length_append, h2,
      List.length_cons]
    exact Nat.add_comm 1 _

/-- The forms of the text begin at line `0` and at the first line after the header, both at address `0`. -/
theorem formStarts_text (p : Prog) : S.formStarts srules.template 0 0 (srules.forms p.text) =
    [(0, 0), (p.headLines.length, 0)] := by
  obtain ⟨a, b, h1, h2, _, h4, _⟩ := forms_text p
  have h5 : (a.toList.filter (· == '\n')).length = p.headLines.length := by
    rw [h4, count_endLines ?_, List.length_map]
    exact fun l hl => no_newline (h := p.headLines) (k := .done) l (List.mem_append_left _ hl)
  rw [h1]
  simp only [S.formStarts, show srules.template = template from rfl, h2, h5, List.length_nil, Nat.zero_add]

/-- Context `0` begins at address `0` of the image, and no other address begins a context. -/
theorem Prog.Ok.ctxOf (hp : p.Ok) (a : Nat) :
    srules.ctxOf p.text (entriesOfText p.text) a = if a = 0 then some 0 else none := by
  rw [S.Rules.ctxOf, formStarts_text]
  split
  · rename_i c hc
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨h1, h2⟩ := hp.entries (List.mem_of_find?_eq_some he)
    have h3 := List.find?_some he
    have h4 : ([(0, 0), (p.headLines.length, 0)].find? fun f => f.1 == e.2).map Prod.snd = some 0 := by
      have h5 : ((0 : Nat) == p.headLines.length) = false := beq_false_of_ne fun h =>
        (show p.headLines ≠ [] from headerLines_ne) (List.length_eq_zero_iff.mp h.symm)
      simp only [List.find?, h2, h5, beq_self_eq_true, Option.map_some]
    rw [h4, beq_iff_eq, Option.some.injEq] at h3
    rw [if_pos h3.symm, h1]
  · rfl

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
  refine ⟨by rw [hr, code_text]; exact hp.image_length, ?_⟩
  rw [CodeModel.simage, hr]
  exact hp.image_closed _ _

/-- Every declared entry is usable, on A and in the image. -/
theorem image_entryBound (he : ∀ t, M.elaborate t = elaborateText t) : ∀ t, M.accepts t → M.EntryBound t := by
  intro t h
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  have hd := hp.headed
  have hh : p.headLines ≠ [] := headerLines_ne
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hd.devices, he]
    rfl
  have haddr : addrOfText p.text p.headLines.length = p.headLines.length := addrOfText_core hh _
  have hlen : headerLen p.text = p.headLines.length := headerLen_core hh _
  have hent : ∀ c, (M.code p.text).entry c = p.headLines.length := fun c => by rw [hcode]; exact hp.entry c
  have hat : (elaborateText p.text).instr p.headLines.length ≠ none := by
    rw [show p.text = coreText p.headLines p.code from rfl, instr_core hh, if_neg (Nat.lt_irrefl _), Nat.sub_self,
      List.getElem?_eq_getElem (by
        rw [length_instrs_code, show p.code.size = p.lowBody.1.size + 1 from size_whole p.lowBody.1]
        exact Nat.succ_pos _)]
    exact nofun
  have hlow : p.headLines.length < deviceBaseOfText p.text := by
    rw [hd.deviceBase]
    cases h : (elaborateText p.text).instr p.headLines.length with
    | none => exact absurd h hat
    | some i => exact (hp.placed h).1
  have hsame : ∀ {c₁ l₁ c₂ l₂ : Nat} {q : Prop}, (c₁, l₁) ∈ entriesOfText p.text → (c₂, l₂) ∈ entriesOfText p.text →
      c₁ ≠ c₂ → q := fun h1 h2 h => absurd ((hp.entries h1).1.trans (hp.entries h2).1.symm) h
  refine ⟨fun c l h _ => ?_, fun _ _ _ _ h1 h2 h => hsame h1 h2 h, fun c _ => (hent c).symm ▸ hlow, fun c _ _ => ?_,
    fun c _ => ?_, fun c l h => ?_, fun _ _ _ _ h1 h2 h => hsame h1 h2 h⟩
  · rw [(hp.entries h).2, haddr]
    exact ⟨hent c, hlow, hcode ▸ hat⟩
  · rw [hlen, haddr]
    exact hent c
  · rw [hent, hcode]
    exact hat
  · rw [(hp.entries h).2, hr, S.Rules.formStartLines, formStarts_text]
    exact List.mem_cons_of_mem _ List.mem_cons_self

end model

end Gabbro.Core.Lang.M0a
