module

public import Core.Lang.M0a.Proofs.Image.Cast.Layout
public import Core.Lang.M0a.Proofs.Image.Conjuncts
public import Core.Lang.M0a.Proofs.Decls.Pages
public import Core.Lang.M0a.Proofs.Image.Sim.Lines

/-
  How much a program of several contexts takes: the length of the code of context 0, which does not hang on what its
  lines know of the others (`main_length`), and the first word of the private memory of each context (`Prog.spread`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core
open Gabbro.Core.Lang.M0a.OnS (ownWord)

variable {size : Nat → Nat} {o : Option S.SOp} {tmp : Nat} {p : Prog}

theorem atom_yard (y y' : Yard) (a : Atom) (l : Nat) :
    (a.image size ⟨o, some y⟩ l).length = (a.image size ⟨o, some y'⟩ l).length := by
  cases a with
  | more x _ => cases x <;> rfl
  | _ => rfl

/-- The length of the code does not hang on what the lines know of the other contexts. -/
theorem image_yard (y y' : Yard) : ∀ (k : KCode) (l : Nat),
    (k.image size ⟨o, some y⟩ tmp l).length = (k.image size ⟨o, some y'⟩ tmp l).length
  | .done, _ => rfl
  | .set _ _ k, l => by simp only [KCode.image, List.length_append, image_yard y y' k]
  | .atom a k, l => by simp only [KCode.image, List.length_append, atom_yard y y' a, image_yard y y' k]
  | .cond _ t k, l => by simp only [KCode.image, List.length_append, testI, plain, List.length_map, List.length_cons,
      image_yard y y' t, image_yard y y' k]
  | .alt _ t e k, l => by simp only [KCode.image, List.length_append, testI, plain, List.length_map, List.length_cons,
      image_yard y y' t, image_yard y y' e, image_yard y y' k]
  | .loop _ b k, l => by simp only [KCode.image, List.length_append, testI, plain, List.length_map, List.length_cons,
      image_yard y y' b, image_yard y y' k]

theorem main_length (k : KCode) : (k.mainWith (k.yardAt 0)).length = k.mainImage.length := by
  rw [KCode.mainImage, KCode.mainWith, KCode.mainWith, List.length_append, List.length_append,
    image_yard (k.yardAt 0) k.yard]

theorem points_inside {N : Nat} : ∀ {a : KCode}, a.Points → a.Inside N
  | .done, _ => trivial
  | .atom (.more (.mark _) _) _, h | .atom (.more (.require _) _) _, h => ⟨nofun, points_inside h.2⟩

theorem chars_app (a b : KCode) : (a.app b).chars = a.chars + b.chars := by
  rw [KCode.chars, app_lines, List.map_append, List.sum_append]
  rfl

theorem length_le_sum : ∀ {l : List Nat}, (∀ n ∈ l, 0 < n) → l.length ≤ l.sum
  | [], _ => Nat.le_refl _
  | n :: l, h => by
    rw [List.length_cons, List.sum_cons, Nat.add_comm]
    exact Nat.add_le_add (h n List.mem_cons_self) (length_le_sum fun n hn => h n (List.mem_cons_of_mem _ hn))

/-- The first word of the private memory of the context at place `i` among those context 0 starts. -/
def Prog.spread (p : Prog) (i : Nat) : Nat := ownWord + pageBytes p.code.words / 8 + workerWords * i

theorem pageBytes_eq (n : Nat) : 8 * (pageBytes n / 8) = pageBytes n ∧ pageBytes n ≤ 8 * n + 4095 ∧
    n ≤ pageBytes n / 8 ∧ pageBytes n % 4096 = 0 := by
  rw [pageBytes]
  generalize hq : (8 * n + 4095) / 4096 = q
  have h1 : q * 4096 = 8 * (q * 512) := (Nat.mul_left_comm 8 q 512).symm
  have h2 : 8 * n ≤ q * 4096 := hq ▸ round_up (8 * n)
  refine ⟨?_, hq ▸ Nat.div_mul_le_self _ _, ?_, Nat.mul_mod_left _ _⟩
  · rw [h1, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
  · rw [h1, Nat.mul_div_cancel_left _ (Nat.succ_pos 7)]
    exact Nat.le_of_mul_le_mul_left (h1 ▸ h2) (Nat.succ_pos 7)

theorem Prog.spread_mono (p : Prog) {i j : Nat} (h : i < j) : p.spread i + workerWords ≤ p.spread j := by
  rw [Prog.spread, Prog.spread, Nat.add_assoc, ← Nat.mul_succ]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem Prog.spread_le (p : Prog) {i j : Nat} (h : i ≤ j) : p.spread i ≤ p.spread j :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

theorem Prog.words_spread (p : Prog) (i : Nat) : ownWord + p.code.words ≤ p.spread i :=
  Nat.le_trans (Nat.add_le_add_left (pageBytes_eq _).2.2.1 _) (Nat.le_add_right _ _)

theorem Prog.spread_bytes (p : Prog) (i : Nat) :
    8 * p.spread i = 8 * ownWord + (pageBytes p.code.words + 8 * workerWords * i) := by
  rw [Prog.spread, Nat.mul_add, Nat.mul_add, (pageBytes_eq _).1, Nat.mul_assoc, Nat.add_assoc]

theorem times_le_sum {α : Type} {f : α → Nat} {n : Nat} (h : ∀ x, n ≤ f x) : ∀ l : List α, n * l.length ≤ (l.map f).sum
  | [] => Nat.le_refl _
  | x :: l => by
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.add_comm]
    exact Nat.add_le_add (h x) (times_le_sum h l)

/-- A line of the header has more characters than its first word. -/
theorem header_chars (l : HLine) : 8 ≤ (joinWords l.words).length := by
  have h1 : "declare".toList.length = 7 := rfl
  rw [HLine.words, joinWords, List.length_append, h1]
  exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) 7

theorem Prog.crew_header (p : Prog) : 3 * p.crew.length ≤ p.headLines.length := by
  rw [p.headLines_eq, headerWith, List.length_append, crewLines_length, p.starts_length, Nat.mul_comm]
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left _ _)
  split
  · exact Nat.le_succ 3
  · exact Nat.le_refl 3

theorem layout_length {T : String → SCode} {w : Nat} : ∀ (fs : List String) (off : Nat), (∀ f ∈ fs, (T f).length = w) →
    (S.layout T off fs).length = w * fs.length
  | [], _, _ => rfl
  | f :: fs, off, h => by
    rw [S.layout, List.length_append, List.length_map, h f List.mem_cons_self,
      layout_length fs _ fun f hf => h f (List.mem_cons_of_mem _ hf), List.length_cons, Nat.mul_succ, Nat.add_comm]

variable (hp : p.Ok)

include hp

/-- The lines and the contexts of a program are no more than the characters its text may have. -/
theorem Prog.Ok.counted : p.code.lines.length + p.crew.length ≤ textLimit ∧ p.code.chars ≤ textLimit := by
  have h1 := chars_core p.headLines p.whole
  have h2 : (coreText p.headLines p.whole).toList.length ≤ textLimit := hp.short
  have h3 := length_le_sum p.crew_pos
  rw [List.length_map] at h3
  refine ⟨Nat.le_trans ?_ (Nat.le_trans h1.1 (Nat.le_trans h1.2 h2)), Nat.le_trans ?_ (Nat.le_trans h1.2 h2)⟩
  · rw [p.whole_length]
    exact Nat.add_le_add_left h3 _
  · rw [Prog.whole, chars_app]
    exact Nat.le_add_right _ _

theorem Prog.Ok.words_main (bare : p.locks = []) : p.code.slots ≤ 2 * textLimit ∧
    p.code.words = p.code.slots + p.crew.length := by
  obtain ⟨a, ⟨ha, -⟩, h⟩ := p.codeOf_none bare 0
  rw [p.codeOf_zero, p.bodyOf_zero] at h
  rw [Prog.linesOf, p.base_none bare, ← p.lowBody_main bare] at h
  have h1 : p.code.Inside (max 1 p.lowBody.2) := by
    rw [h]
    exact KCode.Inside.app (KCode.Inside.app (by exact ⟨nofun, trivial⟩)
      (p.lowBody_main bare ▸ low_inside p.number p.main (hp.lockless bare).main [] 0 nofun))
      (points_inside ha)
  have h2 : p.code.regCount ≤ max 1 p.lowBody.2 := foldl_regs_le _ 0 (Nat.zero_le _) h1.regs
  have h3 : p.lowBody.2 ≤ p.code.lines.length := by
    have h4 := low_lines p.number p.main [] 0
    rw [Nat.zero_add, ← p.lowBody_main bare] at h4
    rw [h, app_lines, app_lines, List.length_append, List.length_append]
    exact Nat.le_trans h4 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  obtain ⟨h5, h6⟩ := hp.counted
  have h7 := depth_chars p.code
  constructor
  · have h8 : p.code.tmp ≤ p.lowBody.2 := by
      rw [KCode.tmp, cellRegs]
      omega
    rw [KCode.slots, Nat.two_mul]
    exact Nat.add_le_add (h8.trans (h3.trans ((Nat.le_add_right _ _).trans h5))) (h7.trans h6)
  · rw [KCode.words, hp.fixed.1, List.length_map, List.length_range]

omit hp in
theorem three_parts {s c w b T : Nat} (h1 : s ≤ 2 * T) (h2 : w = s + c) (h3 : c ≤ T) (h4 : b ≤ 8 * w + 4095) :
    b ≤ 8 * (3 * T) + 4095 := by
  have h5 : w ≤ 3 * T := by
    rw [h2, Nat.succ_mul 2 T]
    exact Nat.add_le_add h1 h3
  exact h4.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 h5) _)

/-- Everything lies far below the end of the addresses. -/
theorem Prog.Ok.spread_top (bare : p.locks = []) :
    8 * ownWord + (pageBytes p.code.words + 8 * workerWords * p.crew.length) ≤ 2 ^ 41 := by
  obtain ⟨h1, h2⟩ := hp.words_main bare
  have h3 := (pageBytes_eq p.code.words).2.1
  have h4 := Nat.le_trans (Nat.le_add_left _ _) hp.counted.1
  have h5 := Nat.mul_le_mul_left (8 * workerWords) h4
  have h6 : 8 * ownWord + (8 * (3 * textLimit) + 4095 + 8 * workerWords * textLimit) ≤ 2 ^ 41 := by
    rw [ownWord, workerWords, textLimit]
    exact Nat.le_of_ble_eq_true rfl
  have h7 : pageBytes p.code.words ≤ 8 * (3 * textLimit) + 4095  := three_parts h1 h2 h4 h3
  exact (Nat.add_le_add_left (Nat.add_le_add h7 h5) (8 * ownWord)).trans h6

/-- The code of context 0 begins the text, and the code of each other one is near. -/
theorem Prog.Ok.entry_short {i : Nat} (hi : i < p.crew.length) : p.code.mainImage.length + workerRoom * i < 2 ^ 64 := by
  have h1 := length_prologue p.code.words
  have h2 := length_image (size := p.code.sizeReg) (m := ⟨(ownEnd p.code.words).mark, some p.code.yard⟩)
    (tmp := p.code.tmp) (Nat.le_refl 28) p.code (prologue p.code.words).length
  have h3 := Nat.mul_le_mul_left 28 hp.counted.2
  have h4 := Nat.mul_le_mul_left workerRoom (Nat.le_trans (Nat.le_of_lt hi)
    (Nat.le_trans (Nat.le_add_left _ _) hp.counted.1))
  have h5 : 18 + 28 * textLimit + workerRoom * textLimit < 2 ^ 64 := by
    rw [workerRoom, textLimit]
    exact Nat.le_of_ble_eq_true rfl
  rw [KCode.mainImage, KCode.mainWith, List.length_append]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add h1 (Nat.le_trans h2 h3)) h4) h5

/-- **The code of all contexts together keeps the limit of the image**, though the code of each started one is filled
    up:
    the header names each of them in three lines at least. -/
theorem Prog.Ok.code_length (hc : p.crew ≠ []) : (srules.code p.text).length ≤ 2 ^ 32 := by
  obtain ⟨f, gs, h1, h2, -, h3, h4⟩ := hp.forms_crew hc
  have h5 := length_prologue p.code.words
  have h6 := length_image (size := p.code.sizeReg) (m := ⟨(ownEnd p.code.words).mark, some p.code.yard⟩)
    (tmp := p.code.tmp) (Nat.le_refl 28) p.code (prologue p.code.words).length
  have h7 : 24 * p.crew.length + p.code.chars ≤ textLimit := by
    refine Nat.le_trans ?_ (Nat.le_trans (chars_joinLines _) (coreText_toList _ _ ▸ hp.short))
    rw [coreLines, List.map_append, List.sum_append, List.map_map, List.map_map]
    refine Nat.add_le_add (Nat.le_trans ?_ (times_le_sum header_chars p.headLines)) ?_
    · rw [show 24 * p.crew.length = 8 * (3 * p.crew.length) from Nat.mul_assoc 8 3 _]
      exact Nat.mul_le_mul_left 8 p.crew_header
    · show _ ≤ p.whole.chars
      rw [Prog.whole, chars_app]
      exact Nat.le_add_right _ _
  have h8 : p.code.mainImage.length + workerRoom * p.crew.length ≤ 18 + 171 * textLimit := by
    refine Nat.le_trans ?_ (Nat.add_le_add_left (Nat.mul_le_mul_left 171 h7) 18)
    rw [KCode.mainImage, KCode.mainWith, List.length_append, Nat.mul_add, ← Nat.mul_assoc,
      Nat.add_comm (171 * 24 * _), ← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add h5 (h6.trans (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))))
      (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))
  rw [S.Rules.code, srules_forms, h1, S.layout, List.length_append, List.length_map, srules_template, h2,
    layout_length gs _ (forms_uniform hp h3 h4), h3]
  refine h8.trans ?_
  rw [textLimit]
  exact Nat.le_of_ble_eq_true rfl

end Gabbro.Core.Lang.M0a
