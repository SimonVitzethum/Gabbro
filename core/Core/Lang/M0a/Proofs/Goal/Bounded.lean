module

public import Core.Lang.M0a.Proofs.Front.Words
public import Core.Lang.M0a.Proofs.Decls.Image

/-
  Every immediate and every register of the code of an accepted text is a word.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

theorem splitCharsAll_length (sep : Char → Bool) : ∀ cs, (splitCharsAll sep cs).length ≤ cs.length + 1
  | [] => Nat.le_refl _
  | c :: cs => by
    have ih := splitCharsAll_length sep cs
    rw [show splitCharsAll sep (c :: cs) = if sep c then [] :: splitCharsAll sep cs else
      match splitCharsAll sep cs with
      | [] => [[c]]
      | w :: ws => (c :: w) :: ws from rfl, List.length_cons]
    split
    · rw [List.length_cons]
      omega
    · split
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · rename_i h
        rw [h, List.length_cons] at ih
        rw [List.length_cons]
        omega

theorem pieces_length (cs : List Char) : (pieces cs).length ≤ cs.length + 1 :=
  (List.length_filter_le _ _).trans (splitCharsAll_length _ cs)

theorem pieces_lines : ∀ ls : List KLine, (ls.flatMap fun l => pieces l.text).length ≤
    ((ls.map KLine.text).map List.length).sum + ls.length
  | [] => Nat.le_refl _
  | l :: ls => by
    have h1 := pieces_length l.text
    have h2 := pieces_lines ls
    rw [List.flatMap_cons, List.length_append, List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem atom_nums (a : Atom) : lineRegNums (KLine.atom a).form = [] := by
  cases a with
  | more x _ => cases x <;> rfl
  | _ => rfl

/-- No register of a core text is written as a number. -/
theorem maxRegNum_core {h : List HLine} (hh : h ≠ []) (k : KCode) : maxRegNum (coreText h k) = 0 := by
  have : (lineForms (coreText h k)).flatMap lineRegNums = [] := by
    rw [lineForms_core hh, List.flatMap_eq_nil_iff]
    intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
      rfl
    · obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
      cases l with
      | atom a => exact atom_nums a
      | _ => rfl
  rw [maxRegNum, this]
  rfl

/-- A core text has at most two registers for each of its characters. -/
theorem namedRegs_length {h : List HLine} (hh : h ≠ []) (k : KCode) :
    (namedRegs (coreText h k)).length ≤ 1 + ((coreText h k).toList.length + (coreText h k).toList.length) := by
  have h1 := length_foldl_addNew (k.lines.flatMap fun l => pieces l.text) []
  have h2 := pieces_lines k.lines
  have h3 := coreText_length h k
  have h4 := joinLines_sum (coreLines h k)
  rw [← coreText_toList, coreLines, List.map_append, List.sum_append] at h4
  rw [List.length_nil] at h1
  rw [namedRegs, List.length_append, List.length_map, List.length_range, maxRegNum_core hh, regNames_core hh]
  omega

theorem expr_bounded {ρ : Nat → Reg} (hρ : ∀ r, ρ r < 2 ^ 64) (e : KExpr) : e.Words → ∀ d t : Nat, d < 2 ^ 64 →
    t + (e.size + e.size) < 2 ^ 64 → ∀ i ∈ e.instrs ρ d t, i.Bounded := by
  induction e with
  | lit n => intro h d t hd _ i hi; rw [List.mem_singleton.mp hi]; exact ⟨hd, h⟩
  | reg r => intro h d t hd _ i hi; rw [List.mem_singleton.mp hi]; exact ⟨hd, hρ r, hρ r⟩
  | bin o a b iha ihb =>
    intro h d t hd ht i hi
    rw [KExpr.size] at ht
    have h0 : t < 2 ^ 64 := by omega
    have h1 : t + 1 < 2 ^ 64 := by omega
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact iha h.1 _ _ h0 (by omega) i hi
      · exact ihb h.2 _ _ h1 (by omega) i hi
    · rw [List.mem_singleton.mp hi]
      exact ⟨hd, h0, h1⟩

theorem atom_bounded {ρ : Nat → Reg} (hρ : ∀ r, ρ r < 2 ^ 64) {a : Atom} (h : a.Words) : (a.instr ρ).Bounded := by
  have h0 : 0 < 2 ^ 64 := lit_zero
  have h1 : 1 < 2 ^ 64 := lit_one
  cases a with
  | more x on =>
    cases x with
    | spawn => exact ⟨hρ _, hρ _, h⟩
    | join | preempt | protect | revoke | quarantine | persist | erase | clock => exact hρ _
    | lock | unlock | switchDomain | mark | require => exact h
    | fence | flushTiming => exact trivial
    | loadO => exact ⟨hρ _, hρ _, hρ _, h0, h1, nofun⟩
    | storeO => exact ⟨hρ _, hρ _, hρ _, h0, ⟨h1, nofun⟩, nofun⟩
    | swap => exact ⟨hρ _, hρ _, hρ _, hρ _, h0, ⟨h1, nofun⟩, fun _ h => by cases h⟩
    | grant => exact ⟨hρ _, hρ _, nofun⟩
    | grantBy => exact ⟨hρ _, hρ _, fun _ e => by cases e; exact hρ _⟩
    | share | pick | wrap => exact ⟨hρ _, hρ _⟩
    | allocP => exact ⟨hρ _, hρ _, hρ _, h.1, h.2⟩
    | allocL =>
        exact ⟨hρ _, hρ _, hρ _, h.1, Nat.le_succ_of_le h.2.1, h.2.2, fun _ _ _ hl => by cases hl; exact ⟨h0, h1⟩⟩
    | sendL | sendR => exact ⟨hρ _, hρ _, h.1, h.2, nofun⟩
    | sendBy => exact ⟨hρ _, hρ _, h.1, h.2, fun _ e => by cases e; exact hρ _⟩
    | ctEq | hash => exact ⟨hρ _, hρ _, hρ _⟩
    | mac => exact ⟨hρ _, hρ _, hρ _, h⟩
    | «seal» => exact ⟨hρ _, h, fun _ e => by cases e; exact hρ _, nofun⟩
  | load => exact ⟨hρ _, hρ _, hρ _, h0, h1, nofun⟩
  | store => exact ⟨hρ _, hρ _, hρ _, h0, ⟨h1, nofun⟩, nofun⟩
  | allocS => exact ⟨hρ _, hρ _, hρ _, h0, Nat.zero_le _, h0, fun _ _ _ hl => by cases hl; exact ⟨h0, h1⟩⟩
  | send => exact ⟨hρ _, hρ _, h0, h, nofun⟩
  | take | present | payload => exact ⟨hρ _, hρ _⟩
  | free | ask | assert => exact hρ _
  | stop => exact trivial

theorem code_bounded {ρ : Nat → Reg} (hρ : ∀ r, ρ r < 2 ^ 64) {t : Nat} (k : KCode) : k.Words →
    t + (k.size + k.size) < 2 ^ 64 → ∀ j a, ∀ x ∈ k.instrs ρ t j a, x.1.Bounded := by
  induction k with
  | done => intro _ _ j a x hx; cases hx
  | set r e k ih =>
    intro h ht j a x hx
    rw [KCode.size] at ht
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact expr_bounded hρ e h.1 _ _ (hρ r) (by omega) i hi
    · exact ih h.2 (by omega) _ _ x hx
  | atom s k ih =>
    intro h ht j a x hx
    rw [KCode.size] at ht
    rcases List.mem_cons.mp hx with rfl | hx
    · exact atom_bounded hρ h.1
    · exact ih h.2 (by omega) _ _ x hx
  | cond r b k ihb ihk | loop r b k ihb ihk =>
    intro h ht j a x hx
    rw [KCode.size] at ht
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hρ r
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihb h.1 (by omega) _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk h.2 (by omega) _ _ x hx
  | alt r b e k ihb ihe ihk =>
    intro h ht j a x hx
    rw [KCode.size] at ht
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hρ r
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact trivial
          · exact ihb h.1 (by omega) _ _ x hx
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact trivial
        · exact ihe h.2.1 (by omega) _ _ x hx
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact trivial
      · exact ihk h.2.2 (by omega) _ _ x hx

theorem wordReg_le (text : String) (r : Nat) : wordReg text r ≤ (namedRegs text).length := List.findIdx_le_length

theorem Prog.Ok.bounded {p : Prog} (hp : p.Ok) : (elaborateText p.text).Bounded := by
  have hh : p.headLines ≠ [] := headLines_ne
  intro pc i h
  have h1 := namedRegs_length hh p.whole
  have h2 := size_lines p.whole
  have h3 := joinLines_sum (coreLines p.headLines p.whole)
  rw [← coreText_toList, coreLines, List.map_append, List.sum_append] at h3
  have h4 := hp.short
  rw [show p.text = coreText p.headLines p.whole from rfl] at h h4
  have h5 : textLimit = 2 ^ 24 := rfl
  have h7 : (namedRegs (coreText p.headLines p.whole)).length + 1 + (p.whole.size + p.whole.size) < 2 ^ 64 := by omega
  rw [instr_core hh] at h
  split at h
  · cases h
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact code_bounded (t := (namedRegs (coreText p.headLines p.whole)).length + 1)
      (fun r => Nat.lt_of_le_of_lt (wordReg_le _ r) (by omega)) p.whole hp.words h7 _ _ x (List.mem_of_getElem? hx)

/-- The conjunct `Code.Bounded` of the goal. -/
theorem goal_bounded (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t ∧ M.pool t = none) :
    ∀ p, M.accepts p → Code.Bounded (M.code p) := by
  intro t h
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  rw [CodeModel.code, hp.headed.devices, (he _).1]
  exact hp.bounded

end Gabbro.Core.Lang.M0a
