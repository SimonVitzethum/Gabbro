module

public import Core.Lang.M0a.Proofs.Refuted.Check
import Core.Trusted.Proofs.Goal.PinText

/-
  A text whose header and instructions pass the computed test is well formed.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

variable {ds : List DeclLine} {ss : List Stmt}

theorem nodup_differ : ∀ {l : List (Nat × Nat)}, differ l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    have h := Bool.and_eq_true_iff.mp h
    refine List.nodup_cons.mpr ⟨fun ha => ?_, nodup_differ h.2⟩
    exact decide_eq_true_iff.mp (List.all_eq_true.mp h.1 a ha) rfl

theorem printable_line {h n : Nat} {d : DeclLine} (hd : lineOk h n d = true) : DeclPrintable d := by
  cases d
  case recover as =>
    rintro rfl
    cases hd
  case random q ws =>
    have h1 := (decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).1
    rintro rfl
    exact Nat.lt_irrefl 0 h1
  case device dv c ps => exact (decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).2.2.2.2.2.2.2.2
  all_goals exact trivial

theorem of_atomIn {b n : Nat} {a : RecoverAtom} (h : atomIn b n a = true) : a.inRegion b n := by
  cases a <;>
    · unfold atomIn at h
      have h := decide_eq_true_iff.mp h
      exact h

/-- What the test of the header says. -/
structure TextHead (ds : List DeclLine) (n : Nat) : Prop where
  some : ds ≠ []
  line : ∀ d ∈ ds, lineOk ds.length n d = true
  pair : ∀ d ∈ ds, ∀ e ∈ ds, pairOk ds d e = true
  need : ∀ d ∈ ds, needOk ds d = true
  keys : (ds.filterMap DeclLine.key).Nodup

theorem head_of {n : Nat} (h : headOk ds n = true) : TextHead ds n := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  have h3 := Bool.and_eq_true_iff.mp h2.1
  have h4 := Bool.and_eq_true_iff.mp h3.1
  refine ⟨?_, List.all_eq_true.mp h4.2, fun d hd => List.all_eq_true.mp (List.all_eq_true.mp h3.2 d hd),
    List.all_eq_true.mp h2.2, nodup_differ h1.2⟩
  rintro rfl
  cases h4.1

/-- What the test of the header needs to know of a text: its declarations, all printed, are its first lines, and it has
    `n` lines. -/
structure Reads (t : String) (ds : List DeclLine) (n : Nat) : Prop where
  declsOf : Ref.declsOf t = ds.map some
  headerLen : Ref.headerLen t = ds.length
  lines : (Ref.rawLines t).length = n
  after : ∀ l ∈ (splitChars (· == '\n') (stripText 0 t.toList)).dropWhile headerLine, declareLine l = false

namespace Reads

variable {t : String} {n : Nat}

theorem declLines (R : Reads t ds n) : Ref.declLines t = ds := by
  rw [Ref.declLines, R.declsOf]
  exact filterMap_some_map ds

theorem label (R : Reads t ds n) (q : Nat) : labelOfText t q = labelIn ds q := by
  rw [labelOfText, channelOfText, R.declLines]
  rfl

/-- A text whose declarations pass the test has a well-formed header. -/
theorem declsWell (R : Reads t ds n) (H : TextHead ds n) : DeclsWellFormed t := by
  have mem : ∀ {d}, some d ∈ Ref.declsOf t → d ∈ ds := fun {d} h => by
    rw [R.declsOf] at h
    obtain ⟨e, he, h⟩ := List.mem_map.mp h
    exact Option.some.inj h ▸ he
  have mem' : ∀ {d}, d ∈ ds → some d ∈ Ref.declsOf t := fun {d} h => by
    rw [R.declsOf]
    exact List.mem_map.mpr ⟨d, h, rfl⟩
  have one : ∀ {d : DeclLine} {P : Prop} [Decidable P], some d ∈ Ref.declsOf t →
      lineOk ds.length n d = decide P → P := fun {d P} _ h e =>
    decide_eq_true_iff.mp (e ▸ H.line d (mem h))
  have fst : ∀ {d : DeclLine} {P : Prop} [Decidable P] {b : Bool}, some d ∈ Ref.declsOf t →
      lineOk ds.length n d = (decide P && b) → P ∧ b = true := fun {d P} _ {b} h e =>
    have h := Bool.and_eq_true_iff.mp (e ▸ H.line d (mem h))
    ⟨decide_eq_true_iff.mp h.1, h.2⟩
  have two : ∀ {d e : DeclLine} {P : Prop} [Decidable P] {b : Bool}, some d ∈ Ref.declsOf t →
      some e ∈ Ref.declsOf t → pairOk ds d e = (b && decide P) → P := fun {d e P} _ {b} h h' q =>
    decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp (q ▸ H.pair d (mem h) e (mem h'))).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [R.declsOf] at hd
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
    rfl
  · intro dv c ps h
    have h1 := (fst h rfl).1
    exact ⟨h1.1, h1.2.2.1, fun k hk => two h hk rfl rfl, fun l n hk => two h hk rfl rfl⟩
  · intro a c ps b c' qs h h' hne
    refine two h h' rfl (hne.imp_left fun hab hi => hab ?_)
    cases a <;> cases b <;> first | rfl | cases hi
  · intro dv c ps h hg
    refine (fst h rfl).1.2.2.2.1 ?_
    rcases hg with rfl | rfl | rfl | rfl <;> rfl
  · intro dv c ps h
    have h1 := (fst h rfl).1.2.2.2.2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  · exact fun b h => (one h rfl).1
  · exact fun c l c' n n' h h' => two h h' rfl rfl
  · intro c l n h
    have h1 := one h rfl
    refine ⟨h1.1, h1.2.1, h1.2.2.1, fun d hd q hq => ?_⟩
    have h2 := (Bool.and_eq_true_iff.mp (H.pair _ (mem h) _ (mem hd))).1
    exact decide_eq_true_iff.mp (List.all_eq_true.mp h2 q hq)
  · exact fun k h => (one h rfl).1 rfl
  · intro c n p r h
    have h1 := one h rfl
    exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩
  · intro q p r h
    have h1 := one h rfl
    exact ⟨h1.1, h1.2.1⟩
  · intro q p r k h
    have h1 := one h rfl
    exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  · exact fun d n h => (one h rfl).1
  · intro as h
    obtain ⟨d, hd, h1⟩ := List.any_eq_true.mp (H.need _ (mem h))
    cases d <;> first | cases h1 | skip
    have h1 := Bool.and_eq_true_iff.mp h1
    refine ⟨_, _, mem' hd, decide_eq_true_iff.mp h1.1, fun a ha => ?_⟩
    have h2 := List.all_eq_true.mp h1.2 a ha
    cases a <;> exact of_atomIn h2
  · intro q ws h
    have h1 := (fst h rfl).1
    exact ⟨h1.1, h1.2.1⟩
  · intro q p r g h
    obtain ⟨d, hd, h1⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp (H.need _ (mem h))).2
    cases d <;> first | cases h1 | skip
    exact ⟨_, beq_iff_eq.mp h1 ▸ mem' hd⟩
  · exact fun q p r ws h h' => two h h' rfl rfl
  · exact fun c l n k h h' => two h h' rfl rfl
  · intro c l i h
    have h1 := one h rfl
    have h2 := R.headerLen
    have h3 : (splitCharsAll (· == '\n') (stripText 0 t.toList)).length = n := R.lines
    refine ⟨?_, h3 ▸ h1.2.2.2.2.1⟩
    exact Nat.le_trans (Nat.le_of_eq h2) h1.2.2.2.1
  · exact fun n h => one h rfl
  · intro i h
    have h1 := one h rfl
    exact ⟨h1.1, Goal.mem_rowKinds_of_le (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos 31))),
      h1.2.1, h1.2.2.1, h1.2.2.2⟩
  · exact fun n i h h' => two h h' rfl
  · exact fun i j h h' => two h h' rfl
  · intro i h hi
    rcases Bool.or_eq_true_iff.mp (H.need _ (mem h)) with h1 | h1
    · rw [decide_eq_true hi] at h1
      cases h1
    · obtain ⟨d, hd, h1⟩ := List.any_eq_true.mp h1
      cases d <;> first | exact ⟨_, mem' hd⟩ | cases h1
  · exact fun c n h => one h rfl
  · exact fun c n h => one h rfl
  · exact fun c n h => one h rfl
  · exact fun c n h => (one h rfl).2
  · exact fun c n h => one h rfl
  · exact fun c n h => one h rfl
  · exact fun c n h => one h rfl
  · exact fun c n h => one h rfl
  · intro q ws h
    have h1 := fst h rfl
    exact ⟨h1.1.2.2, fun w hw => decide_eq_true_iff.mp (List.all_eq_true.mp h1.2 w hw)⟩
  · intro c n p r h
    have h1 := one h rfl
    exact h1.2.2.2.2
  · exact fun c h => one h rfl
  · exact fun c h => one h rfl
  · exact fun c n h => one h rfl
  · exact fun q p r h => (one h rfl).2.2
  · exact fun q p r k h => (one h rfl).2.2.2
  · intro ch ts h
    have h1 := fst h rfl
    exact ⟨h1.1, fun w hw => decide_eq_true_iff.mp (List.all_eq_true.mp h1.2 w hw)⟩
  · exact fun d n h => (one h rfl).2
  · intro dv c ps h
    have h1 := fst h rfl
    exact ⟨h1.1.2.1, fun w hw => decide_eq_true_iff.mp (List.all_eq_true.mp h1.2 w hw)⟩
  · exact fun b h => (one h rfl).2
  · intro ch q side ts h
    have h1 := fst h rfl
    exact ⟨h1.1.1, h1.1.2, fun w hw => decide_eq_true_iff.mp (List.all_eq_true.mp h1.2 w hw)⟩
  · intro c cs h
    have h1 := fst h rfl
    exact ⟨h1.1, fun w hw => decide_eq_true_iff.mp (List.all_eq_true.mp h1.2 w hw)⟩
  · intro c cs h
    have h1 := fst h rfl
    exact ⟨h1.1, fun w hw => decide_eq_true_iff.mp (List.all_eq_true.mp h1.2 w hw)⟩
  · intro k pt h
    have h1 := one h rfl
    exact ⟨h1.1, fun o ho => h1.2 o ho⟩
  · exact fun n h => one h rfl
  · exact fun q n h => one h rfl
  · exact fun b n h => one h rfl
  · intro as h a ha
    have h1 := (Bool.and_eq_true_iff.mp (H.line _ (mem h))).2
    have h2 := List.all_eq_true.mp h1 a ha
    cases a <;> exact decide_eq_true_iff.mp h2
  · exact fun c l n h => (one h rfl).2.2.2.2.2
  · exact fun d e h => one h rfl
  · exact fun n h => one h rfl
  · exact fun q h => one h rfl
  · intro n p l h
    have h1 := one h rfl
    obtain ⟨d, hd, h2⟩ := List.any_eq_true.mp (H.need _ (mem h))
    refine ⟨h1.1, h1.2.1, h1.2.2, .inl ?_⟩
    cases d <;> first | cases h2 | skip
    have h2 := Bool.and_eq_true_iff.mp h2
    exact ⟨_, beq_iff_eq.mp h2.1 ▸ mem' hd, decide_eq_true_iff.mp h2.2⟩
  · rw [R.declLines]
    exact H.keys
  · intro q p r c k h h'
    rw [R.label]
    rcases h with h | ⟨g, h⟩ <;> exact two h h' rfl
  · intro q p r h
    rw [R.label]
    rcases h with h | ⟨g, h⟩
    · exact decide_eq_true_iff.mp (H.need _ (mem h))
    · exact decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp (H.need _ (mem h))).1
  · intro c
    constructor
    · rintro ⟨cs, h⟩
      obtain ⟨d, hd, h2⟩ := List.any_eq_true.mp (H.need _ (mem h))
      cases d <;> first | cases h2 | exact ⟨_, beq_iff_eq.mp h2 ▸ mem' hd⟩
    · rintro ⟨cs, h⟩
      obtain ⟨d, hd, h2⟩ := List.any_eq_true.mp (H.need _ (mem h))
      cases d <;> first | cases h2 | exact ⟨_, beq_iff_eq.mp h2 ▸ mem' hd⟩
  · intro l hl
    exact .inl (R.after l hl)

end Reads

namespace Readable

theorem reads (R : Readable ds ss) : Reads (refText ds ss) ds (ds.length + ss.length) where
  declsOf := R.declsOf
  headerLen := R.headerLen
  lines := by rw [R.rawLines, refLines, List.length_append, List.length_map, List.length_map]
  after := by
    intro l hl
    rw [R.pieces, R.take_drop.2] at hl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    exact (headerLine_stmt (R.code s hs)).2

/-- A tested text is well formed. -/
theorem well (R : Readable ds ss) (H : TextHead ds (ds.length + ss.length)) (hc : codeOk ds.length ss = true) :
    WellFormedText (refText ds ss) := by
  have code : ∀ {i s}, ss[i]? = some s → (match s with | .alloc .. => false | _ => true) = true ∧
      ∀ q ∈ (elaborateStmt [] s).succs (ds.length + i), ds.length ≤ q ∧ q < ds.length + ss.length := by
    intro i s hs
    have hi : i < ss.length := (List.getElem?_eq_some_iff.mp hs).1
    have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
    rw [hs] at h
    have h := Bool.and_eq_true_iff.mp h
    exact ⟨(Bool.and_eq_true_iff.mp h.1).2, fun q hq => decide_eq_true_iff.mp (List.all_eq_true.mp h.2 q hq)⟩
  have there : ∀ q, ds.length ≤ q → q < ds.length + ss.length →
      (((Ref.placed (refText ds ss))[q]?).bind Prod.fst).isSome = true := by
    intro q h1 h2
    have h3 := R.instr q
    rw [elaborateText] at h3
    dsimp only at h3
    rw [h3, refInstr, if_neg (Nat.not_lt.mpr h1), List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨R.strips, R.ascii, R.reads.declsWell H, fun i f h => ?_, fun c l h => ?_⟩
  · by_cases hi : i < ds.length
    · exact .inl (R.headerLen ▸ hi)
    have hi' := Nat.le_of_not_lt hi
    rw [R.lineForms, List.getElem?_append_right (by rw [List.length_map]; exact hi'), List.length_map,
      List.getElem?_map] at h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h
    have hn := R.code s (List.mem_of_getElem? hs)
    obtain ⟨h1, h2⟩ := code hs
    rw [Nat.add_sub_cancel' hi'] at h2
    have ha := addrIn_ones (R.sizes (namedRegs (refText ds ss)) (tempBase (refText ds ss)))
    have hf : fragSuccsOkFrom (refText ds ss) (addrIn ((Ref.lineForms (refText ds ss)).map (LineForm.size
        (namedRegs (refText ds ss)) (tempBase (refText ds ss)))) i) 0 (lineFragment (refText ds ss)
        (Ref.lineForms (refText ds ss)) (addrIn ((Ref.lineForms (refText ds ss)).map (LineForm.size
        (namedRegs (refText ds ss)) (tempBase (refText ds ss))))) i (.atom s)) = true := by
      rw [ha]
      simp only [lineFragment, Stmt.relocate_id ha, fragSuccsOkFrom, Option.elim, Bool.and_true]
      rw [elaborate_names hn _ []]
      exact List.all_eq_true.mpr fun q hq => there q (h2 q hq).1 (h2 q hq).2
    refine .inr ⟨?_, namesRead_stmt hn⟩
    cases s
    case alloc => cases h1
    all_goals exact hf
  · rw [R.addr]
    rw [entriesOfText, familiesOfText, R.declLines] at h
    obtain ⟨f, hf, h⟩ := List.mem_map.mp h
    obtain ⟨d, hd, hf⟩ := List.mem_filterMap.mp hf
    cases d <;> first | cases hf | skip
    cases h
    have h1 := decide_eq_true_iff.mp (H.line _ hd)
    exact there _ h1.2.2.2.1 h1.2.2.2.2.1

end Readable

/-- The test of a whole text. -/
def refOk (ds : List DeclLine) (ss : List Stmt) : Bool := headOk ds (ds.length + ss.length) && codeOk ds.length ss

theorem readable_of (h : refOk ds ss = true) : Readable ds ss := by
  have h := Bool.and_eq_true_iff.mp h
  have H := head_of h.1
  refine ⟨H.some, fun d hd => printable_line (H.line d hd), fun s hs => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have h1 := List.all_eq_true.mp h.2 i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi] at h1
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h1).1).1

/-- A text that passes the test is well formed. -/
theorem refText_well (h : refOk ds ss = true) : WellFormedText (refText ds ss) :=
  (readable_of h).well (head_of (Bool.and_eq_true_iff.mp h).1) (Bool.and_eq_true_iff.mp h).2

end Gabbro.Core.Lang.M0a
