module

public import Core.Lang.M0a.Proofs.NonVacuous.Tidy.Outside
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Layout

/-
  A text of two contexts, and the start of a context that already runs: the text names the second piece of its code an
  entry of context `0`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- The lines of `k` and, behind them, those of `w`, each with a last `stop`. -/
def twoTrees (k w : KCode) : KCode := k.whole.app w.whole

/-- The declarations pass the test, and their only entry is that of context `c` at the first line of `w`. -/
def twoOk (ds : List DeclLine) (k w : KCode) (c : Nat) : Bool :=
  headOk ds (ds.length + (twoTrees k w).lines.length) &&
    ds.filterMap entryOf == [(c, ds.length + k.whole.lines.length, 1)]

section text

variable {ds : List DeclLine} {k w : KCode} {c : Nat} (h : twoOk ds k w c = true)

theorem two_printable (h : twoOk ds k w c = true) : ∀ d ∈ ds, DeclPrintable d :=
  fun d hd => printable_line ((head_of (Bool.and_eq_true_iff.mp h).1).line d hd)

/-- The text of the declarations `ds`, the lines of `k` and those of `w`. -/
@[irreducible] def twoText (ds : List DeclLine) (k w : KCode) (c : Nat) (h : twoOk ds k w c = true) : String :=
  coreText (namedHead ds (two_printable h)) (twoTrees k w)

theorem two_text : twoText ds k w c h = coreText (namedHead ds (two_printable h)) (twoTrees k w) := by
  unfold twoText
  rfl

theorem two_ne : namedHead ds (two_printable h) ≠ [] := by
  intro he
  have h1 := (head_of (Bool.and_eq_true_iff.mp h).1).some
  exact h1 (List.attach_eq_nil_iff.mp (List.map_eq_nil_iff.mp he))

theorem two_reads : Reads (twoText ds k w c h) ds (ds.length + (twoTrees k w).lines.length) := by
  rw [two_text h]
  exact head_reads (two_ne h) _

theorem two_families : familiesOfText (twoText ds k w c h) = [(c, ds.length + k.whole.lines.length, 1)] := by
  rw [families_eq, (two_reads h).declLines]
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2

theorem two_entries : entriesOfText (twoText ds k w c h) = [(c, ds.length + k.whole.lines.length)] := by
  rw [entriesOfText, two_families h]
  rfl

theorem two_length : (namedHead ds (two_printable h)).length = ds.length := by
  rw [namedHead, List.length_map, List.length_attach]

theorem two_well : WellFormedText (twoText ds k w c h) := by
  have hd := (two_reads h).declsWell (head_of (Bool.and_eq_true_iff.mp h).1)
  have he := two_entries h
  have hl := two_length h
  have hn := two_ne h
  rw [two_text h] at hd he ⊢
  refine head_well hn (KCode.Ending.after ⟨w, rfl⟩ _) hd fun c' l hc => ?_
  rw [he] at hc
  cases List.mem_singleton.mp hc
  rw [← elaborateText_instr, ← hl, twoTrees, addrOfText_mid hn, instr_core hn,
    if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left, Option.isSome_map,
    List.getElem?_eq_getElem]
  · rfl
  · rw [length_instrs_code, size_app, size_whole w]
    omega

theorem two_forms : formsOf (twoText ds k w c h) =
    formPieces (coreLines (namedHead ds (two_printable h)) k.whole) [w.whole.lines.map KLine.text] := by
  have hl : (coreLines (namedHead ds (two_printable h)) k.whole).length = ds.length + k.whole.lines.length := by
    rw [coreLines, List.length_append, List.length_map, List.length_map, two_length h]
  have h1 : (twoText ds k w c h).toList = joinLines (coreLines (namedHead ds (two_printable h)) k.whole ++
      [w.whole.lines.map KLine.text].flatten) := by
    rw [two_text h, coreText_toList, coreLines, coreLines, twoTrees, app_lines, List.map_append, List.append_assoc,
      List.flatten_singleton]
  have h2 := cutForms_formPieces [w.whole.lines.map KLine.text]
    (coreLines (namedHead ds (two_printable h)) k.whole) 0 no_newline fun b hb => by
      obtain rfl := List.mem_singleton.mp hb
      exact ⟨fun he => List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨w, rfl⟩) (List.map_eq_nil_iff.mp he),
        fun l hl => no_newline (h := []) (k := w.whole) l hl⟩
  rw [formsOf, two_entries h, h1, ← h2, hl, Nat.zero_add]
  rfl

/-- The code of the two pieces, one behind the other. -/
theorem two_image (hk : k.whole.alone = false) : srules.code (twoText ds k w c h) = k.whole.mainImage ++
    (w.whole.workerImage.map fun x => (x.1.reloc (0 + k.whole.mainImage.length), x.2)) := by
  have hkl : k.whole.lines ≠ [] := List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨k, rfl⟩)
  have hwl : w.whole.lines ≠ [] := List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨w, rfl⟩)
  have h2 := template_main (two_ne h) hkl (t := [[]]) (.inr rfl)
  have h3 := template_worker hwl (t := []) (.inl rfl)
  rw [hk, if_neg Bool.false_ne_true] at h2
  rw [List.append_nil] at h3
  rw [S.Rules.code, srules_forms, two_forms h, formPieces, formPieces, S.layout, S.layout, S.layout, reloc_zero,
    srules_template, h2, h3, List.append_nil]

/-- The words the image keeps for locks. -/
theorem two_locks (h0 : k.whole.latchEnd = 0) : lockMemory (twoText ds k w c h) = [] := by
  have hkl : k.whole.lines ≠ [] := List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨k, rfl⟩)
  rw [lockMemory, two_forms h, formPieces, formPieces, List.headD_cons, coreLines, List.append_assoc]
  have h1 := splitText_tail (h := namedHead ds (two_printable h)) hkl (t := [[]]) (.inr rfl)
  rw [coreLines, List.append_assoc] at h1
  rw [h1, readCode_tail (.inr rfl) hkl, Option.elim_some, h0]
  rfl

/-- The code of the second piece. -/
theorem two_kid (hk : k.whole.alone = false) (a : Nat) (x : S.SInstr × Option S.SOp)
    (hx : w.whole.workerCode[a]? = some x) : (srules.code (twoText ds k w c h))[k.whole.mainImage.length + a]? =
      some (x.1.reloc (0 + k.whole.mainImage.length), x.2) := by
  rw [two_image h hk, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_map,
    KCode.workerImage, padded, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1, hx]
  rfl

/-- The code of the two pieces, and the context that runs the second one. -/
theorem two_code (hk : k.whole.alone = false) (hw : w.whole.workerCode.length ≤ workerRoom) :
    (∀ (a : Nat) (x : S.SInstr × Option S.SOp), k.whole.mainImage[a]? = some x →
      (srules.code (twoText ds k w c h))[a]? = some x) ∧
    (srules.code (twoText ds k w c h)).length = k.whole.mainImage.length + workerRoom ∧
    ∀ a, srules.ctxOf (twoText ds k w c h) (familiesOfText (twoText ds k w c h)) (a, 0) =
      if a = k.whole.mainImage.length then some c else if a = 0 then some 0 else none := by
  have hkl : k.whole.lines ≠ [] := List.length_pos_iff.mp (KCode.Ending.lines_ne ⟨k, rfl⟩)
  have h1 := two_forms h
  have hn := two_ne h
  have h5 := formStarts_fst template [w.whole.lines.map KLine.text]
    (coreLines (namedHead ds (two_printable h)) k.whole) 0 0 no_newline fun b hb l hl => by
      obtain rfl := List.mem_singleton.mp hb
      exact no_newline (h := []) (k := w.whole) l hl
  have h2 := template_main hn hkl (t := [[]]) (.inr rfl)
  have hl : (coreLines (namedHead ds (two_printable h)) k.whole).length = ds.length + k.whole.lines.length := by
    rw [coreLines, List.length_append, List.length_map, List.length_map, two_length h]
  rw [hk, if_neg Bool.false_ne_true] at h2
  rw [formPieces, formPieces] at h1 h5
  generalize String.ofList (joinLines (coreLines (namedHead ds (two_printable h)) k.whole ++ [[]])) = f at h1 h2 h5
  generalize String.ofList (joinLines (w.whole.lines.map KLine.text)) = g at h1 h5
  have hc := two_image h hk
  refine ⟨fun a x hx => ?_, ?_, fun a => ?_⟩
  · rw [hc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
    exact hx
  · rw [hc, List.length_append, List.length_map, KCode.workerImage, padded_length hw]
  · have h6 : (0 + (f.toList.filter (· == '\n')).length) = ds.length + k.whole.lines.length := by
      have h7 := (List.cons.inj ((List.cons.inj h5).2)).1
      rw [hl] at h7
      exact h7.trans (Nat.zero_add _)
    have h8 : ds.length + k.whole.lines.length ≠ 0 := fun h0 =>
      hkl (List.length_eq_zero_iff.mp (Nat.add_eq_zero_iff.mp h0).2)
    have h9 : (S.formStarts srules.template 0 0 (srules.forms (twoText ds k w c h))).find?
        (fun f => f.1 == ds.length + k.whole.lines.length) =
          some (ds.length + k.whole.lines.length, k.whole.mainImage.length) := by
      rw [srules_forms, h1, S.formStarts, S.formStarts, S.formStarts, h6, srules_template, h2, Nat.zero_add,
        List.find?_cons_of_neg (by rw [beq_iff_eq]; exact h8.symm)]
      exact List.find?_cons_of_pos (beq_self_eq_true _)
    rw [S.Rules.ctxOf, two_families h]
    by_cases ha : a = k.whole.mainImage.length
    · rw [List.find?_cons_of_pos (by rw [h9, ha]; exact beq_self_eq_true _), if_pos ha]
      rfl
    · rw [List.find?_cons_of_neg (by
          rw [h9, beq_iff_eq]
          exact fun he => ha (Option.some.inj he).symm), if_neg ha]
      rfl

end text

/-- The first context, started once more. -/
def againDecls : List DeclLine := [.budget 1 1, .entry 0 4 1]

theorem again_two : twoOk againDecls loneTree .done 0 = true := rfl

/-- The text starts the context `0` that already runs. -/
theorem again_run : TidyRefuted 22 := by
  obtain ⟨h1, hl, h3⟩ := two_code again_two rfl (Nat.le_of_ble_eq_true rfl)
  have W := two_well again_two
  have R := (two_reads again_two).declLines
  generalize twoText againDecls loneTree .done 0 again_two = p at h1 hl h3 W R
  have L : Leads loneTree p := fun a i o ha => by
    obtain ⟨h5, h6⟩ := image_of (rfl : srules.code p = _) a
    rw [h1 a (i, o) ha] at h5 h6
    exact ⟨h5, h6⟩
  have D : Tidied p := by
    refine ⟨W, bare_ok stage ?_ ?_ _ _ _ _ _ _, ?_⟩
    · unfold rowsOfText
      rw [R]
      rfl
    · rw [show stage.srules.code p = srules.code p from rfl, hl]
      exact Nat.le_of_ble_eq_true rfl
    · show (Decl.ofText p).faults = none
      unfold Decl.ofText
      dsimp only
      rw [R]
      rfl
  have c0 : (stage.simage p).decl.ctxOf (0, 0) = some 0 := (h3 0).trans rfl
  have c1 : (stage.simage p).decl.ctxOf (38, 0) = some 0 := (h3 38).trans rfl
  obtain ⟨tr, s, u, m, ms, M, H, h2⟩ := L.sees lone_walk
  obtain ⟨hr, h3⟩ := Prod.mk.inj h2
  obtain ⟨hx, h3⟩ := Prod.mk.inj h3
  obtain ⟨ha, hb⟩ := Prod.mk.inj h3
  have hc := (L 23 .syscall none rfl).1
  rw [← hr] at hc
  have hs := H.on.spawn hc hx H.dry H.alone (hw := tidyHw)
  obtain ⟨w, hw, h2, -⟩ := H.on.second (hw := tidyHw) hx H.alone
  generalize S.callState (textHost p) tidyHw s 0 u 1 [] = s' at hs hw
  refine .of_run D (H.run.append (.cons hs (.cons (.evict (w := 0)) (.nil _)))) (inner_keeps ?_) fun h => ?_
  · rw [List.all_append, M.inner]
    rfl
  · have g0 : (tr ++ [(s, S.SEv.call 0 3 u.args 1 []), (s', .evict 0)])[tr.length]? =
        some (s, .call 0 3 u.args 1 []) := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have g1 : (tr ++ [(s, S.SEv.call 0 3 u.args 1 []), (s', .evict 0)])[tr.length + 1]? = some (s', .evict 0) := by
      rw [List.getElem?_append_right (Nat.le_succ _), Nat.succ_sub (Nat.le_refl _), Nat.sub_self]
      rfl
    refine (show S.OncePerStart _ _ from h).2 tr.length 1 ⟨_, _, _, _, _, _, g0, ?_, ?_⟩ ?_
    · rw [H.alone 0]
      rfl
    · rw [g1]
      exact congrArg Option.isSome hw
    · unfold S.STrace.ctx S.STrace.threadAt
      rw [g1, c0]
      show (s'.threads 1).bind _ = _
      rw [hw]
      show (stage.simage p).decl.ctxOf w.entry = _
      rw [h2, ha, hb, c1]

end Gabbro.Core.Lang.M0a
