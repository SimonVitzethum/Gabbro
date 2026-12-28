module

public import Core.Lang.M0a.Proofs.NonVacuous.Rows
import Core.Lang.M0a.Proofs.Decls.Static

/-
  Texts that are refused for their form: an ill-formed header, an instruction whose way on leaves the code, an
  allocation without a status, an entry behind the last line, a comment that does not end, and the addresses the
  declared start of the devices cuts off.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {ds : List DeclLine} {ss : List Stmt}

/-- An ill-formed text is refused. -/
theorem no_ill {p : String} (h : ¬ WellFormedText p) : ¬ stage.accepts p := fun ha => h (accepts_wellFormed ha).2.1

/-- The text can be read back; nothing is said about what its declarations and instructions mean together. -/
def readOk (ds : List DeclLine) (ss : List Stmt) : Bool :=
  !ds.isEmpty && ds.all (lineOk 0 1000) && ss.all fun s => (stmtOperands s).all isNumber

theorem readable_text (h : readOk ds ss = true) : Readable ds ss := by
  have h1 := Bool.and_eq_true_iff.mp h
  have h2 := Bool.and_eq_true_iff.mp h1.1
  refine ⟨?_, fun d hd => printable_line (List.all_eq_true.mp h2.2 d hd), fun s hs => List.all_eq_true.mp h1.2 s hs⟩
  rintro rfl
  cases h2.1

/-- The statement is no allocation without a status. -/
def toldStmt : Stmt → Bool
  | .alloc .. => false
  | _ => true

/-- In a well-formed text no allocation goes without a status, and what an instruction passes control to stands in the
    text. -/
theorem Readable.stands (R : Readable ds ss) (hw : WellFormedText (refText ds ss)) {i : Nat} {s : Stmt}
    (hs : ss[i]? = some s) : toldStmt s = true ∧
      ∀ q ∈ (elaborateStmt [] s).succs (ds.length + i), refInstr ds.length ss q ≠ none := by
  have ha := addrIn_ones (R.sizes (namedRegs (refText ds ss)) (tempBase (refText ds ss)))
  have h1 : (Ref.lineForms (refText ds ss))[ds.length + i]? = some (LineForm.atom s) := by
    rw [R.lineForms, List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, List.getElem?_map,
      Nat.add_sub_cancel_left, hs]
    rfl
  rcases hw.2.2.2.1 _ _ h1 with h2 | ⟨h2, -⟩
  · rw [R.headerLen] at h2
    omega
  have hf : toldStmt s = true ∧ fragSuccsOkFrom (refText ds ss)
      (addrIn ((Ref.lineForms (refText ds ss)).map (LineForm.size (namedRegs (refText ds ss))
        (tempBase (refText ds ss)))) (ds.length + i)) 0 (lineFragment (refText ds ss) (Ref.lineForms (refText ds ss))
        (addrIn ((Ref.lineForms (refText ds ss)).map (LineForm.size (namedRegs (refText ds ss))
          (tempBase (refText ds ss))))) (ds.length + i) (.atom s)) = true := by
    cases s <;> first | exact ⟨rfl, h2⟩ | cases h2
  refine ⟨hf.1, fun q hq => ?_⟩
  have h3 := hf.2
  rw [ha] at h3
  simp only [lineFragment, Stmt.relocate_id ha, fragSuccsOkFrom, Option.elim, Bool.and_true] at h3
  rw [elaborate_names (R.code _ (List.mem_of_getElem? hs)) _ []] at h3
  have h4 := List.all_eq_true.mp h3 q hq
  have h5 := R.instr q
  rw [elaborateText] at h5
  dsimp only at h5
  rw [h5] at h4
  exact Option.isSome_iff_ne_none.mp h4

/-- Two host contracts are one too many. -/
theorem ill_decls : ∃ p, ¬ stage.accepts p ∧ ¬ DeclsWellFormed p := by
  have R := readable_text (ds := [.os 1, .os 1]) (ss := [.stop]) rfl
  have h : ¬ DeclsWellFormed (refText [.os 1, .os 1] [.stop]) := fun h => by
    have h1 :=
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [R.declLines] at h1
    exact (List.nodup_cons.mp h1).1 (.head _)
  exact ⟨_, no_ill fun hw => h hw.2.2.1, h⟩

/-- A jump behind the last line. -/
theorem ill_closed : ∃ p, ¬ stage.accepts p ∧ ¬ WellFormedText p ∧ ¬ Code.Closed (stage.elaborate p) ∧
    ∀ f ∈ (lineForms p).drop (headerLen p), f ≠ .bad := by
  have R := readable_text (ds := [.os 1]) (ss := [.jump 7]) rfl
  have h : ¬ WellFormedText (refText [.os 1] [.jump 7]) := fun h => (R.stands h (i := 0) rfl).2 7 (.head _) rfl
  refine ⟨_, no_ill h, h, fun hc => ?_, fun f hf => ?_⟩
  · exact hc 1 (.jump 7) (R.instr 1) 7 (.head _) (R.instr 7)
  · rw [R.lineForms, R.headerLen] at hf
    rcases hf with _ | ⟨_, hf⟩
    · exact fun h => nomatch h
    · cases hf

/-- An allocation whose failure is not told. -/
def bareAlloc : List Stmt := [.alloc (.num 1) (.num 2) 0 0 5 false, .stop]

theorem ill_bareAlloc {ds : List DeclLine} (R : Readable ds bareAlloc) : ¬ WellFormedText (refText ds bareAlloc) :=
  fun h => Bool.false_ne_true (R.stands h (i := 0) rfl).1

theorem bareAlloc_form {ds : List DeclLine} (R : Readable ds bareAlloc) :
    (lineForms (refText ds bareAlloc))[ds.length]? = some (.atom (.alloc (.num 1) (.num 2) 0 0 5 false)) := by
  rw [R.lineForms, List.getElem?_append_right (Nat.le_of_eq (List.length_map _)), List.length_map, Nat.sub_self]
  rfl

theorem ill_alloc : ∃ p, ¬ stage.accepts p ∧ ¬ WellFormedText p ∧
    ∃ (i : Nat) (k size : Operand) (label kind purpose : Nat) (exec : Bool), (lineForms p)[i]? =
      some (LineForm.atom (.alloc k size label kind purpose exec)) := by
  have R := readable_text (ds := [.os 1]) (ss := bareAlloc) rfl
  exact ⟨_, no_ill (ill_bareAlloc R), ill_bareAlloc R, _, _, _, _, _, _, _, bareAlloc_form R⟩

/-- Code below the devices is the code of the program. -/
theorem link_below {code dev : Code} {b a : Nat} {f : Ctx → Bool} (h : a < b) :
    (Gabbro.Core.LibAB.link code dev b f).instr a = code.instr a := if_pos h

/-- The same text with a device beside it. -/
theorem ill_device : ∃ p, ¬ stage.accepts p ∧ ¬ WellFormedText p ∧ (∃ c, deviceCtx p c = true) ∧
    ∃ pc k size label kind purpose layout exec, (stage.code p).instr pc =
      some (.alloc k size label kind purpose layout exec) ∧
      ∃ (i : Nat) (kk ss : Operand),
        (lineForms p)[i]? = some (LineForm.atom (.alloc kk ss label kind purpose exec)) := by
  have R := readable_text (ds := [.device .timer 1 []]) (ss := bareAlloc) rfl
  have hd : ∃ P, devicesOfText (refText [.device .timer 1 []] bareAlloc) = [(.timer, 1, P)] := by
    refine ⟨{ (paramsOf []).normalize with
      ordered := messageOrderedText (refText [.device .timer 1 []] bareAlloc) }, ?_⟩
    unfold devicesOfText
    rw [R.declLines]
    rfl
  obtain ⟨P, hd⟩ := hd
  have hb : deviceBaseOfText (refText [.device .timer 1 []] bareAlloc) = 2 ^ 40 := by
    unfold deviceBaseOfText
    rw [R.declLines]
    rfl
  have hc : (stage.code (refText [.device .timer 1 []] bareAlloc)).instr 1 = refInstr 1 bareAlloc 1 := by
    show (Gabbro.Core.LibAB.withDevices (elaborateText _) (deviceBaseOfText _) (devicesOfText _)).instr 1 = _
    rw [hd, hb]
    exact (link_below (Nat.le_of_ble_eq_true rfl)).trans (R.instr 1)
  refine ⟨_, no_ill (ill_bareAlloc R), ill_bareAlloc R, ⟨1, ?_⟩, 1, _, _, _, _, _, _, _, hc, 1, _, _, bareAlloc_form R⟩
  unfold deviceCtx
  rw [hd]
  rfl

theorem ill_code : ∃ p, ¬ stage.accepts p ∧ ¬ WellFormedText p ∧
    ∃ pc k size label kind purpose layout exec, (stage.code p).instr pc =
      some (.alloc k size label kind purpose layout exec) ∧
      ∃ (i : Nat) (kk ss : Operand),
        (lineForms p)[i]? = some (LineForm.atom (.alloc kk ss label kind purpose exec)) := by
  obtain ⟨p, h1, h2, -, h3⟩ := ill_device
  exact ⟨p, h1, h2, h3⟩

/-- An entry at the line behind the last one. -/
theorem ill_entry : ∃ p, ¬ stage.accepts p ∧ ¬ WellFormedText p ∧
    ∃ c l, (c, l) ∈ entriesOfText p ∧ addrOfText p l = (placed p).length := by
  have R := readable_text (ds := [.entry 1 2 1]) (ss := [.stop]) rfl
  have he : (1, 2) ∈ entriesOfText (refText [.entry 1 2 1] [.stop]) := by
    unfold entriesOfText familiesOfText
    rw [R.declLines]
    exact .head _
  have h : ¬ WellFormedText (refText [.entry 1 2 1] [.stop]) := fun h => by
    have h1 :=
      h.2.2.2.2 1 2 he
    rw [R.addr, R.placed] at h1
    exact Bool.false_ne_true h1
  refine ⟨_, no_ill h, h, 1, 2, he, ?_⟩
  rw [R.addr, R.placed]
  rfl

/-- A quote has no meaning in a text. -/
theorem ill_strip : ∃ p, ¬ stage.accepts p ∧ (stripText? 0 p.toList) = none := by
  have h : stripText? 0 (String.ofList ['\'']).toList = none := by
    rw [String.toList_ofList]
    rfl
  exact ⟨_, no_ill fun hw => Bool.false_ne_true ((congrArg Option.isSome h).symm.trans hw.1), h⟩

/-- A refused text whose devices would start at address 2, inside its code. -/
theorem cut_of (h : pinOk [.deviceBase 2] ss = true) :
    ¬ stage.accepts (refText [.deviceBase 2] ss) ∧ WellFormedText (refText [.deviceBase 2] ss) ∧
      deviceBaseOfText (refText [.deviceBase 2] ss) = 2 ∧
      ∀ pc, (stage.code (refText [.deviceBase 2] ss)).instr pc = refInstr 1 ss pc := by
  have P := pin_of h
  refine ⟨P.no, P.well, ?_, (solo_of P.ok rfl).instr⟩
  unfold deviceBaseOfText
  rw [P.lines]
  rfl

/-- The code of the devices would begin where the text begins, so no context enters below it. -/
theorem cut_entry : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ ¬ stage.EntryBound p := by
  have P := pin_of (ds := [.deviceBase 1]) (ss := [.const (.num 1) 0, .stop]) rfl
  have S := solo_of P.ok rfl
  have hb : deviceBaseOfText (refText [.deviceBase 1] [.const (.num 1) 0, .stop]) = 1 := by
    unfold deviceBaseOfText
    rw [P.lines]
    rfl
  refine ⟨_, P.no, P.well, fun h => ?_⟩
  have h0 : (stage.decl (refText [.deviceBase 1] [.const (.num 1) 0, .stop])).device 0 = false := by
    show (declLines (refText _ _)).any _ = _
    rw [P.lines]
    rfl
  have h1 := h.2.2.1 0 h0
  have h2 : (stage.code (refText [.deviceBase 1] [.const (.num 1) 0, .stop])).entry 0 = 1 :=
    congrArg (fun u : CSys => (u.ctl 0).pc) S.init
  rw [hb, h2] at h1
  exact Nat.lt_irrefl 1 h1

/-- A constant that is no word. -/
theorem cut_bounded : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧ ¬ Code.Bounded (stage.code p) := by
  have P := pin_of (ds := [.os 1]) (ss := [.const (.num 1) (2 ^ 64), .stop]) rfl
  refine ⟨_, P.no, P.well, fun h => ?_⟩
  exact Nat.lt_irrefl _ (h 1 _ ((solo_of P.ok rfl).instr 1)).2

theorem cut_above : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧
    ¬ (∀ a, deviceBaseOfText p ≤ a → (stage.elaborate p).instr a = none) := by
  have P := pin_of (ds := [.deviceBase 2]) (ss := [.const (.num 1) 0, .stop]) rfl
  obtain ⟨h1, h2, h3, -⟩ := cut_of (ss := [.const (.num 1) 0, .stop]) rfl
  refine ⟨_, h1, h2, fun h => ?_⟩
  have h4 := h 2 (Nat.le_of_eq h3)
  rw [show stage.elaborate = elaborateText from rfl, (readable_of P.ok).instr] at h4
  cases h4

theorem cut_jump : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧
    ¬ (∀ pc t, pc < deviceBaseOfText p → (stage.code p).instr pc = some (.jump t) → t < deviceBaseOfText p) := by
  obtain ⟨h1, h2, h3, h4⟩ := cut_of (ss := [.jump 2, .const (.num 1) 0, .stop]) rfl
  refine ⟨_, h1, h2, fun h => ?_⟩
  rw [h3] at h
  exact Nat.lt_irrefl 2 (h 1 2 (Nat.lt_succ_self 1) (h4 1))

theorem cut_branch : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧
    ¬ (∀ pc r t, pc < deviceBaseOfText p → (stage.code p).instr pc = some (.branch r t) → t < deviceBaseOfText p) := by
  obtain ⟨h1, h2, h3, h4⟩ := cut_of (ss := [.branch (.num 1) 2, .stop]) rfl
  refine ⟨_, h1, h2, fun h => ?_⟩
  rw [h3] at h
  exact Nat.lt_irrefl 2 (h 1 _ 2 (Nat.lt_succ_self 1) (h4 1))

theorem cut_last : ∃ p, ¬ stage.accepts p ∧ WellFormedText p ∧
    ¬ (∀ pc i, pc + 1 = deviceBaseOfText p → (stage.code p).instr pc = some i → (∃ t, i = .jump t) ∨ i = .stop) := by
  obtain ⟨h1, h2, h3, h4⟩ := cut_of (ss := [.const (.num 1) 0, .stop]) rfl
  refine ⟨_, h1, h2, fun h => ?_⟩
  rw [h3] at h
  rcases h 1 _ rfl (h4 1) with ⟨_, h⟩ | h <;> cases h

end Gabbro.Core.Lang.M0a
