module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA11
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  Two declaration refuters over machine A (NV:228 indices 28 and 29): a send of
  question `1` against the protocol on channel `0` (`ProtocolsKept`), and a send
  on channel `0` outside the declared reach of context `0` (`ReachKept`).
-/

/-- The header of the protocol refuter: on channel `0`, only question `0` from
    state `0`. -/
def r28D : List DeclLine := [.protocol 0 [(0, 0, 1)]]

/-- Its body: question `1` in register `0`, then send on channel `0`. -/
def r28S : List Stmt := [.const (.num 0) 1, .send (.num 0) (.num 1) 0 0 false none, .stop]

/-- The protocol refuter text. -/
def r28 : String := printTextOf r28D r28S

theorem r28_ne : r28D.length + r28S.length ≠ 0 := by
  simp only [r28D, r28S, List.length_cons, List.length_nil]; omega

theorem r28_declPrintable : ∀ d ∈ r28D, DeclPrintable d := by
  intro d hd
  simp only [r28D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem r28_textOk : ∀ s ∈ r28S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with rfl | h3
    · exact stmtTextOk_send_none
    · have hStop := List.mem_singleton.mp h3
      subst hStop
      exact stmtTextOk_stop

theorem r28_decls : DeclsWellFormed r28 := by
  refine declsWellFormed_printTextOf r28_declPrintable r28_textOk r28_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r28_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r28D, r28S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.protocol.injEq] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r28_wellFormed : WellFormedText r28 := by
  refine wellFormedText_printTextOf r28_declPrintable r28_textOk r28_ne r28_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with rfl | h3
      · rcases hst with h | ⟨r, h⟩ <;> cases h
      · have hStop := List.mem_singleton.mp h3
        subst hStop
        rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r28D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])

/-- NV:228 index `28` (`ProtocolsKept`): question `1` has no transition from
    state `0` of the declared protocol. -/
theorem k3m1_nv228_j28 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r28 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 28 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r28, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r28 = [] := by
      show rowsOfText (printTextOf r28D r28S) = []
      rw [rowsOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
      simp only [r28D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r28 = 0 := by
    show osOfText (printTextOf r28D r28S) = 0
    rw [osOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hrowsH : M.rowsHold r28 h :=
    rowsHold_printHeader hE r28_declPrintable r28_textOk r28_ne hplat hblind
      hholds hrow hos
  have hout0 : (M.decl r28).outside 0 = false := by
    show (Decl.ofText (printTextOf r28D r28S)).outside 0 = false
    rw [decl_outside_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hcode : M.code r28 = elaborateText r28 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r28D r28S) = []
      rw [devicesOfText_printTextOf r28_declPrintable r28_textOk r28_ne]
      rfl)
  have hpc0 : ((M.init r28).ctl 0).pc = 1 := by
    have h1 : ((M.init r28).ctl 0).pc = (M.code r28).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r28_declPrintable r28_textOk r28_ne 0 (by
      simp only [r28D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r28).instr 1 = some (.const 0 1) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r28_textOk r28_ne (i := 0)
      (s := .const (.num 0) 1) (by simp only [r28S, List.getElem?_cons_zero])
    simpa only [r28, elaborateStmt, elaborateOperand,
      show r28D.length + 0 = 1 from rfl] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, -, -, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r28) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 2 := by
    simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hreg01 : (v1.ctl 0).reg 0 = 1 := by
    have h1 := hreg1 0
    simpa only [↓reduceIte,
      show (1 : Nat) % 2 ^ 64 = 1 from Nat.mod_eq_of_lt (by omega)] using h1
  have hinstr1 : (M.code r28).instr (v1.ctl 0).pc = some (.send 0 1 0 0 false none) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r28_textOk r28_ne (i := 1)
      (s := .send (.num 0) (.num 1) 0 0 false none)
      (by simp only [r28S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r28, elaborateStmt, elaborateOperand, Option.map_none,
      show r28D.length + 1 = 2 from rfl] using h0
  have hexec1 : ∃ l, Exec h v1.ref 0 ((v1.ctl 0).atJoin (M.code r28))
      (h.dur (.send 0 1 0 0 false none) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.send 0 1 0 0 false none)))
      v1.wallTimeline (.send 0 1 0 0 false none)
      (some (.send 0
        ⟨1, joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r28)).lab 0))
          (((v1.ctl 0).atJoin (M.code r28)).lab 1))
          (((v1.ctl 0).atJoin (M.code r28)).ctlLab),
        (((v1.ctl 0).atJoin (M.code r28)).reg 1)⟩ 0 false none)) l := by
    have h0 := Exec.send (hw := h) (s := v1.ref) (c := 0)
      (l := (v1.ctl 0).atJoin (M.code r28))
      (d := h.dur (.send 0 1 0 0 false none) (v1.uarch (h.timingCell (v1.ref.dom 0)))
        (ctlView (v1.ctl 0) (.send 0 1 0 0 false none)))
      (tl := v1.wallTimeline) 0 1 0 0 false none
    have hregL : ((v1.ctl 0).atJoin (M.code r28)).reg 0 = 1 :=
      (ctl_atJoin_fields hctl1 (M.code r28)).2.1 0 |>.trans hreg01
    simp only [hregL, Bool.false_and, ↓reduceIte, authMsg] at h0
    exact ⟨_, h0⟩
  obtain ⟨l2, hexec1⟩ := hexec1
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  obtain ⟨v2, hstep2, -, -, -⟩ := act_from (M := M) (p := r28) (h := h)
    (u := v1) (c := 0) (instr := .send 0 1 0 0 false none)
    (r := some (.send 0
      ⟨1, joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r28)).lab 0))
        (((v1.ctl 0).atJoin (M.code r28)).lab 1))
        (((v1.ctl 0).atJoin (M.code r28)).ctlLab),
      (((v1.ctl 0).atJoin (M.code r28)).reg 1)⟩ 0 false none))
    (l := l2)
    (not_codeFinal_of hstart1 hend1 hout0) hout0 hstart1 hend1 hinstr1 hexec1
  refine ⟨r28, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r28_wellFormed, rowsHold_printHeader hE r28_declPrintable r28_textOk r28_ne hplat
      hblind hholds hrow hos, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), _, v2,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)), ?_⟩
  intro hg
  have h28 : ProtocolsKept (M.decl r28).protocol (emitted CEv.emit _) := hg
  have hproto : (M.decl r28).protocol 0 = some [(0, 0, 1)] := by
    show (Decl.ofText (printTextOf r28D r28S)).protocol 0 = some [(0, 0, 1)]
    rw [decl_protocol_printTextOf r28_declPrintable r28_textOk r28_ne]
    rfl
  have hwalk := (h28 0 [(0, 0, 1)] hproto).1
  have hsent : sentOn 0 (emitted CEv.emit
      [some (.act 0 none false
          (h.dur (.const 0 1) ((M.init r28).uarch (h.timingCell ((M.init r28).ref.dom 0)))
            (ctlView ((M.init r28).ctl 0) (.const 0 1))) cell1 w1 false),
        some (.act 0 (some (.send 0
          ⟨1, joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r28)).lab 0))
            (((v1.ctl 0).atJoin (M.code r28)).lab 1))
            (((v1.ctl 0).atJoin (M.code r28)).ctlLab),
          (((v1.ctl 0).atJoin (M.code r28)).reg 1)⟩ 0 false none))
          (visibleTo v1.ref (some (.send 0
            ⟨1, joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r28)).lab 0))
              (((v1.ctl 0).atJoin (M.code r28)).lab 1))
              (((v1.ctl 0).atJoin (M.code r28)).ctlLab),
            (((v1.ctl 0).atJoin (M.code r28)).reg 1)⟩ 0 false none)))
          (h.dur (.send 0 1 0 0 false none) (v1.uarch (h.timingCell (v1.ref.dom 0)))
            (ctlView (v1.ctl 0) (.send 0 1 0 0 false none)))
          (h.timingCell (v1.ref.dom 0))
          (h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.send 0 1 0 0 false none)
            (touchOf (v1.ctl 0) l2 (.send 0 1 0 0 false none)))
          (Instr.send 0 1 0 0 false none).readsArrival)]) = [some 1] := by
    show sentOn 0 [.tick 0 (h.dur (.const 0 1) ((M.init r28).uarch
          (h.timingCell ((M.init r28).ref.dom 0)))
          (ctlView ((M.init r28).ctl 0) (.const 0 1))) false,
        .touch 0 cell1 w1,
        .send 0 ⟨1, joinLabel (joinLabel (joinLabel 0 (((v1.ctl 0).atJoin (M.code r28)).lab 0))
            (((v1.ctl 0).atJoin (M.code r28)).lab 1))
            (((v1.ctl 0).atJoin (M.code r28)).ctlLab),
          (((v1.ctl 0).atJoin (M.code r28)).reg 1)⟩ 0 false none,
        .tick 0 (h.dur (.send 0 1 0 0 false none) (v1.uarch (h.timingCell (v1.ref.dom 0)))
          (ctlView (v1.ctl 0) (.send 0 1 0 0 false none)))
          (Instr.send 0 1 0 0 false none).readsArrival,
        .touch 0 (h.timingCell (v1.ref.dom 0))
          (h.touch (v1.uarch (h.timingCell (v1.ref.dom 0))) (.send 0 1 0 0 false none)
            (touchOf (v1.ctl 0) l2 (.send 0 1 0 0 false none)))] = [some 1]
    rfl
  rw [hsent] at hwalk
  cases hwalk with
  | step hmem _ =>
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    obtain ⟨-, h10, -⟩ := hmem
    cases h10

/-- The header of the reach refuter: context `0` sends on channel `1` and asks
    question `0` only. -/
def r29D : List DeclLine := [.sends 0 [1], .asks 0 [0]]

/-- Its body: one send on channel `0`. -/
def r29S : List Stmt := [.send (.num 0) (.num 0) 0 0 false none, .stop]

/-- The reach refuter text. -/
def r29 : String := printTextOf r29D r29S

theorem r29_ne : r29D.length + r29S.length ≠ 0 := by
  simp only [r29D, r29S, List.length_cons, List.length_nil]; omega

theorem r29_declPrintable : ∀ d ∈ r29D, DeclPrintable d := by
  intro d hd
  simp only [r29D, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> exact True.intro

theorem r29_textOk : ∀ s ∈ r29S, StmtTextOk s := by
  intro s hs
  simp only [r29S, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_send_none
  · exact stmtTextOk_stop

theorem r29_decls : DeclsWellFormed r29 := by
  refine declsWellFormed_printTextOf r29_declPrintable r29_textOk r29_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨fun h =>
      absurd (congrArg Prod.fst (List.mem_singleton.mp h)) (by omega),
      List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩)
    ?_ ?_
    (fun c => by
      constructor
      · rintro ⟨cs, hcs⟩
        have h2 := List.mem_cons.mp hcs
        rcases h2 with h | h
        · injection h with hc _
          subst hc
          exact ⟨[0], by simp_all only [r29D,
          List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
          and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
          true_or]⟩
        · have h3 := List.mem_singleton.mp h
          cases h3
      · rintro ⟨qs, hqs⟩
        have h2 := List.mem_cons.mp hqs
        rcases h2 with h | h
        · cases h
        · have h3 := List.mem_singleton.mp h
          injection h3 with hc _
          subst hc
          exact ⟨[1], by simp_all only [r29D,
          List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
          and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
          true_or]⟩)
    (fun s hs => declareLine_printStmt (r29_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r29D, r29S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.sends.injEq, DeclLine.asks.injEq] <;>
      first | omega | exact Iff.rfl | (simp only [domain_eq_nat]; omega) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512⟩ |
        (refine ⟨?_, ?_⟩ <;> (repeat intro) <;>
          first | omega | (subst_vars; simp only [domain_eq_nat, ctx_eq_nat]; omega) |
          (simp only [domain_eq_nat, ctx_eq_nat]; omega)) |
        exact ⟨lt_of_lt_of_le (by omega) pow64_ge_512,
          lt_of_lt_of_le (by omega) pow64_ge_512,
          by have h512 := pow64_ge_512; omega⟩ |
        (have h512 := pow64_ge_512; omega))

theorem r29_wellFormed : WellFormedText r29 := by
  refine wellFormedText_printTextOf r29_declPrintable r29_textOk r29_ne r29_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    simp only [r29S, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rcases hst with h | ⟨r, h⟩ <;> cases h
    · rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r29D, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with h | h <;> cases h

/-- NV:228 index `29` (`ReachKept`): channel `0` is outside the declared reach
    `[1]` of context `0`. -/
theorem k3m1_nv228_j29 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r29 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
      h.cpuFaults = false ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 29 True := by
  obtain ⟨h, hplat, _, _, _, hblind, _, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r29, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r29 = [] := by
      show rowsOfText (printTextOf r29D r29S) = []
      rw [rowsOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
      simp only [r29D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r29 = 0 := by
    show osOfText (printTextOf r29D r29S) = 0
    rw [osOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hrowsH : M.rowsHold r29 h :=
    rowsHold_printHeader hE r29_declPrintable r29_textOk r29_ne hplat hblind
      hholds hrow hos
  have hout0 : (M.decl r29).outside 0 = false := by
    show (Decl.ofText (printTextOf r29D r29S)).outside 0 = false
    rw [decl_outside_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hcode : M.code r29 = elaborateText r29 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r29D r29S) = []
      rw [devicesOfText_printTextOf r29_declPrintable r29_textOk r29_ne]
      rfl)
  have hpc0 : ((M.init r29).ctl 0).pc = 2 := by
    have h1 : ((M.init r29).ctl 0).pc = (M.code r29).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r29_declPrintable r29_textOk r29_ne 0 (by
      simp only [r29D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r29).instr ((M.init r29).ctl 0).pc =
      some (.send 0 0 0 0 false none) := by
    rw [hpc0, hcode]
    have h0 := elaborateText_printTextOf_instr r29_textOk r29_ne (i := 0)
      (s := .send (.num 0) (.num 0) 0 0 false none)
      (by simp only [r29S, List.getElem?_cons_zero])
    simpa only [r29, elaborateStmt, elaborateOperand, Option.map_none,
      show r29D.length + 0 = 2 from rfl] using h0
  have hexec0 : Exec h (M.init r29).ref 0 (((M.init r29).ctl 0).atJoin (M.code r29))
      (h.dur (.send 0 0 0 0 false none)
        ((M.init r29).uarch (h.timingCell ((M.init r29).ref.dom 0)))
        (ctlView ((M.init r29).ctl 0) (.send 0 0 0 0 false none)))
      (M.init r29).wallTimeline (.send 0 0 0 0 false none)
      (some (.send 0 ⟨0, 0, 0⟩ 0 false none))
      ((((M.init r29).ctl 0).atJoin (M.code r29)).next) := by
    have h0 := Exec.send (hw := h) (s := (M.init r29).ref) (c := 0)
      (l := ((M.init r29).ctl 0).atJoin (M.code r29))
      (d := h.dur (.send 0 0 0 0 false none)
        ((M.init r29).uarch (h.timingCell ((M.init r29).ref.dom 0)))
        (ctlView ((M.init r29).ctl 0) (.send 0 0 0 0 false none)))
      (tl := (M.init r29).wallTimeline) 0 0 0 0 false none
    obtain ⟨-, hreg, -, -, hlab, hrel, -, -, hctlLab, -⟩ :=
      init_atJoin_fields (M := M) (p := r29) 0
    simp only [hreg, hlab, hrel, hctlLab, Bool.false_and, ↓reduceIte, authMsg,
      joinLabel_zero_right, joinLabel_zero_left] at h0
    exact h0
  obtain ⟨v, hstep, -, -, -⟩ := act_from (M := M) (p := r29) (h := h)
    (u := M.init r29) (c := 0) (instr := .send 0 0 0 0 false none)
    (r := some (.send 0 ⟨0, 0, 0⟩ 0 false none))
    (l := (((M.init r29).ctl 0).atJoin (M.code r29)).next)
    (not_codeFinal_of rfl rfl hout0) hout0 rfl rfl hinstr0 hexec0
  refine ⟨r29, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r29_wellFormed, hrowsH, (hholds 3 List.mem_cons_self),
    (hholds 7 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), _, v,
    ReachesBy.cons _ hstep (ReachesBy.refl v), ?_⟩
  intro hg
  have h29 : ReachKept { (M.decl r29) with
      outside := fun c => (M.decl r29).outside c || deviceCtx r29 c }
      (M.start r29) (emitted CEv.emit _) := hg
  have h0 : ∀ r, (M.decl r29).reach 0 = some r → (0 : Nat) ∈ r.1 :=
    h29 0 (.send 0 ⟨0, 0, 0⟩ 0 false none) (by rfl)
  have hreach : (M.decl r29).reach 0 = some ([1], [0]) := by
    show (Decl.ofText (printTextOf r29D r29S)).reach 0 = some ([1], [0])
    rw [decl_reach_printTextOf r29_declPrintable r29_textOk r29_ne]
    rfl
  have hmem := h0 ([1], [0]) hreach
  exact absurd hmem (by simp only [List.mem_singleton]; omega)

end Gabbro.Core.Goal.M1.RefAB
