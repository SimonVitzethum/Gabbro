module

public import Core.Trusted.Proofs.K3.M1.Ref.RefAB.ListsA7
public import Core.Trusted.Proofs.K3.M1.Ref.RefNamed.Common

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefAB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The memory-limit refuter over machine A (NV:228 index 16): one allocation of
  `512` words against a declared limit of `1`. The allocation step from a state
  with no cells and register `0` holding `512` is factored out for reuse by the
  leak and outside refuters.
-/

/-- Allocating `512` words at base `0` from a state with no cells, no durable
    region and register `0` holding `512`: the allocation step at base `0`, the
    handle in register `1`, and the successor reference state. -/
theorem alloc_act {M : CodeModel} {p : String} {h : Hw} {u : CSys}
    {entry label : Nat}
    (hout0 : (M.decl p).outside 0 = false)
    (hfin : ¬ CodeFinal (M.decl p) u)
    (hstart : u.ref.started 0 = true) (hend : u.ref.ended 0 = false)
    (hpc : (u.ctl 0).pc = entry) (hctl : (u.ctl 0).ctl = [])
    (hinstr : (M.code p).instr entry =
      some (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false))
    (hreg0 : ((u.ctl 0).atJoin (M.code p)).reg 0 = 512)
    (hpage : h.pageWords = 512) (hcells : u.ref.cells = fun _ => none)
    (hdurR : u.ref.durRegion = none) :
    ∃ v cell w, CStep (M.code p) (M.decl p) h u
        (some (.act 0 (some (.alloc 0 0 512 label .data 0
            (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
              (u.uarch (h.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
            (fun _ => some (0, 1)) false))
          (visibleTo u.ref (some (.alloc 0 0 512 label .data 0
            (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
              (u.uarch (h.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
            (fun _ => some (0, 1)) false)))
          (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
          cell w (Instr.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false).readsArrival)) v ∧
      (v.ctl 0).cap 1 = ⟨0, 0, true⟩ ∧ (v.ctl 0).pc = entry + 1 ∧ (v.ctl 0).ctl = [] ∧
      (∀ r, (v.ctl 0).reg r = ((u.ctl 0).atJoin (M.code p)).reg r) ∧
      (∀ r, (v.ctl 0).lab r = ((u.ctl 0).atJoin (M.code p)).lab r) ∧
      (v.ctl 0).capLab 1 = joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
        (((u.ctl 0).atJoin (M.code p)).ctlLab) ∧
      v.ref = Step.apply (Step.apply u.ref
        (.alloc 0 0 512 label .data 0
          (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
          (fun _ => some (0, 1)) false))
        (.tick 0 (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
          (Instr.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false).readsArrival) := by
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p))
      (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
      u.wallTimeline (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
      (some (.alloc 0 0 512 label .data 0
        (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
          (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
        (fun _ => some (0, 1)) false))
      ((((u.ctl 0).atJoin (M.code p)).withCap 1
        ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab 1
        (joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
          (((u.ctl 0).atJoin (M.code p)).ctlLab))) := by
    have hsize : 0 < ((u.ctl 0).atJoin (M.code p)).reg 0 := by rw [hreg0]; omega
    have hover : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ 0 ∨ 0 + ((u.ctl 0).atJoin (M.code p)).reg 0 ≤ b := by
      intro b cell hb _
      have hb' : (none : Option Cell) = some cell := by
        rw [← hb, hcells]
      cases hb'
    have hcellbase : ∀ cell, u.ref.cells 0 = some cell → cell.state = .freed := by
      intro cell hb
      have hb' : (none : Option Cell) = some cell := by
        rw [← hb, hcells]
      cases hb'
    have h0 := Exec.alloc (hw := h) (s := u.ref) (c := 0)
      (l := (u.ctl 0).atJoin (M.code p))
      (d := h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
      (tl := u.wallTimeline) 1 0 label 0 0 (fun _ => some (0, 1)) false 0
      hsize (fun _ _ => Nat.zero_mod _) hover hcellbase (by omega)
      (fun b n hb => by rw [hdurR] at hb; cases hb)
    rw [hreg0] at h0
    exact h0
  obtain ⟨v, hstep, hvctl, -, href⟩ := act_from (M := M) (p := p) (h := h)
    (u := u) (c := 0) (instr := .alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
    (r := some (.alloc 0 0 512 label .data 0
      (h.dur (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.alloc 1 0 label 0 0 (fun _ => some (0, 1)) false)))
      (fun _ => some (0, 1)) false))
    (l := ((((u.ctl 0).atJoin (M.code p)).withCap 1
      ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab 1
      (joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
        (((u.ctl 0).atJoin (M.code p)).ctlLab))))
    hfin hout0 hstart hend (by rw [hpc]; exact hinstr) hexec
  refine ⟨v, _, _, hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvctl]
    show upd ((u.ctl 0).atJoin (M.code p)).cap 1
        ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩ 1 = ⟨0, 0, true⟩
    rw [updAtSelf, hcells]
    rfl
  · rw [hvctl]
    show ((u.ctl 0).atJoin (M.code p)).pc + 1 = entry + 1
    rw [(ctl_atJoin_fields hctl (M.code p)).1, hpc]
  · rw [hvctl]
    exact (ctl_atJoin_fields hctl (M.code p)).2.2.2.2.2.2.2.2.2.1
  · intro r
    rw [hvctl]
    rfl
  · intro r
    rw [hvctl]
    rfl
  · rw [hvctl]
    show upd (((u.ctl 0).atJoin (M.code p)).withCap 1
        ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).capLab 1
        (joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
          (((u.ctl 0).atJoin (M.code p)).ctlLab)) 1 =
      joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
        (((u.ctl 0).atJoin (M.code p)).ctlLab)
    rw [updAtSelf]
  · rw [href]
    rfl

/-- Allocating `512` words at base `0` with a status register, from a state with no
    cells, no durable region and register `0` holding `512`: the allocation step at
    base `0`, the handle in register `1`, status `1` in register `st`, and the
    successor reference state. -/
theorem allocS_act {M : CodeModel} {p : String} {h : Hw} {u : CSys}
    {entry label st : Nat}
    (hout0 : (M.decl p).outside 0 = false)
    (hfin : ¬ CodeFinal (M.decl p) u)
    (hstart : u.ref.started 0 = true) (hend : u.ref.ended 0 = false)
    (hpc : (u.ctl 0).pc = entry) (hctl : (u.ctl 0).ctl = [])
    (hinstr : (M.code p).instr entry =
      some (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false))
    (hreg0 : ((u.ctl 0).atJoin (M.code p)).reg 0 = 512)
    (hpage : h.pageWords = 512) (hcells : u.ref.cells = fun _ => none)
    (hdurR : u.ref.durRegion = none) :
    ∃ v cell w, CStep (M.code p) (M.decl p) h u
        (some (.act 0 (some (.alloc 0 0 512 label .data 0
            (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
              (u.uarch (h.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
            (fun _ => some (0, 1)) false))
          (visibleTo u.ref (some (.alloc 0 0 512 label .data 0
            (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
              (u.uarch (h.timingCell (u.ref.dom 0)))
              (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
            (fun _ => some (0, 1)) false)))
          (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
          cell w (Instr.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false).readsArrival)) v ∧
      (v.ctl 0).cap 1 = ⟨0, 0, true⟩ ∧ (v.ctl 0).pc = entry + 1 ∧ (v.ctl 0).ctl = [] ∧
      (∀ r, (v.ctl 0).reg r =
        if r = st then 1 % 2 ^ 64 else ((u.ctl 0).atJoin (M.code p)).reg r) ∧
      (∀ r, (v.ctl 0).lab r =
        if r = st then joinLabel (1 <<< 64) (((u.ctl 0).atJoin (M.code p)).ctlLab)
        else ((u.ctl 0).atJoin (M.code p)).lab r) ∧
      (v.ctl 0).capLab 1 = joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
        (((u.ctl 0).atJoin (M.code p)).ctlLab) ∧
      v.ref = Step.apply (Step.apply u.ref
        (.alloc 0 0 512 label .data 0
          (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
          (fun _ => some (0, 1)) false))
        (.tick 0 (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
            (u.uarch (h.timingCell (u.ref.dom 0)))
            (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
          (Instr.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false).readsArrival) := by
  have hexec : Exec h u.ref 0 ((u.ctl 0).atJoin (M.code p))
      (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
      u.wallTimeline (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
      (some (.alloc 0 0 512 label .data 0
        (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
          (u.uarch (h.timingCell (u.ref.dom 0)))
          (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
        (fun _ => some (0, 1)) false))
      ((((((u.ctl 0).atJoin (M.code p)).withCap 1
        ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab 1
        (joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
          (((u.ctl 0).atJoin (M.code p)).ctlLab))).set st 1
        (joinLabel (1 <<< 64) (((u.ctl 0).atJoin (M.code p)).ctlLab)))) := by
    have hsize : 0 < ((u.ctl 0).atJoin (M.code p)).reg 0 := by rw [hreg0]; omega
    have hover : ∀ b cell, u.ref.cells b = some cell → cell.state ≠ .freed →
        b + cell.size ≤ 0 ∨ 0 + ((u.ctl 0).atJoin (M.code p)).reg 0 ≤ b := by
      intro b cell hb _
      have hb' : (none : Option Cell) = some cell := by
        rw [← hb, hcells]
      cases hb'
    have hcellbase : ∀ cell, u.ref.cells 0 = some cell → cell.state = .freed := by
      intro cell hb
      have hb' : (none : Option Cell) = some cell := by
        rw [← hb, hcells]
      cases hb'
    have h0 := Exec.allocS (hw := h) (s := u.ref) (c := 0)
      (l := (u.ctl 0).atJoin (M.code p))
      (d := h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
      (tl := u.wallTimeline) 1 st 0 label 0 0 (fun _ => some (0, 1)) false 0
      hsize (fun _ _ => Nat.zero_mod _) hover hcellbase (by omega)
      (fun b n hb => by rw [hdurR] at hb; cases hb)
    rw [hreg0] at h0
    exact h0
  obtain ⟨v, hstep, hvctl, -, href⟩ := act_from (M := M) (p := p) (h := h)
    (u := u) (c := 0) (instr := .allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
    (r := some (.alloc 0 0 512 label .data 0
      (h.dur (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)
        (u.uarch (h.timingCell (u.ref.dom 0)))
        (ctlView (u.ctl 0) (.allocS 1 st 0 label 0 0 (fun _ => some (0, 1)) false)))
      (fun _ => some (0, 1)) false))
    (l := ((((((u.ctl 0).atJoin (M.code p)).withCap 1
      ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).withCapLab 1
      (joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
        (((u.ctl 0).atJoin (M.code p)).ctlLab))).set st 1
      (joinLabel (1 <<< 64) (((u.ctl 0).atJoin (M.code p)).ctlLab)))))
    hfin hout0 hstart hend (by rw [hpc]; exact hinstr) hexec
  refine ⟨v, _, _, hstep, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvctl]
    show upd ((u.ctl 0).atJoin (M.code p)).cap 1
        ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩ 1 = ⟨0, 0, true⟩
    rw [updAtSelf, hcells]
    rfl
  · rw [hvctl]
    show ((u.ctl 0).atJoin (M.code p)).pc + 1 = entry + 1
    rw [(ctl_atJoin_fields hctl (M.code p)).1, hpc]
  · rw [hvctl]
    exact (ctl_atJoin_fields hctl (M.code p)).2.2.2.2.2.2.2.2.2.1
  · intro r
    rw [hvctl]
    show upd ((u.ctl 0).atJoin (M.code p)).reg st (1 % 2 ^ 64) r =
      if r = st then 1 % 2 ^ 64 else ((u.ctl 0).atJoin (M.code p)).reg r
    by_cases hr : r = st
    · subst hr
      rw [updAtSelf]
      simp only [↓reduceIte]
    · rw [updAtOther _ _ hr]
      simp only [hr, ↓reduceIte]
  · intro r
    rw [hvctl]
    show upd ((u.ctl 0).atJoin (M.code p)).lab st
        (joinLabel (1 <<< 64) (((u.ctl 0).atJoin (M.code p)).ctlLab)) r =
      if r = st then joinLabel (1 <<< 64) (((u.ctl 0).atJoin (M.code p)).ctlLab)
      else ((u.ctl 0).atJoin (M.code p)).lab r
    by_cases hr : r = st
    · subst hr
      rw [updAtSelf]
      simp only [↓reduceIte]
    · rw [updAtOther _ _ hr]
      simp only [hr, ↓reduceIte]
  · rw [hvctl]
    show upd (((u.ctl 0).atJoin (M.code p)).withCap 1
        ⟨0, (u.ref.cells 0).elim 0 fun cell => cell.gen + 1, true⟩).capLab 1
        (joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
          (((u.ctl 0).atJoin (M.code p)).ctlLab)) 1 =
      joinLabel (((u.ctl 0).atJoin (M.code p)).lab 0)
        (((u.ctl 0).atJoin (M.code p)).ctlLab)
    rw [updAtSelf]
  · rw [href]
    rfl

/-- One `AllReach` step forward: the address is the target, or the next address on
    reaches it. -/
theorem allReach_next {code : Code} {j pc q : Nat} {i : Instr}
    (h : code.AllReach j pc) (hi : code.instr pc = some i) (hq : q ∈ i.succs pc) :
    pc = j ∨ code.AllReach j q := by
  cases h with
  | here => exact Or.inl rfl
  | step _ hi' _ hall =>
    rw [hi] at hi'
    cases hi'
    exact Or.inr (hall q hq)

/-- A nearest join is the value of `joinAt` at its branch. -/
theorem code_joinAt_of_isJoin {code : Code} {b j : Nat} (h : code.IsJoin b j) :
    code.joinAt b = some j := by
  have hex : ∃ j', code.IsJoin b j' := ⟨j, h⟩
  have hch : code.IsJoin b (Classical.choose hex) := Classical.choose_spec hex
  have heq : Classical.choose hex = j :=
    le_antisymm (hch.2 j h.1) (h.2 _ hch.1)
  unfold Code.joinAt
  rw [dif_pos hex, heq]

/-- The header of the memory-limit refuter: domain `0` may hold `1` word. -/
def r16D : List DeclLine := [.memLimit 0 1]

/-- Its body: size `512`, allocate it with the status in register `2`, branch on
    the status to the stop at line `4` (on failure the branch falls through to the
    stop there as well, past the end of the body). -/
def r16S : List Stmt := [.const (.num 0) 512, .allocS (.num 1) (.num 2) (.num 0) 0 0 0 false,
  .branch (.num 2) 4, .stop]

/-- The memory-limit refuter text. -/
def r16 : String := printTextOf r16D r16S

theorem r16_ne : r16D.length + r16S.length ≠ 0 := by
  simp only [r16D, r16S, List.length_cons, List.length_nil]; omega

theorem r16_declPrintable : ∀ d ∈ r16D, DeclPrintable d := by
  intro d hd
  simp only [r16D, List.mem_singleton] at hd
  subst hd
  exact True.intro

theorem r16_textOk : ∀ s ∈ r16S, StmtTextOk s := by
  intro s hs
  have h2 := List.mem_cons.mp hs
  rcases h2 with h | h
  · subst h
    exact stmtTextOk_const
  · have h3 := List.mem_cons.mp h
    rcases h3 with h | h
    · subst h
      exact stmtTextOk_allocS
    · have h4 := List.mem_cons.mp h
      rcases h4 with h | h
      · subst h
        exact stmtTextOk_branch
      · have h5 := List.mem_singleton.mp h
        subst h5
        exact stmtTextOk_stop

theorem r16_decls : DeclsWellFormed r16 := by
  refine declsWellFormed_printTextOf r16_declPrintable r16_textOk r16_ne
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) ?_ ?_ ?_
    (fun s hs => declareLine_printStmt (r16_textOk s hs)) <;>
    ((repeat intro) <;> simp_all only [r16D, r16S,
      List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, false_or, exists_false,
      and_true, true_and, and_false, false_and, reduceCtorEq, eq_self_iff_true, or_true,
      true_or,
      DeclLine.memLimit.injEq] <;>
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

theorem r16_wellFormed : WellFormedText r16 := by
  refine wellFormedText_printTextOf r16_declPrintable r16_textOk r16_ne r16_decls (by rfl) ?_ ?_
  · intro t ht
    obtain ⟨s, hs, hst⟩ := ht
    have h2 := List.mem_cons.mp hs
    rcases h2 with h | h
    · subst h
      rcases hst with h | ⟨r, h⟩ <;> cases h
    · have h3 := List.mem_cons.mp h
      rcases h3 with h | h
      · subst h
        rcases hst with h | ⟨r, h⟩ <;> cases h
      · have h4 := List.mem_cons.mp h
        rcases h4 with h | h
        · subst h
          rcases hst with h | ⟨r, h⟩
          · cases h
          · cases h
            left
            constructor <;>
              simp only [r16D, r16S, List.length_cons, List.length_nil] <;> omega
        · have h5 := List.mem_singleton.mp h
          subst h5
          rcases hst with h | ⟨r, h⟩ <;> cases h
  · intro c l hl
    simp only [r16D, List.mem_singleton, List.not_mem_nil, or_false] at hl
    exact absurd hl (by simp only [reduceCtorEq, not_false_eq_true])

/-- NV:228 index `16` (`BoundsMet`): the `512`-word allocation exceeds the limit
    of `1`. -/
theorem k3m1_nv228_j16 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hacc : M.accepts r16 = false) :
    ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧
      ∃ es u, ReachesBy (M.step p h) (M.init p) es u ∧
        ¬ (M.AList p h es).getD 16 True := by
  obtain ⟨h, hplat, _, _, _, hblind, hpage, _, _, _, _, _, _, _, _, _, _, _, hholds⟩ :=
    refHwExists
  have hrow : ∀ i ∈ rowsOfText r16, (catalogue i).holds h := by
    intro i hi
    have h1 : rowsOfText r16 = [] := by
      show rowsOfText (printTextOf r16D r16S) = []
      rw [rowsOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
      simp only [r16D, List.filterMap_cons, List.filterMap_nil]
    rw [h1] at hi
    exact absurd hi List.not_mem_nil
  have hos : osOfText r16 = 0 := by
    show osOfText (printTextOf r16D r16S) = 0
    rw [osOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hrowsH : M.rowsHold r16 h :=
    rowsHold_printHeader hE r16_declPrintable r16_textOk r16_ne hplat hblind
      hholds hrow hos
  have hout0 : (M.decl r16).outside 0 = false := by
    show (Decl.ofText (printTextOf r16D r16S)).outside 0 = false
    rw [decl_outside_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hcode : M.code r16 = elaborateText r16 :=
    code_eq_elaborate hE (by
      show devicesOfText (printTextOf r16D r16S) = []
      rw [devicesOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
      rfl)
  have hpc0 : ((M.init r16).ctl 0).pc = 1 := by
    have h1 : ((M.init r16).ctl 0).pc = (M.code r16).entry 0 := rfl
    rw [h1, hcode]
    exact entry_printTextOf_default r16_declPrintable r16_textOk r16_ne 0 (by
      simp only [r16D, List.filterMap_cons, List.filterMap_nil, List.find?_nil])
  have hinstr0 : (M.code r16).instr 1 = some (.const 0 512) := by
    rw [hcode]
    have h0 := elaborateText_printTextOf_instr r16_textOk r16_ne (i := 0)
      (s := .const (.num 0) 512) (by simp only [r16S, List.getElem?_cons_zero])
    simpa only [r16, elaborateStmt, elaborateOperand,
      show r16D.length + 0 = 1 from rfl] using h0
  obtain ⟨v1, cell1, w1, hstep1, hpc1, hreg1, hcap1, -, -, hctl1, href1⟩ :=
    const_act_from_init (M := M) (p := r16) (h := h)
      (not_codeFinal_of rfl rfl hout0) hout0 hpc0 hinstr0
  have hpc1' : (v1.ctl 0).pc = 2 := by
    simpa only [show (1 : Nat) + 1 = 2 from rfl] using hpc1
  have hinstr1 : (M.code r16).instr (v1.ctl 0).pc =
      some (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false) := by
    rw [hpc1', hcode]
    have h0 := elaborateText_printTextOf_instr r16_textOk r16_ne (i := 1)
      (s := .allocS (.num 1) (.num 2) (.num 0) 0 0 0 false)
      (by simp only [r16S, List.getElem?_cons_succ, List.getElem?_cons_zero])
    simpa only [r16, elaborateStmt, elaborateOperand,
      show r16D.length + 1 = 2 from rfl] using h0
  have hstart1 : v1.ref.started 0 = true := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.1]
    rfl
  have hend1 : v1.ref.ended 0 = false := by
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.1]
    rfl
  have hreg01 : ((v1.ctl 0).atJoin (M.code r16)).reg 0 = 512 :=
    (ctl_atJoin_fields hctl1 (M.code r16)).2.1 0 |>.trans (by
      have h1 := hreg1 0
      simpa only [↓reduceIte,
        show (512 : Nat) % 2 ^ 64 = 512 from Nat.mod_eq_of_lt (by omega)] using h1)
  have hcells1 : v1.ref.cells = fun _ => none := by
    rw [href1, (apply_tick_fields _ 0 _ _).1]
    rfl
  have hdurn : (M.init r16).ref.durRegion = none := by
    show durableOfText (printTextOf r16D r16S) = none
    rw [durableOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hdurR1 : v1.ref.durRegion = none := by
    rw [href1]
    exact hdurn
  set d2 := h.dur (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false)
      (v1.uarch (h.timingCell (v1.ref.dom 0)))
      (ctlView (v1.ctl 0) (.allocS 1 2 0 0 0 0 (fun _ => some (0, 1)) false)) with hd2def
  obtain ⟨v2, cell2, w2, hstep2, -, -, -, -, -, -, -⟩ :=
    allocS_act (M := M) (p := r16) (h := h) (u := v1) (entry := 2) (label := 0) (st := 2)
      hout0 (not_codeFinal_of hstart1 hend1 hout0) hstart1 hend1 hpc1' hctl1
      (by have h := hinstr1; rw [hpc1'] at h; exact h) hreg01 hpage hcells1 hdurR1
  refine ⟨r16, h, by simp only [hacc, Bool.false_eq_true, not_false_eq_true],
    r16_wellFormed, hrowsH, _, v2,
    ReachesBy.cons _ hstep1 (ReachesBy.cons _ hstep2 (ReachesBy.refl v2)), ?_⟩
  intro hg
  have h16 : BoundsMet (M.decl r16) (M.start r16) (emitted CEv.emit _) := hg
  have hmem : (M.decl r16).memLimit 0 = some 1 := by
    show (Decl.ofText (printTextOf r16D r16S)).memLimit 0 = some 1
    rw [decl_memLimit_printTextOf r16_declPrintable r16_textOk r16_ne]
    rfl
  have hstate1 : (M.start r16).after
      [.tick 0 (h.dur (.const 0 512) ((M.init r16).uarch (h.timingCell ((M.init r16).ref.dom 0)))
          (ctlView ((M.init r16).ctl 0) (.const 0 512))) false,
        .touch 0 cell1 w1] = v1.ref := by
    rw [after_tick_touch]
    exact href1.symm
  have h0 : ∀ d lim, (M.decl r16).memLimit d = some lim →
      LiveWithin (Step.apply ((M.start r16).after
        [.tick 0 (h.dur (.const 0 512) ((M.init r16).uarch (h.timingCell ((M.init r16).ref.dom 0)))
            (ctlView ((M.init r16).ctl 0) (.const 0 512))) false,
          .touch 0 cell1 w1])
        (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)) d lim :=
    (h16 2 (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false) (by rfl)).1
  rw [hstate1] at h0
  have hLive := h0 0 1 hmem
  have hdom0 : v1.ref.dom 0 = 0 := by
    have h1 : (M.init r16).ref.dom 0 = 0 := by
      show domainsOfText (printTextOf r16D r16S) 0 = 0
      rw [domainsOfText_printTextOf r16_declPrintable r16_textOk r16_ne]
      rfl
    rw [href1, (apply_tick_fields _ 0 _ _).2.2.2.2.1]
    exact h1
  have hmemAll : ∀ b ∈ ([0] : List Nat),
      b ∈ (Step.apply v1.ref
        (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)).sinceStart ∧
      ∃ cell, (Step.apply v1.ref
        (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)).cells b = some cell ∧
        cell.state = .live ∧ cell.owner = 0 := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst hb
    refine ⟨?_, ⟨512, v1.ref.dom 0, (v1.ref.cells 0).elim 0 (fun c => c.gen + 1), 0, .data,
      0, .live, (fun _ => some (0, 1)), false⟩, ?_, rfl, hdom0⟩
    · rw [(apply_alloc_fields v1.ref 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false).2.2.1]
      exact List.mem_cons_self
    · rw [(apply_alloc_fields v1.ref 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false).1]
      exact updAtSelf _ _ _
  have hle := hLive [0] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) hmemAll
  have hsum : ([0].map fun b => ((Step.apply v1.ref
      (.alloc 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false)).cells b).elim 0 Cell.size).sum =
      512 := by
    rw [(apply_alloc_fields v1.ref 0 0 512 0 .data 0 d2 (fun _ => some (0, 1)) false).1]
    rfl
  rw [hsum] at hle
  exact absurd hle (show ¬ ((512 : Nat) ≤ 1) from by omega)

end Gabbro.Core.Goal.M1.RefAB
