module

public import Core.Trusted.Proofs.K3.Goal.Ac.Out.OutRefA

@[expose] public section

namespace Gabbro.Core.Goal.M1.Ac

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The instructions of `p_out` under the elaboration, the acting-step forms of a
  free-start step at `p_out`, the steps such a run may emit, and the label of a
  program cell's handle.
-/

theorem out_instr9 : (elaborateText p_out).instr 9 = some (.const 3 1) := by
  have h := pOut_code 0 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr10 : (elaborateText p_out).instr 10 = some (.allocP 1 9 3 0 0) := by
  have h := pOut_code 1 (.allocP (.num 1) (.num 9) (.num 3) 0 0) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr11 : (elaborateText p_out).instr 11 = some (.branch 9 13) := by
  have h := pOut_code 2 (.branch (.num 9) 13) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr12 : (elaborateText p_out).instr 12 = some (.jump 25) := by
  have h := pOut_code 3 (.jump 25) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr13 : (elaborateText p_out).instr 13 = some (.const 0 0) := by
  have h := pOut_code 4 (.const (.num 0) 0) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr14 : (elaborateText p_out).instr 14 = some (.const 2 7) := by
  have h := pOut_code 5 (.const (.num 2) 7) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr15 : (elaborateText p_out).instr 15 =
    some (.store 1 0 2 .sc 0 1 none) := by
  have h := pOut_code 6 (.store (.num 1) (.num 0) (.num 2) .sc 0 1 none) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand, Option.map_none] using h

theorem out_instr16 : (elaborateText p_out).instr 16 = some (.const 3 1) := by
  have h := pOut_code 7 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr17 : (elaborateText p_out).instr 17 = some (.grant 1 3 none) := by
  have h := pOut_code 8 (.grant (.num 1) (.num 3) none) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand, Option.map_none] using h

theorem out_instr18 : (elaborateText p_out).instr 18 = some (.const 3 1) := by
  have h := pOut_code 9 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr19 : (elaborateText p_out).instr 19 = some (.allocP 1 9 3 0 0) := by
  have h := pOut_code 10 (.allocP (.num 1) (.num 9) (.num 3) 0 0) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr20 : (elaborateText p_out).instr 20 = some (.branch 9 22) := by
  have h := pOut_code 11 (.branch (.num 9) 22) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr21 : (elaborateText p_out).instr 21 = some (.jump 25) := by
  have h := pOut_code 12 (.jump 25) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr22 : (elaborateText p_out).instr 22 = some (.const 3 1) := by
  have h := pOut_code 13 (.const (.num 3) 1) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr23 : (elaborateText p_out).instr 23 = some (.share 1 3) := by
  have h := pOut_code 14 (.share (.num 1) (.num 3)) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr24 : (elaborateText p_out).instr 24 = some (.revoke 1) := by
  have h := pOut_code 15 (.revoke (.num 1)) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

theorem out_instr25 : (elaborateText p_out).instr 25 =
    some (.send 0 0 0 0 false none) := by
  have h := pOut_code 16 (.send (.num 0) (.num 0) 0 0 false none) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand, Option.map_none] using h

theorem out_instr26 : (elaborateText p_out).instr 26 = some (.jump 25) := by
  have h := pOut_code 17 (.jump 25) rfl
  simpa only [Nat.reduceAdd, pOutD, List.length_cons, List.length_nil, elaborateStmt,
    elaborateOperand] using h

/-- The label of the handle of a live program cell of `p_out` is the cell label `0`. -/
theorem cellLabel_progCell {hw : Hw} {s : State} {b g : Nat}
    (h : ProgCell hw s b g) : cellLabel s ⟨b, g, true⟩ = 0 := by
  obtain ⟨cell, hcells, hstate, hgen, -, -, hlab, -, -, -, -, -, -⟩ := h
  unfold cellLabel
  rw [hcells]
  dsimp only
  rw [if_pos ⟨hgen, by rw [hstate]; intro hh; cases hh⟩]
  exact hlab

/-- The acting forms of a free-start step at `p_out`: context `0` runs its body, the
    outside may access, receive, flush, preempt `1 → 0`, allocate, grant and share. -/
def OutEvForm (hw : Hw) (u : CSys) (e : Option CEv) : Prop :=
  (∃ d cell w vv rd, e = some (.act 0 none vv d cell w rd)) ∨
  (∃ b d cell w vv rd, e = some (.act 0 (some (.alloc 0 b hw.pageWords 0 .data 0 d
      (rawLayout hw.pageWords) false 0)) vv d cell w rd) ∧
    ((u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 19) ∧
    (∀ b' cell, u.ref.cells b' = some cell → cell.state ≠ .freed →
      b' + cell.size ≤ b ∨ b + hw.pageWords ≤ b') ∧
    (∀ cell, u.ref.cells b = some cell → cell.state = .freed) ∧
    b % hw.pageWords = 0 ∧ b + hw.pageWords ≤ 2 ^ 64) ∨
  (∃ d cell w vv rd, e = some (.act 0 (some (.allocFail 0 hw.pageWords 0 .data 0 d
      (rawLayout hw.pageWords) false)) vv d cell w rd) ∧
    ((u.ctl 0).pc = 10 ∨ (u.ctl 0).pc = 19)) ∨
  (∃ b g d cell w vv rd, e = some (.act 0 (some (.access 0 ⟨b, g, true⟩
      ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d)) vv d cell w rd) ∧
    (u.ctl 0).pc = 15 ∧ (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ ProgCell hw u.ref b g ∧
    (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∨
  (∃ b g shp d cell w vv rd, e = some (.act 0 (some (.grant 0 1 ⟨b, g, true⟩ none shp))
      vv d cell w rd) ∧ (u.ctl 0).pc = 17 ∧ shp = 0 ∧
    (∃ cell, u.ref.cells b = some cell ∧ cell.gen = g ∧ cell.state = .live) ∧
    (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∨
  (∃ b g shp d cell w vv rd, e = some (.act 0 (some (.share 0 1 ⟨b, g, true⟩ shp))
      vv d cell w rd) ∧ (u.ctl 0).pc = 23 ∧ shp = 0 ∧
    (∃ cell, u.ref.cells b = some cell ∧ cell.gen = g ∧ cell.state = .live) ∧
    (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∨
  (∃ b g shp d cell w vv rd, e = some (.act 0 (some (.revoke 0 ⟨b, g, true⟩ shp)) vv d cell w rd) ∧
    (u.ctl 0).pc = 24 ∧ shp = 0 ∧
    (∃ cell, u.ref.cells b = some cell ∧ cell.gen = g ∧ cell.state = .live) ∧
    (u.ctl 0).cap 1 = ⟨b, g, true⟩ ∧ (⟨b, g, true⟩ : Cap) ∈ u.ref.held 0) ∨
  (∃ q d cell w vv rd, e = some (.act 0 (some (.send 0 ⟨q, 0, q⟩ 0 false none))
      vv d cell w rd) ∧ (u.ctl 0).pc = 25 ∧ (u.ctl 0).reg 0 = q) ∨
  (∃ cap ev, e = some (.env (.access 1 cap ev none 0)) ∧ ev.ctx = 1 ∧ ev.label = 0 ∧
    ev.value < 2 ^ 64 ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧
    ev.rf = none ∧ cap.write = true) ∨
  (∃ m, e = some (.env (.recv 0 m)) ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  (∃ loc gen, e = some (.env (.flushDev 1 loc gen))) ∨
  ((∃ shp, e = some (.env (.preempt 1 0 shp)) ∧ shp = 0) ∧ hw.noSignals = false) ∨
  (∃ base size pup, e = some (.env (.alloc 1 base size 0 .data pup 0 (rawLayout size)
      false 0)) ∧ 0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧
    base + size ≤ 2 ^ 64 ∧
    (∀ b' cell, u.ref.cells b' = some cell → cell.state ≠ .freed →
      b' + cell.size ≤ base ∨ base + size ≤ b') ∧
    (∀ cell, u.ref.cells base = some cell → cell.state = .freed)) ∨
  (∃ dd cap, e = some (.env (.grant 1 dd cap none 0)) ∧ dd ≠ 1 ∧ cap.write = true ∧
    Usable u.ref 1 cap) ∨
  (∃ dd cap, e = some (.env (.share 1 dd cap 0)) ∧ dd ≠ 1 ∧ cap.write = true ∧
    Usable u.ref 1 cap) ∨
  e = some (.env .crash) ∨ (∃ l, e = some (.env (.writeBack l))) ∨
  (∃ pc n cell w sc ds, e = some (.spec 0 pc n cell w sc ds) ∧ (u.ctl 0).pc = pc) ∨
  ∃ cell w, e = some (.noise cell w)

/-- The steps a free-start run of `p_out` emits. -/
def AllowedOutFree (hw : Hw) (r : Step) : Prop :=
  (∃ b d, r = .alloc 0 b hw.pageWords 0 .data 0 d (rawLayout hw.pageWords) false 0) ∨
  (∃ d, r = .allocFail 0 hw.pageWords 0 .data 0 d (rawLayout hw.pageWords) false) ∨
  (∃ b g d, r = .access 0 ⟨b, g, true⟩ ⟨0, .write, b, .sc, 7, none, 1, 0, 0⟩ none d) ∨
  (∃ b g, r = .grant 0 1 ⟨b, g, true⟩ none 0) ∨
  (∃ b g, r = .share 0 1 ⟨b, g, true⟩ 0) ∨
  (∃ b g shp, r = .revoke 0 ⟨b, g, true⟩ shp) ∨
  (∃ q, r = .send 0 ⟨q, 0, q⟩ 0 false none) ∨
  (∃ cap ev, r = .access 1 cap ev none 0 ∧ ev.ctx = 1 ∧ ev.label = 0 ∧
    ev.value < 2 ^ 64 ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧
    ev.rf = none ∧ cap.write = true) ∨
  (∃ m, r = .recv 0 m ∧ m.label = 0 ∧ m.payload < 2 ^ 64) ∨
  (∃ loc gen, r = .flushDev 1 loc gen) ∨
  ((∃ shp, r = .preempt 1 0 shp) ∧ hw.noSignals = false) ∨
  (∃ base size pup, r = .alloc 1 base size 0 .data pup 0 (rawLayout size) false 0 ∧
    0 < size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧
    base + size ≤ 2 ^ 64) ∨
  (∃ dd cap, r = .grant 1 dd cap none 0 ∧ dd ≠ 1 ∧ cap.write = true) ∨
  (∃ dd cap, r = .share 1 dd cap 0 ∧ dd ≠ 1 ∧ cap.write = true) ∨
  (∃ d rd, r = .tick 0 d rd) ∨ (∃ cell w, r = .touch 0 cell w) ∨ r = .crash ∨
  (∃ l, r = .writeBack l) ∨
  (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨
  ∃ cell w, r = .noise cell w

/-- The steps a classified free-start event at `p_out` emits are allowed steps. -/
theorem out_allowed_emit {hw : Hw} {u : CSys} {e : Option CEv} (he : OutEvForm hw u e) :
    ∀ st ∈ CEv.emit e, AllowedOutFree hw st := by
  intro st hst
  rcases he with (⟨d, cell, w, vv, rd, rfl⟩ | ⟨b, d, cell, w, vv, rd, rfl, -, -, -, -, -⟩ |
    ⟨d, cell, w, vv, rd, rfl, -⟩ | ⟨b, g, d, cell, w, vv, rd, rfl, -, -, -, -⟩ |
    ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, -, -, -⟩ |
    ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, -, -, -⟩ |
    ⟨b, g, shp, d, cell, w, vv, rd, rfl, -, hshp, -, -, -⟩ | ⟨q, d, cell, w, vv, rd, rfl, -, -⟩ |
    ⟨cap, ev, rfl, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨m, rfl, h1, h2⟩ |
    ⟨loc, gen, rfl⟩ | ⟨⟨shp, rfl, -⟩, hsig⟩ | ⟨base, size, pup, rfl, h1, h2, h3, h4, -, -⟩ |
    ⟨dd, cap, rfl, h1, h2, -⟩ | ⟨dd, cap, rfl, h1, h2, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩) <;>
    simp only [CEv.emit, Option.toList_some, Option.toList_none, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hst
  · rcases hst with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inl ⟨b, d, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨d, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨b, g, d, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · subst hshp
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · subst hshp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, g, shp, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨d, rd, rfl⟩))))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cell, w, rfl⟩)))))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cap, ev, rfl, h1, h2,
      h3, h4, h5, h6, h7⟩)))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, rfl, h1,
      h2⟩))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨loc, gen, rfl⟩)))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨⟨_, rfl⟩, hsig⟩))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl ⟨base, size, pup, rfl, h1, h2, h3, h4⟩)))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, cap, rfl, h1, h2⟩))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dd, cap, rfl, h1, h2⟩)))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩)))))))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pc, n, cell, w, sc, ds,
        rfl⟩))))))))))))))))))
  · rcases hst with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨cell, w, rfl⟩))))))))))))))))))
end Gabbro.Core.Goal.M1.Ac
