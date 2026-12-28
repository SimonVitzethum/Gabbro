module

public import Core.Trusted.Proofs.Satisfied.Raise.Text

/-
  The first part of the run: the driver makes its pages, asks the timer and starts it.
-/

public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-- What the driver has done before it starts the timer. -/
theorem tick_asked {code : Code} {decl : Decl} (D : Ticks code decl) (h : Hw) (hP : h.pool = none) (blind : Bool)
    (lvl rev : Nat → Nat) (dom : Ctx → Domain) (hd : dom 0 = 0) :
    ∃ es u, ReachesBy (CStep code decl (goodHw h blind lvl rev)) (codeInit code dom) es u ∧ ∃ s0 s1 s2 s3 e,
      emitted CEv.emit es = askRun s0 s1 s2 s3 e ∧ Asked e u ∧
      e.ctx = 0 ∧ (e.kind = .write ∧ e.exch = none) ∧ e.loc = 0 ∧ e.order = .beforeDevice ∧ e.part = {} := by
  have runs : ∀ {u : CSys}, u.ref.started 0 = true → u.ref.ended 0 = false → ¬ CodeFinal decl u :=
    fun h1 h2 hf => Bool.false_ne_true (h2.symm.trans (hf 0 h1 D.program.1))
  have hi : codeInit code dom = ⟨State.empty (upd dom 0 0) none, upd (upd (Ctl.init code) 0
      { pc := 0, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
        rel := fun _ => false }) 1
      { pc := 2 ^ 40, reg := fun _ => 0, cap := fun _ => noCap, msg := fun _ => none, lab := fun _ => 0,
        rel := fun _ => false }, fun _ => 0, []⟩ := by
    have hdom : upd dom 0 0 = dom := funext fun c => by
      by_cases hc : c = 0
      · subst hc
        exact (if_pos rfl).trans hd.symm
      · exact if_neg hc
    rw [hdom]
    refine congrArg (fun f => (⟨State.empty dom none, f, fun _ => 0, []⟩ : CSys)) (funext fun c => ?_)
    by_cases h1 : c = 1
    · subst h1
      show Ctl.init code 1 = if (1 : Ctx) = 1 then _ else _
      rw [if_pos rfl, Ctl.init, D.entry.2]
    · show Ctl.init code c = if c = 1 then _ else if c = 0 then _ else _
      rw [if_neg h1]
      by_cases hc : c = 0
      · subst hc
        rw [if_pos rfl, Ctl.init, D.entry.1]
      · rw [if_neg hc]
  rw [hi]
  refine ⟨_, _, .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 0 (by omega)) (.const 0 1)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 1 (by omega))
      (.allocP 0 1 0 0 registers 0 Nat.one_pos rfl (fun _ _ h => by cases h) (fun _ h => by cases h) ?end0
        (fun _ _ h => by cases h) fun _ h => nomatch hP.symm.trans h)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 2 (by omega)) (.branchTaken 1 4 nofun)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 4 (by omega))
      (.allocP 1 1 0 0 registers 512 Nat.one_pos (Nat.mod_self 512) ?apart (fun _ h => by cases h) ?end1
        (fun _ _ h => by cases h) fun _ h => nomatch hP.symm.trans h)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 5 (by omega)) (.branchTaken 1 8 nofun)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 8 (by omega)) (.share 1 0)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 9 (by omega)) (.share 0 0)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 10 (by omega)) (.const 2 2)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 11 (by omega)) (.const 3 0)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 12 (by omega))
      (.store 0 3 2 .beforeDevice 0 1 none)) <|
    .cons _ (.act (c := 0) (runs rfl rfl) D.program.1 rfl rfl (D.starts 13 (by omega)) (.spawn 1 0 1)) (.refl _), ?rest⟩
  case end0 =>
    show 0 + 1 * 512 ≤ 2 ^ 64
    omega
  case apart =>
    intro b cell h _
    by_cases hb : b = 0
    · subst hb
      have hs : cell.size = 1 * 512 := by
        cases h
        rfl
      exact .inl (by rw [hs])
    · have h' : (if b = 0 then _ else none) = some cell := h
      rw [if_neg hb] at h'
      cases h'
  case end1 =>
    show 512 + 1 * 512 ≤ 2 ^ 64
    omega
  case rest =>
    exact ⟨_, _, _, _, _, emitted_step rfl <| emitted_step rfl <| emitted_step rfl <| emitted_step rfl <|
      emitted_step rfl <| emitted_step rfl <| emitted_step rfl <| emitted_step rfl <|
      emitted_step rfl <| emitted_step rfl <| emitted_step rfl <| rfl,
      ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

end Gabbro.Core.Goal
