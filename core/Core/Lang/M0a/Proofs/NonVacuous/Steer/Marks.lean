module

public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Base

/-
  Legs of the list of a run on S that fail at one or two marks: a fault sends the first thread to an instruction that
  carries a mark, and the mark stands without what it needs. Each lemma holds for the image of any text with such an
  instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- An instruction that only moves a number stands at `a` with the mark `o`. -/
structure AtMark (img : S.SImage) (a : Nat) (o : S.SOp) : Prop where
  code : ∃ d w, img.code a = some (.movRI d w) ∧ (S.SInstr.movRI d w).encodable = true
  mark : img.ann a = some o
  near : a < 2 ^ 64

section

variable {p : String} {a b : Nat} {r : S.GReg} {v : Nat}

theorem steer_memSafe (L : Driven p) : SRefuted 0 :=
  .of_inner L (tr := [(_, .hwFlip 18 0)]) (.cons (.hwFlip (.inr ⟨rfl, rfl⟩)) (.nil _)) rfl fun h =>
    (show S.MemSafe _ _ from h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 _ _ _ rfl

theorem steer_cryptoHygiene (L : Driven p) : SRefuted 14 :=
  .of_inner L (tr := [(_, .fork)]) (.cons (.fork rfl) (.nil _)) rfl fun h =>
    (show S.CryptoHygiene _ _ from h).2.2.2.2.2.2.2.2.2.2.2.2 0 _ rfl

/-- The first thread of a run of the text, before its first step. -/
abbrev first (p : String) : S.Thread := S.Thread.start (textHost p).startRegs (textHost p).startFlags

/-- One visit of a marked instruction, from the start. -/
theorem visit (p : String) {o : S.SOp} (M : AtMark (stage.simage p) a o) (r : S.GReg) (hv : v < 2 ^ 64) :
    ∃ s t, On s t (a + 1) ∧ t.buf = [] ∧ t.entry = (0, 0) ∧
      S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p))
        [(S.SState.start (textHost p), .glitchPc 0 r v a flat),
          (putT (S.SState.start (textHost p)) (jumped (first p) r v a), .exec 0 a)] s := by
  obtain ⟨d, w, hc, he⟩ := M.code
  have U := (on_start (textHost p)).jumped r v a
  exact ⟨_, _, U.moved d w, rfl, rfl, .cons ((on_start _).jump r hv M.near) (.cons (U.move hc he) (.nil _))⟩

/-- What the mark of the visit says. -/
theorem visit_op {o : S.SOp} (M : AtMark (stage.simage p) a o) (s₀ s : S.SState) (t : S.Thread)
    (rest : S.STrace) (e : S.SEv) : S.STrace.op ((s₀, e) :: (putT s t, .exec 0 a) :: rest) (stage.simage p) 1 =
      some (o.read t) :=
  (op_exec (t := t) rfl rfl).trans (by rw [M.mark]; rfl)

/-- A region of no bytes. -/
theorem steer_disjoint (L : Driven p) {base : S.GReg} {l k q : Nat} (M : AtMark (stage.simage p) a (.alloc base r l k q)) :
    SRefuted 1 := by
  obtain ⟨s, t, -, -, -, hs⟩ := visit p M r nought_word
  refine .of_inner L hs rfl fun h => ?_
  have h1 := ((show S.Disjoint _ _ from h).1 1 _ _ _ ⟨_, _, _, visit_op M _ _ _ _ _⟩).1.1
  rw [show (jumped (first p) r 0 a).reg r = S.word 0 from if_pos rfl] at h1
  exact Nat.lt_irrefl 0 h1

/-- A clause whose register is zero. -/
theorem steer_clausesKept (L : Driven p) (M : AtMark (stage.simage p) a (.clause r)) : SRefuted 10 := by
  obtain ⟨s, t, -, -, -, hs⟩ := visit p M r nought_word
  refine .of_inner L hs rfl fun h => ?_
  have h1 := (show S.ClausesKept _ _ from h) 1 _ (visit_op M _ _ _ _ _)
  rw [show (jumped (first p) r 0 a).reg r = S.word 0 from if_pos rfl] at h1
  cases h1

/-- The marks of a run of two steps. -/
theorem visit_marks {o : S.SOp} (M : AtMark (stage.simage p) a o) (s₀ s : S.SState) (t : S.Thread)
    {r : S.GReg} {v b : Nat} (c : Nat) :
    S.STrace.op [(s₀, .glitchPc 0 r v b flat), (putT s t, .exec 0 a)] (stage.simage p) c = none ∨
    S.STrace.op [(s₀, .glitchPc 0 r v b flat), (putT s t, .exec 0 a)] (stage.simage p) c = some (o.read t) := by
  match c with
  | 0 => exact .inl (op_fault rfl)
  | 1 => exact .inr (visit_op M _ _ _ _ _)
  | _ + 2 => exact .inl (op_none rfl)

/-- A region handed on that no step made. -/
theorem steer_confined (L : Driven p) {c₀ base : S.GReg} {keep w : Bool}
    (M : AtMark (stage.simage p) a (.give c₀ base keep w)) : SRefuted 5 := by
  obtain ⟨s, t, -, -, -, hs⟩ := visit p M .rax nought_word
  refine .of_inner L hs rfl fun h => ?_
  obtain ⟨-, ⟨c, _, _, ⟨_, _, _, h1⟩, _⟩, _⟩ :=
    (show S.Confined _ _ _ from h).2.1 1 0 _ _ _ _ rfl (visit_op M _ _ _ _ _)
  rcases visit_marks M _ _ _ c with h2 | h2 <;> rw [h1] at h2 <;> cases h2

/-- Two visits of one marked instruction, from the start. -/
theorem visits (p : String) {o : S.SOp} (M : AtMark (stage.simage p) a o) (r : S.GReg) (hv : v < 2 ^ 64) :
    ∃ s₁ t₁ s, S.SRun (stage.simage p) (textHost p) looseHw (S.SState.start (textHost p))
        [(S.SState.start (textHost p), .glitchPc 0 r v a flat),
          (putT (S.SState.start (textHost p)) (jumped (first p) r v a), .exec 0 a),
          (s₁, .glitchPc 0 r v a flat), (putT s₁ (jumped t₁ r v a), .exec 0 a)] s ∧ t₁.entry = (0, 0) := by
  obtain ⟨d, w, hc, he⟩ := M.code
  have U := (on_start (textHost p)).jumped r v a
  have V := U.moved d w
  exact ⟨_, _, _, .cons ((on_start _).jump r hv M.near) (.cons (U.move hc he) (.cons (V.jump r hv M.near)
    (.cons ((V.jumped r v a).move hc he) (.nil _)))), rfl⟩

/-- The marks of two visits. -/
theorem visits_op {o : S.SOp} (M : AtMark (stage.simage p) a o) (s₀ s s₁ s₂ : S.SState) (t t₂ : S.Thread)
    {r : S.GReg} {v b : Nat} (c : Nat) :
    let tr : S.STrace := [(s₀, .glitchPc 0 r v b flat), (putT s t, .exec 0 a), (s₁, .glitchPc 0 r v b flat),
      (putT s₂ t₂, .exec 0 a)]
    tr.op (stage.simage p) 1 = some (o.read t) ∧ tr.op (stage.simage p) 3 = some (o.read t₂) ∧
      (c ≠ 1 → c ≠ 3 → tr.op (stage.simage p) c = none) := by
  refine ⟨visit_op M _ _ _ _ _, (op_exec (t := t₂) rfl rfl).trans (by rw [M.mark]; rfl), fun h1 h3 => ?_⟩
  match c with
  | 0 => exact op_fault rfl
  | 1 => exact absurd rfl h1
  | 2 => exact op_fault rfl
  | 3 => exact absurd rfl h3
  | _ + 4 => exact op_none rfl

/-- A lock taken twice without a release. -/
theorem steer_lockExclusive (L : Driven p) {l q : Nat} (M : AtMark (stage.simage p) a (.acquire l q)) : SRefuted 4 := by
  obtain ⟨s₁, t₁, s, hs, -⟩ := visits p M .rax nought_word
  refine .of_inner L hs rfl fun h => ?_
  have K := visits_op M (S.SState.start (textHost p)) (S.SState.start (textHost p)) s₁ s₁ (jumped (first p) .rax 0 a)
    (jumped t₁ .rax 0 a) (r := .rax) (v := 0) (b := a)
  rcases (show S.LockExclusive _ _ from h) 1 3 0 0 l q q (by omega) rfl (K 0).1 rfl (K 0).2.1 with
    ⟨c, _, h1, _⟩ | ⟨c, _, hc, hd, h1⟩
  · by_cases c1 : c = 1
    · subst c1
      rw [(K 0).1] at h1
      cases h1
    · by_cases c3 : c = 3
      · subst c3
        rw [(K 0).2.1] at h1
        cases h1
      · rw [(K c).2.2 c1 c3] at h1
        cases h1
  · obtain rfl : c = 2 := by omega
    cases h1

end

end Gabbro.Core.Lang.M0a
