module

public import Core.Lang.M0a.Proofs.NonVacuous.Whole.Base
public import Core.Lang.M0a.Proofs.NonVacuous.Steer.Calls

/-
  A small text without a store: it loops, and behind the loop it stops. The checker refuses it for what it declares
  (no step, one step for each answer it owes, one party that may know a secret and one that may not) and for its loop.
  Its image makes no unknown system call, works for its share, always acts the same and acts the same on all hardware
  only as long as the processor and undeclared parties leave it alone.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal
open Gabbro.Core

/-- What the text declares. -/
def spinDecls : List DeclLine := [.outside 1 1, .outside 2 0, .faults 1 none, .expected 0 0, .share 0 1, .deterministic]

/-- What it does. -/
def spinTree : KCode := .set 0 (.lit 1) (.loop 0 .done .done)

theorem spin_named : namedOk spinDecls spinTree = true := rfl

/-- The text with the header `ds`, as far as its runs need it. -/
abbrev Spins (ds : List DeclLine) (p : String) : Prop := Speaks ds spinTree p

theorem spins : Spins spinDecls (namedText spinDecls spinTree spin_named) := named_speaks _

namespace Spins

section spun

variable {ds : List DeclLine} {p : String} (T : Spins ds p)

include T

theorem runs {hw : S.SHw} {tr : S.STrace} (h : S.Runs (stage.simage p) (textHost p) hw tr) (hf : S.faultsIn tr = 0) :
    S.RunsWithin (stage.simage p) (textHost p) hw tr := by
  refine ⟨h, fun k pt h => ?_⟩
  rw [hf]
  exact Nat.zero_le _

theorem call : (stage.simage p).code 27 = some .syscall := (T.at_line rfl).1

/-- Within one step the first thread does nothing the outside sees. -/
theorem share_broken {hw : S.SHw} (hs : (stage.simage p).decl.share 0 = some 1)
    (hd : (stage.simage p).decl.domain0 0 = 0) : ¬ S.SharesKept (stage.simage p) (textHost p) hw := by
  intro h
  have h1 := h.1 [] _ 0 _ 0 1 (.nil _)
    (T.runs (runs_inner (.nil _) rfl) rfl) rfl rfl List.not_mem_nil
    hs (.inr ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), 0, T.starts, hd⟩)
  have h0 := T.at_line (a := 0) rfl
  rcases h1 with ⟨t, ht, _, hc, _⟩ | ⟨tr, s', m, hr, _, hl, _, _, _, hm, ha⟩
  · cases ht
    cases h0.1.symm.trans hc
  · match tr, m, hr, hl, hm with
    | [], _, _, _, hm => exact absurd hm (Nat.not_lt_zero _)
    | _ :: _ :: _, _, _, hl, _ => exact absurd hl (by simp only [List.length_cons]; omega)
    | [(_, e)], 0, hr, _, _ =>
      rcases ha with ⟨n, args, r, ps, he, _⟩ | ⟨t, o, _, ht, ho, _⟩
      · obtain rfl : e = .call 0 n args r ps := he
        cases hr with
        | cons h _ =>
          cases h with
          | call ht _ hc =>
            cases ht
            cases h0.1.symm.trans hc
      · cases hr with
        | cons h _ =>
          cases ht
          cases h0.2.symm.trans ho
    | [_], _ + 1, _, _, hm => exact absurd hm (by simp only [List.length_cons, List.length_nil]; omega)

end spun

section header

variable {p : String} (T : Spins spinDecls p)

include T

theorem rows : rowsOfText p = [29, 30] := by
  unfold rowsOfText
  rw [T.lines]
  rfl

theorem hard (crashes faults cpu und restores : Bool) : stage.hwOkS p (someHw crashes faults cpu und restores) := by
  refine some_ok stage T.rows ?_ _ _ _ _ _
  rw [show stage.srules.code p = _ from T.code]
  exact Nat.le_of_ble_eq_true rfl

/-- It is refused where a leg fails. -/
theorem refuted (cr fa cp un re : Bool) {j : Nat} (hf : j < 3 → fa = false)
    (hn : ¬ (sImageList (stage.simage p) (textHost p) (someHw cr fa cp un re)).getD j True) : WRefuted j :=
  .of_not _ T.well (T.hard ..) hf hn

local macro "declared" : tactic =>
  `(tactic| (unfold Decl.ofText; dsimp only; rw [T.lines]; rfl))

theorem envelope : (stage.simage p).decl.faults = some (1, none) := by
  show (Decl.ofText p).faults = _
  declared

theorem endless (c : Nat) : (stage.simage p).decl.endless c = false := by
  show (Decl.ofText p).endless c = _
  declared

theorem share : (stage.simage p).decl.share 0 = some 1 := by
  show (Decl.ofText p).share 0 = _
  declared

theorem expected : (stage.simage p).decl.expected 0 = some 0 := by
  show (Decl.ofText p).expected 0 = _
  unfold Decl.ofText
  dsimp only
  rw [T.lines, headOfText, List.map_eq_nil_iff.mp T.alone]
  rfl

theorem deterministic : (stage.simage p).decl.deterministic = true := by
  show (Decl.ofText p).deterministic = _
  declared

theorem domain : (stage.simage p).decl.domain0 0 = 0 := by
  show domainsOfText p 0 = 0
  unfold domainsOfText
  rw [T.lines, headOfText, List.map_eq_nil_iff.mp T.alone]
  rfl

theorem no_share : WRefuted 8 :=
  T.refuted false false false false false nofun (T.share_broken T.share T.domain)

end header

end Spins

end Gabbro.Core.Lang.M0a
