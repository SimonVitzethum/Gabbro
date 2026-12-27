module

public import Core.Lang.M0a.Proofs.NonVacuous.Played

/-
  What the refuters of the hardware rows share: a refused text that selects no row beyond the two every text carries,
  and hardware one field of which is switched off.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal Gabbro.Core.Axiomatic

variable {ds : List DeclLine} {ss : List Stmt} {es : List Ev} {hw : Hw}

/-- A refused, well-formed text of one context that selects no row itself. -/
structure Unrowed (ds : List DeclLine) (ss : List Stmt) : Prop where
  no : ¬ stage.accepts (refText ds ss)
  well : WellFormedText (refText ds ss)
  rows : rowsOfText (refText ds ss) = [29, 30]
  solo : Solo ds ss

/-- What makes a text of one context a refused one that selects no row. -/
def bareText (ds : List DeclLine) (ss : List Stmt) : Bool :=
  refOk ds ss && soloOk ds && (ds.all fun d => match d with
    | .row _ | .constTime _ | .isolated _ => false
    | _ => true) && ss.any fun s => !(stmtOperands s).isEmpty

theorem unrowed_of (ht : bareText ds ss = true) : Unrowed ds ss := by
  have h1 := Bool.and_eq_true_iff.mp ht
  have h2 := Bool.and_eq_true_iff.mp h1.1
  obtain ⟨h5, h6⟩ := Bool.and_eq_true_iff.mp h2.1
  obtain ⟨s, hs, h4⟩ := List.any_eq_true.mp h1.2
  have h3 := h2.2
  have h1 := h5
  refine ⟨fun h => ?_, refText_well h1, ?_, solo_of h1 h6⟩
  · have h : accepts (refText ds ss) = true := h
    rw [refText_refused h1 hs fun h7 => by rw [h7] at h4; cases h4] at h
    cases h
  · unfold rowsOfText
    rw [(readable_of h1).declLines]
    refine congrArg (· ++ [29, 30]) (List.flatMap_eq_nil_iff.mpr fun d hd => ?_)
    have := List.all_eq_true.mp h3 d hd
    cases d <;> first | rfl | cases this

theorem Unrowed.hasNot (P : Unrowed ds ss) {n : Nat} (h : ([29, 30] : List Nat).elem n = false) :
    n ∉ rowsOfText (refText ds ss) := by
  rw [P.rows]
  intro hm
  rw [List.elem_iff.mpr hm] at h
  cases h

/-- The hardware of the refuters: every instruction takes one unit, and there is no fault of a register. -/
def offHw : Hw :=
  { hwZero with dur := fun _ _ _ => 1, timingCell := fun d => d, pageWords := 1, persistAtomic8 := true }

/-- A store through the handle in register `0`. -/
def storeText : List Stmt := [.store (.num 0) (.num 0) (.num 0) .na 0 1 none, .stop]

theorem nought_word : 0 < 2 ^ 64 := Nat.two_pow_pos 64

theorem one_word : 1 ≤ 2 ^ 64 := Nat.two_pow_pos 64

/-- No event of the list creates a cell. -/
theorem uncreated (h : (es.all fun e => !creates e) = true) {a b s g o l p : Nat} {k : CellKind} :
    ¬ (listX ds es).Created a b s g o l k p := by
  rintro (⟨_, _, _, _, h1⟩ | ⟨_, _, _, _, _, h1⟩) <;> exact none_at h h1 rfl

/-- The hardware admits every event of the list. -/
abbrev Fits (ds : List DeclLine) (ss : List Stmt) (hw : Hw) (es : List Ev) : Prop :=
  Every (Eased (listX ds es) hw (stage.decl (refText ds ss))) 0 es

/-- An access of a list without a creation is no typed one. -/
theorem untyped (h : (es.all fun e => !creates e) = true) {i : Nat} {c : Handle} {e : Ref.Event} {a : Option Nat}
    {t : Nat} (hi : es[i]? = some (.access c e a t)) : ¬ Typed (listX ds es) := fun hT => by
  obtain ⟨n, _, _, _, _, _, _, _, _, _, h1 | ⟨_, h1⟩, _⟩ := hT.1 i _ _ _ _ hi <;> exact none_at h h1 rfl

theorem Eased.domain {d : Decl} (hx : Every (Eased (listX ds es) hw d) 0 es) (c i : Nat) :
    (listX ds es).DomainAt c i 0 :=
  .inr ⟨fun _ _ _ _ h => (Eased.at hx h).elim, .inr ⟨fun _ _ _ h _ => (Eased.at hx h).elim, rfl⟩⟩

/-- Context `0` starts at the first instruction. -/
theorem Unrowed.first (P : Unrowed ds ss) {i : Instr} (h : refInstr ds.length ss ds.length = some i) :
    (stage.code (refText ds ss)).instr (TCtl.init (stage.code (refText ds ss)) 0).pc = some i := by
  have hen : (stage.code (refText ds ss)).entry 0 = ds.length := congrArg (fun u => (u.ctl 0).pc) P.solo.init
  show (stage.code (refText ds ss)).instr ((stage.code (refText ds ss)).entry 0) = _
  rw [hen, P.solo.instr, h]

end Gabbro.Core.Lang.M0a
