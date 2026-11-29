/-
  File:      Core/Ast/Protocol/WellFormed.lean
  Subject:   Well-formedness (closed and guarded recursion) and one unfolding step for the
             session protocol model (`dokumente/PLAN-COMPILER-READY.md` B34).
-/
module

public import Core.Ast.Protocol.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.Protocol

/-- A protocol is well formed when every recursive reference is bound by an enclosing `mu`
    (closed) and sits behind at least one communication action since that binder (guarded), and
    every branch list is nonempty. Unfolding may therefore never expose a bare `var` at the head. -/
def Protocol.wfAux (names : List Label) (guarded : Bool) : Protocol → Prop
  | .var n => n ∈ names ∧ guarded = true
  | .send _ k => wfAux names true k
  | .recv _ k => wfAux names true k
  | .choose arms => arms ≠ [] ∧ ∀ e ∈ arms, wfAux names true e.2
  | .offer arms => arms ≠ [] ∧ ∀ e ∈ arms, wfAux names true e.2
  | .mu n body => wfAux (n :: names) false body
  | .done => True
termination_by p => sizeOf p
decreasing_by
  all_goals
    first
    | simp_wf; omega
    | (rename_i hmem
       have hfield : sizeOf entry.snd < sizeOf entry := by
         cases entry with
         | mk l p =>
             simp_wf
             omega
       have hlist : sizeOf entry < sizeOf arms := List.sizeOf_lt_of_mem hmem
       simp_wf
       omega)

/-- Closed and guarded at the outermost level. -/
def Protocol.wellFormed (p : Protocol) : Prop := wfAux [] false p

/-- Capture-free substitution of a named recursion variable. A nested `mu` of the same name
    shadows the binder and is left alone. -/
def Protocol.subst : Protocol → Label → Protocol → Protocol
  | .var n, name, repl => if n = name then repl else .var n
  | .send t k, name, repl => .send t (k.subst name repl)
  | .recv t k, name, repl => .recv t (k.subst name repl)
  | .choose arms, name, repl =>
      .choose (arms.map (fun e => (e.1, e.2.subst name repl)))
  | .offer arms, name, repl =>
      .offer (arms.map (fun e => (e.1, e.2.subst name repl)))
  | .mu n body, name, repl =>
      if n = name then .mu n body else .mu n (body.subst name repl)
  | .done, nm, repl => .done
termination_by p => sizeOf p
decreasing_by
  all_goals
    first
    | simp_wf; omega
    | (rename_i hmem
       have hfield : sizeOf entry.snd < sizeOf entry := by
         cases entry with
         | mk l p =>
             simp_wf
             omega
       have hlist : sizeOf entry < sizeOf arms := List.sizeOf_lt_of_mem hmem
       simp_wf
       omega)

/-- One recursion step: replace the binder's variable by the whole `mu` it denotes. -/
def Protocol.unfold : Protocol → Protocol
  | .mu n body => body.subst n (.mu n body)
  | p => p

end Gabbro.Core.Ast.Protocol
