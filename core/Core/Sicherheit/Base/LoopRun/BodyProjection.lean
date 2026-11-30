module

public import Core.Sicherheit.Base.Impl.ActiveLoopsRun

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Projection of a continuation whose bottom is an arbitrary `outer` onto the one whose bottom is
    `nil`. The steps of a structured body never read or change the frames below the loop frame; the
    relation is propagated by every frame that is pushed above the bottom. -/

/-- `a` is `b` with the bottom continuation `outer` appended; `b` has bottom `nil`. Both stacks have
    the same frames above the bottom. -/
inductive ContProj {scope : Scope} (outer : BCont scope) :
    {s : Scope} → BCont s → BCont s → Prop where
  | bottom : ContProj outer (s := scope) outer BCont.nil
  | push {out inner : Scope} (frame : BFrame out inner) {a b : BCont out} :
      ContProj outer a b → ContProj outer (BCont.cons frame a) (BCont.cons frame b)

namespace ContProj

/-- Pushing the same frame preserves the projection. -/
theorem push {scope : Scope} (outer : BCont scope) {s out inner : Scope}
    (frame : BFrame out inner) {a b : BCont out} (h : ContProj outer a b) :
    ContProj outer (BCont.cons frame a) (BCont.cons frame b) := .push frame h

/-- The projected continuation keeps the same scope index. -/
theorem scope_eq {scope : Scope} (outer : BCont scope) {s : Scope} {a b : BCont s}
    (_h : ContProj outer a b) : s = s := rfl

end ContProj

end Gabbro.Core.Base.Impl

end
