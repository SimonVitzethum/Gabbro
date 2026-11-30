module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

set_option linter.unusedVariables false in
theorem probe_all {functions : List BFunction} {subject : DenSubject}
    {out : Outcome subject.result subject.scope} (h : Den functions subject out) : True := by
  induction h <;> trace_state <;> trivial

end Gabbro.Core.Base.Den

end
