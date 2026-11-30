module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

theorem probe_induction {functions : List BFunction} {subject : DenSubject}
    {out : Outcome subject.result subject.scope} (h : Den functions subject out) : DenSound h := by
  induction h <;> skip

end Gabbro.Core.Base.Den

end
