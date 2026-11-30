module

public import Core.Sicherheit.Base.Den.Sound

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Braces with a normally completing body: the inner run ends at the written scope-exit frame,
    one more machine step shrinks the environment, and the outer target is met. -/
theorem denSound_braces_normal {functions : List BFunction} {result : Option (Ty .value)}
    {before afterInner : Scope} (block : BBlock result before afterInner)
    (env : DenEnv before) (inner : DenEnv afterInner)
    (eval : Den functions (DenSubject.block block env) (.normal inner))
    (ih : DenSound eval) :
    DenSound (Den.braces (functions := functions) block env (.normal inner) eval) := by
  intro rest
  let restB : BCont afterInner :=
    BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) rest
  rcases ih restB with ⟨c, run, target⟩
  have hc := by simpa only [DenTarget, Outcome.top] using target
  subst c
  let x : Umgebung before := Umgebung.schrumpfe (BBlock.bindings block)
    ((BBlock.bindings_append block) ▸ inner.toEnv)
  let final : BaseConfig := mk x rest .running functions
  refine ⟨final, ?_, ?_⟩
  · refine BaseSteps.trans run ?tail
    refine .tail ?step (.refl : BaseSteps final final)
    unfold BaseStep baseStep stepFrameTotal stepFrame transportEnv
    unfold final restB x
    rfl
  · unfold final
    simp only [DenTarget, Outcome.shrink, Outcome.top]
    congr

/-- Braces with an erroneous body: the held configuration is already the outer error witness,
    since the error target does not constrain the continuation below it. -/
theorem denSound_braces_error {functions : List BFunction} {result : Option (Ty .value)}
    {before afterInner : Scope} (block : BBlock result before afterInner)
    (env : DenEnv before) (kind : Abschluss)
    (eval : Den functions (DenSubject.block block env) (.error kind))
    (ih : DenSound eval) :
    DenSound (Den.braces (functions := functions) block env (.error kind) eval) := by
  intro rest
  let restB : BCont afterInner :=
    BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) rest
  rcases ih restB with ⟨c, run, target⟩
  refine ⟨c, run, ?_⟩
  simpa only [DenTarget, Outcome.shrink, Outcome.top] using target

/-- Braces with a returning body: the return search skips both the block and the scope-exit frame,
     so the inner witness already realises the outer return target. The witness is scope-erased,
     which is what lets the binding of the braced block disappear from the outcome. -/
theorem denSound_braces_returned {functions : List BFunction} {result : Option (Ty .value)}
    {before afterInner : Scope} (block : BBlock result before afterInner)
    (env : DenEnv before) (value : Option DenValue)
    (eval : Den functions (DenSubject.block block env) (.returned value :
      Outcome result afterInner))
    (ih : DenSound eval) :
    DenSound (Den.braces (functions := functions) block env (.returned value) eval) := by
  intro rest
  let restB : BCont afterInner :=
    BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) rest
  rcases ih restB with ⟨c, run, target⟩
  refine ⟨c, run, ?_⟩
  simp only [DenTarget, Outcome.top, Outcome.shrink]
  rcases (by simpa only [DenTarget, Outcome.top] using target :
      ∃ pack : EnvPack, c = (seekReturn value pack.env functions restB).getD
        (mk pack.env BCont.nil (.done value) functions)) with ⟨pack, hc⟩
  refine ⟨pack, ?_⟩
  rw [hc]
  simp only [restB, seekReturn]

/-- Braces with a breaking body: both the inner and the outer outcome are normalised to the same
     overflow error, whose target does not constrain the continuation below it. -/
theorem denSound_braces_broke {functions : List BFunction} {result : Option (Ty .value)}
    {before afterInner : Scope} (block : BBlock result before afterInner)
    (env : DenEnv before) (label : Identifier) (pack : EnvPack)
    (eval : Den functions (DenSubject.block block env) (.broke label pack :
      Outcome result afterInner))
    (ih : DenSound eval) :
    DenSound (Den.braces (functions := functions) block env (.broke label pack) eval) := by
  intro rest
  let restB : BCont afterInner :=
    BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) rest
  rcases ih restB with ⟨c, run, target⟩
  refine ⟨c, run, ?_⟩
  simpa only [DenTarget, Outcome.shrink, Outcome.top] using target

end Gabbro.Core.Base.Den

end
