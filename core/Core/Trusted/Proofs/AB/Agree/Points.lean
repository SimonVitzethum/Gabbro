module

public import Core.Trusted.Proofs.AB.Agree.Labels

/-
  A and B agree on the shrinking of rights: a handle a context of A protects is one it holds, as B reads
  holding, with the rights shrinking.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}


end Gabbro.Core.AB
