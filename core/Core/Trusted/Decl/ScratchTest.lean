module

public import Core.Trusted.Decl.Lexed

@[expose] public section

namespace Gabbro.Core.Text

example : ('<'.toNat < 65 ∨ (90 < '<'.toNat ∧ '<'.toNat < 97 ∧ '<'.toNat ≠ 95) ∨
    (122 < '<'.toNat ∧ '<'.toNat < 196)) := by decide

example : ('<'.toNat < 65) := by decide

end Gabbro.Core.Text
