module

public import Core.Trusted.Decl.Tokens

@[expose] public section

namespace Gabbro.Core.Ref
open Gabbro.Core.Text

theorem SameTokens.symm {a b : RawText} (h : SameTokens a b) : SameTokens b a := by
  obtain ⟨pa, pb, ha, hb, htok⟩ := h
  exact ⟨pb, pa, hb, ha, htok.symm⟩

theorem SameTokens.refl_of_lexed {a : RawText} (h : ∃ pieces, Lexed a pieces) : SameTokens a a := by
  obtain ⟨pieces, hp⟩ := h
  exact ⟨pieces, pieces, hp, hp, rfl⟩

end Gabbro.Core.Ref
