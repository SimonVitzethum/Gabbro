module

public import Core.Trusted.RunGuarantees

@[expose] public section

namespace Gabbro.Core.Ref

/-- The empty run keeps every guarantee whose budget is none: every conjunct quantifies over steps of the
    run, and there are none. Witness that the `RunGuarantees` bundle is jointly satisfiable, on the empty run. -/
theorem emptyRun_guarantees {decl : Decl} {hw : Hw} {init : State}
    (hb : ∀ d, decl.budget d = none) : RunGuarantees decl init [] hw := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · unfold CryptoHygienic
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k st hk; cases hk
    · intro i j _ _ _ _ _ _ _ _ hi; cases hi
    · intro i j _ _ _ _ _ _ _ _ hi; cases hi
    · intro i j _ _ _ _ _ _ hi; cases hi
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j h
      rcases h with ⟨_,_,_,_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,hi,_⟩ | ⟨_,_,_,_,hi,_⟩ |
        ⟨_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,_,hi,_⟩ | ⟨_,_,_,_,_,_,hi,_⟩ |
        ⟨_,_,_,_,_,_,_,hi,_⟩ | ⟨_,_,_,_,hi,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hi,_,_,_,_,_,_,_⟩ |
        ⟨_,_,_,_,_,_,_,_,_,hi,_,_,_,_,_,_,_⟩ | ⟨_,_,_,_,_,hi,_,_,_,_,_⟩ |
        ⟨_,_,_,_,_,_,hi,_,_,_,_,_,_,_⟩ | ⟨_,_,_,_,_,_,_,_,_,hi,_,_,_,_⟩ |
        ⟨_,_,_,_,_,_,_,_,_,hi,_,_,_,_⟩ | ⟨_,_,_,_,_,_,hi,_,_,_,_,_,_⟩ | ⟨_,_,_,_,_,hi,_⟩ <;> cases hi
    · intro i f c cap e shp hi; cases hi
    · intro i c d' z cz e shp hi; cases hi
    · intro w z c v ev a d cz e hi; cases hi
    · intro i f c d' cap e shp hi; cases hi
    · intro i f via cz e hi; cases hi
  · intro d b hb'; rw [hb d] at hb'; cases hb'
  · unfold Required
    refine ⟨?_, ?_⟩
    · intro k st hk; cases hk
    · intro i c p hi; cases hi
  · intro k st hk; cases hk
  · intro k hk; rcases hk with hk | hk <;> cases hk
  · intro k st hk; cases hk
  · intro k st hk; cases hk
  · intro _ k st hk; cases hk
  · intro k st hk; cases hk

end Gabbro.Core.Ref
