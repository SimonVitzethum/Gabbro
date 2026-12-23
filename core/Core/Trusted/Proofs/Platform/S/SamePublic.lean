module

public import Core.Trusted.Proofs.Platform.S.SameChoice

/-
  Two valid adversaries of S whose shown picks agree, over a program all of whose answers and outside writes are public
  to the observer, give every observation the same probability; a bit left undefined in a text with a secret is a
  secret payload (`blindSF_undef`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {ℓ : Nat}

/-- In a text with a secret above `ℓ` a bit left undefined is a secret payload from the first step on, as the machine
    may keep a leftover in it: two adversaries whose picks differ in nothing else, at an instruction or in a script,
    pick alike, so a program that acts on such a bit is refused. -/
theorem blindSF_undef {A A' : SAdversary} (hs : ¬ AllPublicS img ℓ)
    (hv : ∀ h h', ReachedSF img os hw A h → ReachedSF img os hw A' h' →
      (h.map fun ch => viewS img ℓ ch.1) = (h'.map fun ch => viewS img ℓ ch.1) →
      viewS img ℓ (A h).1 = viewS img ℓ (A' h').1) : BlindSF img os hw ℓ A A' :=
  fun h h' hr hr' h1 _ _ => ⟨hv h h' hr hr' h1, fun h2 => (hs h2).elim⟩

/-- An image with a key is such a text for every observer. -/
theorem not_allPublicS_of_keyed (hk : img.keyed) : ¬ AllPublicS img ℓ := fun h => h.keyless hk

/-- Where all data is public at `ℓ`, no two adversaries of S that pick alike there tell anything apart: every choice of
    the hardware, the host and the outside that is not a secret payload is shown. -/
theorem probSecure_public (ho : OpenRuns img os hw ℓ) (hf : ∀ r e, hw.freeTold r e = img.reveals r e)
    (hpos : ∀ q ws, img.decl.random q = ws → ws ≠ [] → 0 < ws.sum) : ProbSecure img os hw ℓ := by
  refine ⟨hpos, fun A A' hA hA' _ _ _ _ hs ht k T => ?_⟩
  refine Ref.expOfG_same (fun h hr hr' => ?_) _ k .nil
  obtain ⟨h1, h2⟩ := hs h h hr hr' rfl rfl rfl
  exact SAdversary.sameStep ho hA hA' hr hr' h1 (h2 ho.data) hf (ht h h hr hr' rfl rfl rfl)

end Gabbro.Core.S
