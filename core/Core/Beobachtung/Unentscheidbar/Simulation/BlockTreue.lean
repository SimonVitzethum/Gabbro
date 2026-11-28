module

public import Core.Beobachtung.Unentscheidbar.Simulation.BlockForm
import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.PaarBeweise.BlockPair
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.Beweise.RfindKonvergenzBeweis
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.Beweise.RfindDivergenzBeweis
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.PrecRueckSchleife

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation

open Uebersetzer

/-- All compiled blocks can be placed at any program counter and implement the
    source operation between the designated input and output slots. -/
theorem uebersetze_korrekt (c : Nat.Partrec.Code) (ein aus frei : Nat)
    (hein : ein < frei) (haus : aus < frei) (hne : ein ≠ aus) :
    BlockForm (uebersetze c ein aus frei) ∧ BlockKorrekt (uebersetze c ein aus frei) c ein aus frei := by
  induction c generalizing ein aus frei with
  | zero => exact ⟨blockFormZero _ _ _, blockZero _ _ _ hein haus hne⟩
  | succ => exact ⟨blockFormSucc _ _ _, blockSucc _ _ _ hein haus hne⟩
  | left => exact ⟨blockFormLeft _ _ _, blockLeft _ _ _ hein haus hne⟩
  | right => exact ⟨blockFormRight _ _ _, blockRight _ _ _ hein haus hne⟩
  | pair f g ihf ihg =>
    let A := uebersetze f ein frei (frei + 2)
    let B := uebersetze g ein (frei + 1) (frei + 2)
    obtain ⟨hA, hf⟩ : BlockForm A ∧ BlockKorrekt A f ein frei (frei + 2) :=
      ihf _ _ _ (by omega) (by omega) (by omega)
    obtain ⟨hB, hg⟩ : BlockForm B ∧ BlockKorrekt B g ein (frei + 1) (frei + 2) :=
      ihg _ _ _ (by omega) (by omega) (by omega)
    exact ⟨(hA.append hB).append (blockFormPair _ _ _ _),
      blockPair A B f g ein frei (frei + 1) aus frei (frei + 2) (frei + 2) (frei + 2) (frei + 2)
        hf hA.localPc hA.nonempty hB.relocatable hg hB.localPc hB.nonempty
        hein haus hne (by omega) (by omega) (by omega) le_rfl le_rfl
        (by omega) le_rfl (by omega) (by omega) (by omega) (by omega)⟩
  | comp f g ihf ihg =>
    let A := uebersetze g ein frei (frei + 1)
    let B := uebersetze f frei aus (frei + 1)
    obtain ⟨hA, hg⟩ : BlockForm A ∧ BlockKorrekt A g ein frei (frei + 1) :=
      ihg _ _ _ (by omega) (by omega) (by omega)
    obtain ⟨hB, hf⟩ : BlockForm B ∧ BlockKorrekt B f frei aus (frei + 1) :=
      ihf _ _ _ (by omega) (by omega) (by omega)
    exact ⟨hA.append hB, blockKette A B g f ein frei aus frei (frei + 1) (frei + 1)
      hg hA.localPc hA.nonempty hB.relocatable hf hB.nonempty hein haus le_rfl hne⟩
  | prec f g ihf ihg =>
    let A := uebersetze f (frei + 0) aus (frei + 21)
    let B := uebersetze g (frei + 5) aus (frei + 20)
    obtain ⟨hA, hf⟩ : BlockForm A ∧ BlockKorrekt A f (frei + 0) aus (frei + 21) :=
      ihf _ _ _ (by omega) (by omega) (by omega)
    obtain ⟨hB, hg⟩ : BlockForm B ∧ BlockKorrekt B g (frei + 5) aus (frei + 20) :=
      ihg _ _ _ (by omega) (by omega) (by omega)
    exact ⟨blockFormPrec A B _ _ _ _ _ hA hB,
      blockPrec A B f g ein aus frei (frei + 2) (frei + 21) (frei + 20)
        hein haus hne (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl
        hf hA.localPc hA.relocatable hg hB.localPc hB.relocatable (precSchleifeRueck _ _ _ _ _ _ _)⟩
  | rfind' f ih =>
    let A := uebersetze f (frei + 4) (frei + 6) (frei + 10)
    obtain ⟨hA, hf⟩ : BlockForm A ∧ BlockKorrekt A f (frei + 4) (frei + 6) (frei + 10) :=
      ih _ _ _ (by omega) (by omega) (by omega)
    exact ⟨blockFormRfind A _ _ _ _ hA,
      blockRfind A f ein aus frei (frei + 2) (frei + 10) (frei + 10)
        hein haus hne (by omega) (by omega) (by omega) (by omega) le_rfl le_rfl
        hf hA.localPc hA.relocatable (rfindKonvergenz _ _ _ _ _ _ _) (rfindDivergenz _ _ _ _ _ _ _)⟩

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation
