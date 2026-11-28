module

public import Core.Beobachtung.Unentscheidbar.Modell

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Text

/-- A fixed well-spelled local name. Runtime accesses use the local slot. -/
def nameX : Identifier := ⟨['x'], by
  refine ⟨'x', [], rfl, ?_, ?_⟩
  · simp only [isNameStart, isLetter]
    exact Or.inl (Or.inl ⟨by decide, by decide⟩)
  · intro a ha
    simp only [List.mem_nil_iff] at ha⟩

/-- The canonical start frame places the input as an exact integer in slot zero.
    All bound maps keep their default `none`, so the frame is open. -/
def startVon (n : ℕ) : Rahmen :=
  { pc := 0
    temp := fun slot => if slot = 0 then some ⟨.int (n : Int) (n : Int), Zahl.literal (n : Int)⟩ else none
    lokale := []
    rueckgabe := none }

theorem start_offen (n : ℕ) : OffenesFragment (startVon n) := by
  intro slot
  rfl

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation
