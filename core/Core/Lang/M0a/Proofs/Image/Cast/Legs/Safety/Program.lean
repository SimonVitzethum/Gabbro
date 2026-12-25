module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Safe
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Marks

/-
  What memory safety asks of the image of an accepted program that starts contexts: where the words of its contexts and
  of its locks lie (`Prog.Ok.grounds`), and that an instruction with a mark reaches no memory (`reticent_simage`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok)

/-- **Where the words of an accepted program lie.** -/
theorem Prog.Ok.grounds (hc : p.crew ≠ []) : (p.cast hp).Grounds (lockMemory p.text) where
  own c _ := (p.codeOf c).slots_words
  kid e he h0 := by
    obtain ⟨i, b, h1, rfl⟩ := (p.mem_contexts.mp he).resolve_left h0
    rw [cast_kid hp i]
    show p.baseOf 0 ≤ _ ∧ _ < p.baseOf 0 + (p.codeOf 0).words
    rw [p.codeOf_zero, hp.words_main]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp h1).1 _) _⟩
  locks q := by
    obtain ⟨f, gs, h1, h2, h3, _⟩ := hp.forms_crew hc
    rw [lockMemory, h1, List.headD_cons, h3, Option.elim_some, List.mem_map]
    exact ⟨fun ⟨l, h4, h5⟩ => ⟨l, h4, h5.symm⟩, fun ⟨l, h4, h5⟩ => ⟨l, h4, h5.symm⟩⟩
  gate := (Option.eq_none_iff_forall_ne_some.mpr fun _ h => Nat.lt_irrefl _ (cell_part h).1)

theorem reticent_simage (M : CodeModel) (hr : M.srules = srules) (t : String) : Reticent (M.simage t) :=
  fun _ _ _ h1 h2 h3 u => mute_simage M hr t h1 h3 h2 u

end Gabbro.Core.Lang.M0a.OnS
