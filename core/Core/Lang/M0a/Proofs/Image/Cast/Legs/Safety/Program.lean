module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Safe
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Typed
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Shared
public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Regions.Program
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Marks
public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.OnA.Back

/-
  What memory safety asks of the image of an accepted program that starts contexts: where the words of its contexts and
  of its locks lie (`Prog.Ok.grounds`), and that an instruction with a mark reaches no memory (`reticent_simage`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog} (hp : p.Ok)

/-- **Where the words of an accepted program lie.** -/
theorem Prog.Ok.grounds (hc : p.code.alone = false) : (p.cast hp).Grounds (lockMemory p.text) where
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

theorem sdecl_outside (M : CodeModel) (t : String) (c : Nat) :
    (M.sdeclOf t).outside c = ((Decl.ofText t).outside c && decide (c < 2 ^ 64)) := rfl

include hp in
/-- No context of the program is a party outside or a device. -/
theorem Prog.Ok.inside (M : CodeModel) {c : Ctx} (hc : c ∈ p.contexts) :
    (M.simage p.text).decl.outside c = false ∧ (M.simage p.text).decl.device c = false := by
  rw [simage_decl]
  refine ⟨Bool.eq_false_iff.mpr fun h1 => ?_, no_device M hp c⟩
  rw [sdecl_outside, Bool.and_eq_true] at h1
  have h2 := hp.headed.outside h1.1
  clear h1
  rcases p.mem_contexts.mp hc with rfl | ⟨i, _, _, rfl⟩
  · exact Nat.not_succ_le_zero _ h2.1
  · refine absurd h2.2 (Nat.not_le_of_lt ?_)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self p.parties.length) (Nat.le_add_right _ i)

theorem reticent_simage (M : CodeModel) (hr : M.srules = srules) (t : String) : Reticent (M.simage t) :=
  fun _ _ _ h1 h2 h3 u => mute_simage M hr t h1 h3 h2 u

end Gabbro.Core.Lang.M0a.OnS
