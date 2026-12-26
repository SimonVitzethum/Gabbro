module

public import Core.Lang.M0a.Proofs.Image.Cast.Text.Encodes
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Latched
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Whole

/-
  The conjuncts of the goal about the code of the image, for a program that starts contexts: every instruction goes on
  inside the image (`Prog.Ok.crew_closed`), and each context begins at a form of its own (`Prog.Ok.crew_entries`).
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

/-- What the lines of context `0` name of the others has an encoding. -/
theorem Prog.Ok.named_small (hp : p.Ok) : ∀ r ∈ p.code.names,
    p.code.yard.entry r < 2 ^ 64 ∧ p.code.yard.stack r < 2 ^ 64 ∧ p.code.yard.kid r < 2 ^ 28 := by
  intro r hr
  have h1 := hp.known hr
  rw [hp.fixed.1] at h1
  obtain ⟨i, h2, h3⟩ := List.mem_map.mp h1
  have hi := List.mem_range.mp h2
  have N := OnS.named_of hp hi h3.symm
  have h0 : (p.cast hp).yard 0 = p.code.yard := OnS.yard_zero p
  rw [← h0, N.entry, N.stack, OnS.cast_entry]
  have h4 := OnS.part_under hp N.mem
  have h5 : 8 * p.baseOf (p.firstStarted + i) ≤ 2 ^ 41 :=
    (Nat.mul_le_mul_left 8 ((Nat.le_add_right _ _).trans h4.2)).trans (OnS.top_low hp)
  exact ⟨hp.entry_short hi, Nat.lt_of_le_of_lt h5 (Nat.lt_of_succ_le (Nat.le_of_ble_eq_true rfl)), N.few⟩

/-- **The code of the image is closed**: an instruction goes on to another one, also the last of each context and those
    behind it that no run reaches. -/
theorem Prog.Ok.crew_closed (hp : p.Ok) (hc : p.code.alone = false) (d : S.SDecl) (c : S.OsContract) :
    S.codeClosed (srules.image p.text d c).code := by
  rw [image_code]
  intro a i hi
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨h1, h2⟩ := hp.crew_sits hc hp.named_small hx
  refine ⟨h1, fun t ht => ?_⟩
  have h3 := List.getElem?_eq_getElem (h2 t ht)
  refine ⟨_, congrArg (Option.map Prod.fst) h3, (hp.crew_sits hc hp.named_small h3).1⟩

/-- **Each context begins at a form of its own**: the line that starts it is the first of a form, and two contexts begin
    at different addresses. -/
theorem Prog.Ok.crew_entries (hp : p.Ok) (hc : p.code.alone = false) :
    (∀ c l, (c, l) ∈ entriesOfText p.text → l ∈ srules.formStartLines p.text) ∧
      ∀ c₁ l₁ c₂ l₂, (c₁, l₁) ∈ entriesOfText p.text → (c₂, l₂) ∈ entriesOfText p.text → c₁ ≠ c₂ →
        ((S.formStarts srules.template 0 0 (srules.forms p.text)).find? fun f => f.1 == l₁).map Prod.snd ≠
        ((S.formStarts srules.template 0 0 (srules.forms p.text)).find? fun f => f.1 == l₂).map Prod.snd := by
  have lie : ∀ {c l}, (c, l) ∈ entriesOfText p.text → p.firstStarted ≤ c ∧
      ((S.formStarts template 0 0 (formsOf p.text)).find? fun f => f.1 == l).map Prod.snd =
        some (p.code.mainImage.length + workerRoom * (c - p.firstStarted)) := fun {c l} h => by
    rw [p.entries_crew] at h
    obtain ⟨⟨l', c'⟩, h1, h2⟩ := List.mem_map.mp h
    cases h2
    obtain ⟨h3, h4⟩ := List.mem_zipIdx_iff_le_and_getElem?_sub.mp h1
    exact ⟨h3, hp.starts_lie hc _ _ h4⟩
  rw [S.Rules.formStartLines, srules_forms, srules_template]
  generalize S.formStarts template 0 0 (formsOf p.text) = L at lie ⊢
  refine ⟨fun c l h => ?_, fun c₁ l₁ c₂ l₂ h1 h2 hn he => hn ?_⟩
  · obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp (lie h).2
    have h1 : (x.1 == l) = true := List.find?_some (p := fun f : Nat × Nat => f.1 == l) hx
    exact List.mem_map.mpr ⟨x, List.mem_of_find?_eq_some hx, beq_iff_eq.mp h1⟩
  · obtain ⟨h3, h4⟩ := lie h1
    obtain ⟨h5, h6⟩ := lie h2
    rw [h4, h6] at he
    have h7 := Nat.eq_of_mul_eq_mul_left (show 0 < workerRoom from Nat.two_pow_pos 12)
      (Nat.add_left_cancel (Option.some.inj he))
    rw [← Nat.add_sub_cancel' h3, ← Nat.add_sub_cancel' h5, h7]

end Gabbro.Core.Lang.M0a
