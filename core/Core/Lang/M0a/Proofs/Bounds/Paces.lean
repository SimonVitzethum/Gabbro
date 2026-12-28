module

public import Core.Lang.M0a.Proofs.Bounds.Alone
public import Core.Lang.M0a.Proofs.Bounds.Main
public import Core.Lang.M0a.Proofs.Image.Cast.Text.Going

/-
  The image of an accepted program without a lock keeps the number of steps of its entry on S (`Prog.Ok.paces`),
  whether it has one context or several.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

variable {p : Prog} {os : S.Os} {hw : S.SHw} {K : Nat}

theorem prologue_pos (i : S.SInstr) (n : Nat) (c : SCode) : 0 < (prologueAt i n ++ c).length := by
  rw [prologueAt, List.append_assoc, List.length_append]
  exact Nat.lt_of_lt_of_le (Nat.succ_pos 16) (Nat.le_add_right _ _)

theorem steps_room (K N : Nat) : (K + K) * (N + 1) + N ≤ (2 * K + 1) * (N + 3) := by
  rw [← Nat.two_mul, Nat.succ_mul (2 * K)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_add_left 1 2) N)) (Nat.le_add_right _ _)

/-- **Context 0 of an accepted program without a lock takes few steps on S.** -/
theorem Prog.Ok.paces (M : Goal.CodeModel) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory) (hp : p.Ok)
    (hl : p.locks = []) (hos : S.OsOk (M.scontract p.text) os) (hh : M.hwOkS p.text hw)
    (hK : p.code.Costs fun _ => K) : ∃ V ≤ (2 * K + 1) * (p.code.mainLength + 3),
      OnS.Paces (M.simage p.text) os hw V := by
  have hf := hp.lockless hl
  by_cases ha : p.code.alone = true
  · have hp' : p.Lone := ⟨hp, ha⟩
    obtain ⟨T, P⟩ := p.paved_alone hf
    rw [KCode.mainLength, if_pos ha]
    refine ⟨_, steps_room K _, OnS.paces_alone (OnS.prog_ends hp') (OnS.prog_host M hr ho hp' hos hh) P
      (prologue_pos _ _ _) (OnS.far_whole hK Regs.nums_zero) ?_ fun h1 h2 => OnS.prog_seen M hr ho hp' hos hh h1 h2⟩
    rw [OnS.Due.first]
    split <;> exact Nat.le_refl _
  · have hc : p.code.alone = false := Bool.eq_false_iff.mpr ha
    obtain ⟨T, P⟩ := p.paved_main hf
    rw [KCode.mainLength, if_neg ha]
    refine ⟨_, steps_room K _, OnS.paces_crew (OnS.Prog.Ok.crew_going hp hc M hr ho hos hh) (prologue_pos _ _ _)
      (fun a h => ?_) P (K := K) ?_ ?_⟩
    · have h1 : p.code.mainImage[a]? = some p.code.mainImage[a] := List.getElem?_eq_getElem h
      have h2 := hp.code_main hc h1
      refine ⟨_, h1, ?_, ?_⟩
      · show ((M.srules.code p.text)[a]?).map Prod.fst = _
        rw [hr, h2]; rfl
      · show ((M.srules.code p.text)[a]?).bind Prod.snd = _
        rw [hr, h2]; rfl
    · exact hK
    · exact Regs.nums_zero

end Gabbro.Core.Lang.M0a
