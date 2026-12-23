module

public import Core.Lang.M0a.Model
public import Core.Lang.M0a.Proofs.Decls.Image
public import Core.Lang.M0a.Proofs.Flow.Tree
public import Core.Trusted.Goal.Legs2

/-
  The entry of an accepted text: every context starts at the first line after the header, and a form begins there.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

variable {p : Prog}

theorem Prog.headLines_ne (p : Prog) : p.headLines ≠ [] := headerLines_ne

theorem Prog.header_length (p : Prog) : headerLen p.text = p.headLines.length := headerLen_core p.headLines_ne p.code

theorem Prog.addr_length (p : Prog) : addrOfText p.text p.headLines.length = p.headLines.length :=
  addrOfText_core p.headLines_ne p.code

theorem Prog.entry_instr (p : Prog) : (elaborateText p.text).instr p.headLines.length ≠ none := by
  have h := placed_whole p.headLines_ne p.lowBody.1 (Nat.le_refl _) (Nat.le_add_right _ _)
  intro hn
  rw [elaborateText_instr] at hn
  rw [show coreText p.headLines p.lowBody.1.whole = p.text from rfl, hn] at h
  cases h

/-- The conjunct `EntryBound` of the goal. -/
theorem goal_entryBound (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t)
    (he : ∀ t, M.elaborate t = elaborateText t) :
    ∀ p, M.accepts p → M.EntryBound p := by
  intro t h
  rw [ha] at h
  obtain ⟨p, hp, rfl⟩ := accepts_program h
  have hcode : M.code p.text = elaborateText p.text := by
    rw [CodeModel.code, hp.headed.devices, he]
    rfl
  have h1 := p.addr_length
  have h2 := p.entry_instr
  have h3 : p.headLines.length < 2 ^ 40 := by
    cases hi : (elaborateText p.text).instr p.headLines.length with
    | none => exact absurd hi h2
    | some i => exact (hp.placed hi).1
  have none' : ∀ {c l : Nat}, (c, l) ∉ entriesOfText p.text := fun h => by rw [hp.noEntry] at h; cases h
  rw [CodeModel.EntryBound, hcode, hp.headed.deviceBase]
  refine ⟨fun _ _ hc _ => (none' hc).elim, fun _ _ _ _ h _ _ => (none' h).elim, fun c _ => ?_, fun c _ _ => ?_,
    fun c _ => ?_, fun _ _ h => (none' h).elim, fun _ _ _ _ h _ _ => (none' h).elim⟩
  · rw [hp.entry]
    exact h3
  · rw [hp.entry, p.header_length, h1]
  · rw [hp.entry]
    exact h2

end Gabbro.Core.Lang.M0a
