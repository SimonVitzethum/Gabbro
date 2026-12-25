module

public import Core.Lang.M0a.Proofs.Image.Legs.Program
public import Core.Lang.M0a.Proofs.Image.Compare.Draw
public import Core.Lang.M0a.Proofs.Image.Compare.Serial

/-
  The guarantees on machine S that compare runs, for the image of every accepted text, in the wording of `S.ImageKept`.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

theorem sdecl_level (M : CodeModel) (t : String) (d : Nat) : (M.sdeclOf t).level d = levelOfText t d := rfl

theorem sdecl_clearance (M : CodeModel) (t : String) (c : Nat) :
    (M.sdeclOf t).clearance c = (Decl.ofText t).clearance c := rfl

variable (M : CodeModel) (ha : ∀ t, M.accepts t = accepts t) (hr : M.srules = srules) (ho : M.ownMemory = ownMemory)

include ha hr ho

/-- The image of an accepted text keeps its secrets, in single runs and in probability, runs as if its stores reached
    memory at once, runs alike on every processor, and takes no step apart that must be whole. -/
theorem image_compared {t : String} (ht : M.accepts t) {os : S.Os} {hw : S.SHw} (hos : S.OsOk (M.scontract t) os)
    (hh : M.hwOkS t hw) : (∀ ℓ, S.Secure (M.simage t) os hw ℓ false) ∧ (∀ ℓ, S.Secure (M.simage t) os hw ℓ true) ∧
      (∀ ℓ, S.ProbSecure (M.simage t) os { hw with freeTold := (M.simage t).reveals } ℓ) ∧
      S.SeqConsistent (M.simage t) os hw ∧ S.Portable (M.simage t) os hw ∧ S.RefinesIdealS (M.simage t) os hw := by
  rw [ha] at ht
  obtain ⟨p, hp, rfl⟩ := accepts_program ht
  have H := prog_host M hr ho hp hos hh
  have seen : ∀ {tr s}, S.SRun (M.simage p.text) os hw (S.SState.start os) tr s →
      S.OutsideKeeps tr (M.simage p.text) hw hw.confined → Seen (M.simage p.text) tr s := prog_seen M hr ho hp hos hh
  have h0 : Seen (M.simage p.text) [] (S.SState.start os) := seen (.nil _) ⟨nofun, nofun⟩
  have b : Bare (M.simage p.text).decl := by
    rw [simage_decl]
    exact sdecl_bare M hp.headed
  have told : { hw with freeTold := (M.simage p.text).reveals } = hw := told_same H.told (h0.no_reveal b)
  have own : ∀ tr, S.Runs (M.simage p.text) os hw tr → ∀ q ∈ tr, Own q.2 := fun _ h => by
    obtain ⟨⟨_, h1⟩, h2⟩ := h
    exact (seen h1 h2).own
  have label : ∀ q, (M.simage p.text).decl.qlabel q = 0 := fun q => by
    rw [simage_decl]
    exact hp.headed.label q
  obtain ⟨T, R, tells⟩ := prog_tells M hr ho hp
  have mine : ∀ tr, S.Runs (M.simage p.text) os hw tr → ∀ q ∈ tr, ∀ c a v, q.2 ≠ .outside c a v :=
    fun tr h q hq c a v he => by
      have h1 := own tr h q hq
      rw [he] at h1
      exact h1
  refine ⟨fun _ => secure_self told label mine, fun _ => secure_self told label mine, fun _ => ?_,
    fun tr h _ => ?_, fun hw' tr _ _ _ hcr _ _ _ _ h => ?_, own_refines H.persistent own⟩
  · rw [told]
    have level : ∀ d, (M.simage p.text).decl.level d = 0 := fun d => by
      rw [simage_decl, sdecl_level]
      exact hp.headed.level d
    refine drawn_secure b H.told H.stableHw H.noRestore (fun h1 h2 => (tells hos hh h1 h2).1.mapped R H)
      (h0.no_reveal b) label (fun c => ?_) level (fun ⟨_, _, _, _, h⟩ => by cases h0.code _ _ h)
      fun rip _ _ l _ _ h => ?_
    rotate_left
    · rcases h0.ann rip with h1 | h1 | h1 | h1 | h1 | h1 <;> cases h1.symm.trans h <;> rfl
    rw [S.SDecl.partyLabel]
    split
    · exact level _
    · rw [simage_decl, sdecl_clearance]
      exact hp.headed.clearance c
  · exact serial_run H rfl seen h.1
  · obtain ⟨tr', h1, _, h2⟩ := serial_run H hcr seen h.1
    exact ⟨tr', h1, h2⟩

end Gabbro.Core.Lang.M0a.OnS
