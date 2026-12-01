module

public import Core.Trusted.Proofs.Bridge.Memory.Crypto2

/-
  Cryptographic hygiene of the reading of every admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem fcInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget (fun P rd k => FInv P rd k ∧ CInv P rd) := by
  intro P rd k r hw ⟨hf, hci⟩ hb hg hadm
  exact ⟨fInv_kept P rd k r hw hf hb hg hadm, cInv_step hci hf.1.1.1 hg hadm⟩

theorem cInv_start (p : Program) : CInv [] (startReader p) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a c b sz g o l pu du kd ha
    cases ha
  · intro i c key nonce purpose algo d hi
    cases hi
  · intro i c key nl v purpose algo d hi
    cases hi
  · intro i j c c' key key' nl nl' v purpose purpose' algo algo' d d' _ hi
    cases hi
  · intro i c key dest hi
    cases hi

theorem hext_start : HExt [] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c d h a hi
    cases hi
  · intro i c hi
    cases hi
  · intro i c h r hi
    cases hi
  · intro i c dev ph hi
    cases hi

theorem cryptoHygiene_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : CryptoHygiene (readB p run) := by
  obtain ⟨_, _, ⟨⟨⟨hc, ha⟩, hh⟩, hx⟩, hci⟩ :=
    kept_readB fcInv_kept ⟨⟨⟨memInv_start p, holdInv_start p⟩, hext_start⟩, cInv_start p⟩ h
  refine ⟨?_, ?_, ?_⟩
  · intro i hd e a dd hi n size owner label purpose hcr
    obtain ⟨_, n0, sz, o, l, kd, pu, du, hn0, hkd, _⟩ := ha i hd e a dd hi
    obtain ⟨c, dur, hn⟩ := hcr
    have hsame := hc.once n n0 c e.ctx hd.base size sz ⟨_, _, _, _, _, _, hn⟩ ⟨_, _, _, _, _, _, hn0⟩
    subst hsame
    have heq := Option.some.inj (hn.symm.trans hn0)
    injection heq with _ _ _ _ _ _ hk
    exact hkd hk.symm
  · intro i c key nonce purpose algo dd hi
    obtain ⟨⟨n, size, owner, label, c', du, hn⟩, halgo, hnon⟩ := hci.keyOk i c key nonce purpose algo dd hi
    refine ⟨⟨n, size, owner, label, c', du, hn⟩, halgo, fun nl v hnv => ⟨?_, ?_⟩⟩
    · obtain ⟨n', size', owner', label', p', g', c'', du', hn'⟩ := hnon nl v hnv
      have hpos := hci.allocPos n' c'' nl size' g' owner' label' p' du' .nonce hn'
      exact ⟨n', size', owner', label', p', nl, g', ⟨c'', du', hn'⟩, Nat.le_refl _, Nat.lt_add_of_pos_right hpos⟩
    · intro j c2 key' nonce' purpose' algo' d' hji hj hkb nl' hn'
      subst hnv
      subst hn'
      exact hci.distinct i j c c2 key key' nl nl' v purpose purpose' algo algo' dd d' (fun h => hji h.symm) hi hj hkb
  · intro i c key dest hi
    obtain ⟨n, size, owner, label, purpose, c', du, hn⟩ := hci.wrapKey i c key dest hi
    obtain ⟨gen, hne, a, sz, o, l, kd, pu, du', hai, ha'⟩ := hh.wraps i c key dest hi
    have hpos := hci.allocPos a c dest sz gen o l pu du' kd ha'
    exact ⟨⟨n, size, owner, label, purpose, c', du, hn⟩, dest, sz, gen, o, l, kd, pu, a, ⟨c, du', ha'⟩,
      Nat.le_refl _, Nat.lt_add_of_pos_right hpos, live_at hc hh hi rfl hne hai ha'⟩

end Gabbro.Core.Bridge
