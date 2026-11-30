/-
  File:      core/Core/Speicher/Litmus/Imm/Komposition.lean
  Subject:   THE COMPOSITION STEP of the IMM chain. The `po ∪ rf` ordering hypothesis of the
             AArch64 lowering correctness statement is redundant and is removed here; the
             remaining composition needs the hardware-side IMM transfer and is named at the end.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Katalog
public import Core.Speicher.Litmus.Imm.AArch64
public import Core.Katalog.Rows.RiscV.Lowering.KorrektUnbedingt

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

namespace LowerAArch64

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

/-- The `po ∪ rf` ordering hypothesis of `lowerAArch64KorrektAussage` is not used: `konsistent_von_ob`
    discharges no-thin-air from the mapping and needs only happens-before, coherence and SC. -/
theorem korrekt_ohne_porf (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hhb : ∀ a b, G.hb a b → H.a64ob Z (ab a) (ab b))
    (heco : ∀ a b, G.eco a b → H.a64ob Z (ab a) (ab b))
    (hpsc : ∀ a b, G.psc a b → H.a64ob Z (ab a) (ab b)) : G.Konsistent :=
  L.konsistent_von_ob hk hhb heco hpsc

end LowerAArch64

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (`lowerAArch64_korrekt_imm`, `lowerRiscV_korrekt_imm`). Both statements are unproved.
  Their common missing link is the hardware-side transfer `armv8_to_imm` / `rvwmo_to_imm`: an IMM
  consistency proof for the hardware graph over the event facts of `Imm/AArch64.lean` and
  `Imm/RiscV.lean`. The two transfers are blocked at the same clause, `ImmKonsistent.kohaerent`
  (and `hb_irrefl`): `G.hb` contains cross-location/cross-hart program order, so an `hb` path
  alternates between non-internal `po` segments and ordered steps. The contraction lemma named in
  `Lowering/AArch64/Ob.lean` (`kohaerent_von_sw`) and the `zkSchritt` chain of
  `Katalog/Rows/RiscV/Lowering/Kette.lean` are exactly this missing link; neither is a consequence
  of `ImmKonsistent`'s `ar` axiom because `kohaerent` uses the same `G.hb`/`G.eco` as RC11.

  Consequences for the two composition statements:

  - `lowerAArch64_korrekt_imm` additionally needs an IMM-level lowering from the RC11 source into
    the AArch64 IMM graph together with `ImmZuRC11` on the source. `korrekt_ohne_porf` above removes
    only the redundant `hporf` premise of the existing conditional statement; the three remaining
    ordering premises cannot be dropped from the mapping alone (see `Lowering/AArch64/Fragment.lean`,
    OPEN STEP).

  - `lowerRiscV_korrekt_imm`: `lowerRiscVKorrekt` of `Katalog/Rows/RiscV/Lowering/KorrektUnbedingt.lean`
    is already unconditional on the over-fenced mapping class. Removing `poSicherung` from
    `Katalog/Rows/RiscV/Lowering/Abbildung.lean` (line 100) changes `LowerRiscV`'s constructor
    arity and the `poInOb` proof in `Ordnung.lean` (line 86); the `zkSchritt` chain of `Kette.lean`
    needs the field for relaxed-relaxed pairs. That replacement cannot be made without the
    hardware-side coherence transfer above.

  Sketch of the missing contraction for the AArch64 row: for a same-location `po u v` segment
  between two `a64ob` segments in an `hb;eco` cycle, either `u` is acquire or `v` is release, in
  which case `a64bob_von_akquire` / `a64bob_von_freigabe` closes the cycle in `a64ob`, or both
  endpoints are plain accesses of one location and the rest of the cycle is an `a64internSchritt`
  path. The row's `intern` axiom closes that case. A counterexample has not been found.
-/
