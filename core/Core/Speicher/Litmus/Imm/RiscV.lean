/-
  File:      core/Core/Speicher/Litmus/Imm/RiscV.lean
  Subject:   THE RVWMO HARDWARE SIDE of the IMM chain. The IMM event facts of an RVWMO execution
             are read off the row's `Welt`; the external `ar` components land in the row's model
             relation and acyclicity reduces to the row's axiom. The remaining components and the
             `hb`/`eco` transfer are named at the end of the file.
 -/
module

public import Core.Speicher.Litmus.Imm.RC11
public import Core.Speicher.Einbettung
public import Core.Katalog.Rows.RiscV.Modell

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Katalog.Rows.RiscV

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (W : Welt E)

/-- The IMM event facts of an RVWMO execution. Hart identity is context, the row's syntactic
    dependencies are IMM's dependencies, acquire/release are the row's annotations, an `rwrw`
    fence is the SC fence, and an AMO is a strong write. -/
def rvwmoImmZusatz : immZusatz E where
  gleich := fun a b => W.hart a = W.hart b
  addr := W.addrDep
  data := W.dataDep
  ctrl := fun a b => W.ctrlDep a b ∧ G.schreibt b
  casdep := fun _ _ => False
  exklusiv := fun a => G.istRmw a
  freigabe := fun a => G.schreibt a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc)
  akquire := fun a => G.liest a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc)
  scFence := fun a => W.fence a = .rwrw
  stark := fun a => G.istRmw a ∧ G.schreibt a

namespace rvwmoImm

/-- External reads-from of IMM is the row's `rfe`, hence a model step. -/
theorem rfe_in_modell {a b : E} (h : G.immRfe (G.rvwmoImmZusatz W) a b) :
    modellSchritt G W a b := by
  exact Or.inr (Or.inl ⟨h.1, h.2⟩)

/-- External modification order of IMM is the row's `coe`, hence a model step. -/
theorem coe_in_modell {a b : E} (h : G.immCoe (G.rvwmoImmZusatz W) a b) :
    modellSchritt G W a b := by
  exact Or.inl h.1

/-- External from-read of IMM is the row's `fre`, hence a model step. -/
theorem fre_in_modell {a b : E} (h : G.immFre (G.rvwmoImmZusatz W) a b) :
    modellSchritt G W a b := by
  have hf : fre G W a b := And.intro h.1 h.2
  exact Or.inr (Or.inr (Or.inl hf))

/-- **Acyclicity reduction.** If every IMM `ar` step is a model step, the row's model axiom gives
    acyclicity of `ar`. -/
theorem ar_azyklisch_von_modell (hk : RvwmoKonsistent G W)
    (hall : ∀ a b, G.immAr (G.rvwmoImmZusatz W) a b → modellSchritt G W a b) :
    Azyklisch (G.immAr (G.rvwmoImmZusatz W)) :=
  azyklisch_mono hall hk.2.2.1

/-- `rf`-completeness is the completeness predicate already carried by the run. -/
theorem rf_vollstaendig_von_vollstaendig (hv : G.Vollstaendig) :
    ∀ r, G.liest r → ∃ w, G.rf w r := hv

end rvwmoImm

end Graph

end Gabbro.Core.Speicher

/-
  OPEN STEP (`rvwmo_to_imm`). From `RvwmoKonsistent G W` and `G.Vollstaendig` the following
  clauses of `ImmKonsistent` still have to be discharged:

  (1) `hb_irrefl` and `kohaerent`. `G.hb` contains cross-hart program order, which is neither a
      `kohaerenzSchritt` nor a `modellSchritt`; a synchronisation between memory accesses is a
      `ppo5`/`ppo6` step, so an `hb` path alternates between non-model `po` segments and model
      steps. The missing contraction is the `zkSchritt` access-chain lemma of
      `Katalog/Rows/RiscV/Lowering/Kette.lean`, applied with `ab = id` and `H = G`. The standard
      mapping (no `poSicherung` for relaxed-relaxed pairs) makes the plain-`po` segment a real
      gap; the over-fenced mapping class of `LowerRiscVKorrekt` closes it by assumption.

  (2) `immBob` with a fence endpoint uses `G.istZaun`, while the row orders only blessed fences
      (`W.fence f ≠ .kein` of the right variant) through `ppo4`; the instance above uses `.rwrw`
      for the SC fence only.

  (3) `immPpo` includes a dependency chain into a write and an internal reads-from step; the row's
      `ppo9`-`ppo13` cover single steps, but the transitive `[R];(deps ∪ rfi)+;[W]` chain needs the
      full induction.

  (4) `immDetour` and `immPsc` contain plain `po` segments and the `hb` transfer of (1).
-/
