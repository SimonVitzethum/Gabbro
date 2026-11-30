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
  exact Or.inr (Or.inr (Or.inl h.1))

/-- **Acyclicity reduction.** If every IMM `ar` step is a model step, the row's model axiom gives
    acyclicity of `ar`. -/
theorem ar_azyklisch_von_modell (hk : RvwmoKonsistent G W)
    (hall : ∀ a b, G.immAr (G.rvwmoImmZusatz W) a b → modellSchritt G W a b) :
    Azyklisch (G.immAr (G.rvwmoImmZusatz W)) :=
  azyklisch_mono hall hk.2.2.1

/-- `rf`-completeness is the completeness predicate already carried by the run. -/
theorem rf_vollstaendig_von_vollstaendig (hv : G.Vollstaendig) :
    ∀ r, G.liest r → ∃ w, G.rf w r := hv

/-- A write never reads from itself: a single `rf` edge is a coherence cycle. -/
theorem rfIrrefl (hk : RvwmoKonsistent G W) (a : E) : ¬ G.rf a a := by
  intro h
  exact hk.2.1 a (Relation.TransGen.single (Or.inr (Or.inl h)))

/-- An update writes, so modification order is total between its source and itself. -/
private theorem rmwSchreibt (u : E) (hu : G.istRmw u) : G.schreibt u := by
  unfold Graph.schreibt
  unfold Graph.istRmw at hu
  rw [hu]
  trivial

/-- The write an update reads precedes the update in modification order. A `mo` edge the other
    way closes the coherence cycle `u ->mo w ->rf u`. -/
theorem liestVorherVonModell (hk : RvwmoKonsistent G W) {w u : E}
    (hrf : G.rf w u) (hu : G.istRmw u) : G.mo w u := by
  have hw : G.schreibt w := hk.1.rf_schreibt w u hrf
  have hu' : G.schreibt u := rmwSchreibt G u hu
  have ho : G.ort w = G.ort u := hk.1.rf_ort w u hrf
  have hne : w ≠ u := by
    intro he
    exact rfIrrefl G W hk u (by simpa only [he] using hrf)
  rcases hk.1.mo_total w u hw hu' ho hne with hmo | hmo
  · exact hmo
  · exfalso
    exact hk.2.1 u (Relation.TransGen.tail
      (Relation.TransGen.single (Or.inl hmo)) (Or.inr (Or.inl hrf)))

/-- No write sits strictly between the source of an update and the update. The from-read edge
    `u ->rb w'` followed by `w' ->mo u` closes a coherence cycle. -/
theorem atomarVonModell (hk : RvwmoKonsistent G W) {w u w' : E}
    (hrf : G.rf w u) (_hu : G.istRmw u) (hmo : G.mo w w') : ¬ G.mo w' u := by
  intro hmo'
  have hne : u ≠ w' := by
    intro he
    exact hk.1.mo_irrefl w' (by simpa only [he] using hmo')
  have hrb : G.rb u w' := ⟨w, hrf, hmo, hne⟩
  exact hk.2.1 u (Relation.TransGen.tail
    (Relation.TransGen.single (Or.inr (Or.inr (Or.inl hrb)))) (Or.inl hmo'))

/-- The four IMM clauses that RVWMO discharges directly: shape, completeness, RMW atomicity and
    the source-before-update clause. Happens-before coherence and `ar` are the remaining ones. -/
theorem rvwmoToImmBasis (hk : RvwmoKonsistent G W) (hv : G.Vollstaendig) :
    G.Wohlgeformt ∧ (∀ r, G.liest r → ∃ w, G.rf w r) ∧
      (∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u) ∧
      (∀ w u, G.rf w u → G.istRmw u → G.mo w u) := by
  refine ⟨hk.1, hv, ?_, ?_⟩
  · intro w u w' hrf hu hmo
    exact atomarVonModell G W hk hrf hu hmo
  · intro w u hrf hu
    exact liestVorherVonModell G W hk hrf hu

/-- An IMM detour is a reads-from edge composed with a coherence-order edge; both are model steps,
    so the detour is a model path. Acyclicity then rules out an `ar` cycle through a detour. -/
theorem detour_in_modell_pfad {a b : E}
    (h : G.immDetour (G.rvwmoImmZusatz W) a b) :
    Relation.TransGen (modellSchritt G W) a b := by
  obtain ⟨_, w, hcoe, hrfe⟩ := h
  exact Relation.TransGen.trans
    (Relation.TransGen.single (coe_in_modell G W hcoe))
    (Relation.TransGen.single (rfe_in_modell G W hrfe))

/-- An IMM `ar` path whose steps are each a model *path* is a model path. This is the form in which
    `detour` and the `sw` core enter the acyclicity reduction; a single-step inclusion is too
    strong for them. -/
theorem ar_pfad_in_modell_pfad
    (hall : ∀ a b, G.immAr (G.rvwmoImmZusatz W) a b →
      Relation.TransGen (modellSchritt G W) a b)
    {a b : E} (h : Relation.TransGen (G.immAr (G.rvwmoImmZusatz W)) a b) :
    Relation.TransGen (modellSchritt G W) a b := by
  induction h with
  | single hs => exact hall _ _ hs
  | tail _ hs ih => exact Relation.TransGen.trans ih (hall _ _ hs)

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
