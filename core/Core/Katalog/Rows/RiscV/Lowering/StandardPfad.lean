/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/StandardPfad.lean
  Subject:   ORDERED PATHS of the cheap lowering. RVWMO's ordered-before relation alone does not carry
             internal reads-from or a plain same-location program-order edge, so the proof relation is
             the transitive closure of `rvwmoOb` together with the target's extended coherence. This
             module derives the lemmas that hold for the cheap mapping without any extra premise: a
             release sequence reaches an equal or ordered-before image, a classic synchronisation
             reaches an equal, ordered-before or coherence image, and a coherence cycle whose
             happens-before side is plain program order is already excluded by the target's coherence
             axiom.
  -/
module

public import Core.Katalog.Rows.RiscV.Lowering.StandardVergleich

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {W : Welt F} {ab : E → F}

namespace LowerRiscVStandard

/-- **One step of the combined target relation** the cheap lowering needs: ordered-before or one
     extended-coherence step. Neither disjunct alone carries every mapped edge, so the proof relation
     is its transitive closure. -/
def ObOderKohSchritt (H : Graph F Ort Wert) (W : Welt F) (a b : F) : Prop :=
  rvwmoOb H W a b ∨ kohaerenzSchritt H W a b

/-- An ordered-before step is a combined step. -/
theorem obInObOderKoh {a b : F} (h : rvwmoOb H W a b) : ObOderKohSchritt H W a b := Or.inl h

/-- A coherence step is a combined step. -/
theorem kohInObOderKoh {a b : F} (h : kohaerenzSchritt H W a b) : ObOderKohSchritt H W a b :=
  Or.inr h

/-- A transitive chain of combined steps stays a transitive chain. -/
theorem obOderKoh_trans {a b c : F} (h1 : Relation.TransGen (ObOderKohSchritt H W) a b)
    (h2 : Relation.TransGen (ObOderKohSchritt H W) b c) :
    Relation.TransGen (ObOderKohSchritt H W) a c := Relation.TransGen.trans h1 h2

/-- **A release sequence reaches an equal or ordered-before image.** The program-order member uses
     rule 1 (both endpoints write at one location) and the update member uses modification order;
     neither uses the over-fenced `poSicherung` field. -/
theorem rsObOderGleichStandard (L : LowerRiscVStandard G H W ab) (hk : RvwmoKonsistent H W)
    {w x : E} (h : G.Rs w x) : ab w = ab x ∨ rvwmoOb H W (ab w) (ab x) := by
  induction h with
  | selbst hs hat => exact Or.inl rfl
  | po hsw hpo hsx ho hat =>
      rename_i x₁
      right
      have hmem : mem H W (ab w) := Or.inr ((L.schreibt w).2 hsw)
      have hpol : poLoc H W (ab w) (ab x₁) := by
        exact ⟨(L.einbettung.po w x₁).1 hpo, by rw [L.ort w, L.ort x₁, ← ho]⟩
      have hschr : schreibe H W (ab x₁) := (L.schreibt x₁).2 hsx
      have hp1 : ppo1 H W (ab w) (ab x₁) := ⟨hmem, hpol, hschr⟩
      exact LowerRiscV.obVonPpo (by
        simp only [ppo]
        exact Or.inl hp1)
  | rmw hrs hrf hu ih =>
      right
      have hmo := L.liest_vorher hk hrf hu
      rcases ih with heq | hob
      · rw [heq]
        exact LowerRiscV.obVonMo ((L.einbettung.mo _ _).1 hmo)
      · exact LowerRiscV.rvwmoOb_trans hob (LowerRiscV.obVonMo ((L.einbettung.mo _ _).1 hmo))

/-- **A classic synchronisation reaches an equal image or a combined path.** The final reads-from
     edge is ordered-before when external and a coherence step when internal: an internal reads-from
     edge is program order at one location by `rfInternPo` and the embedding. -/
theorem swKlassischObOderKoh (L : LowerRiscVStandard G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (h : G.sw a b) (ha : G.liest a ∨ G.schreibt a) (hb : G.liest b ∨ G.schreibt b) :
    ab a = ab b ∨ Relation.TransGen (ObOderKohSchritt H W) (ab a) (ab b) := by
  obtain ⟨_, _, _, _, x, hrs, hrf⟩ := sw_klassisch (LowerRiscV.memNichtZaun ha)
    (LowerRiscV.memNichtZaun hb) h
  have hxob := L.rsObOderGleichStandard hk hrs
  have hxr : Relation.TransGen (ObOderKohSchritt H W) (ab x) (ab b) := by
    rcases L.rfInObOderPo hrf with hrfob | hpo
    · exact Relation.TransGen.single (obInObOderKoh hrfob)
    · have ho : H.ort (ab x) = H.ort (ab b) := hk.1.rf_ort _ _ ((L.einbettung.rf x b).1 hrf)
      have hpol : poLoc H W (ab x) (ab b) := ⟨(L.einbettung.po x b).1 hpo, ho⟩
      exact Relation.TransGen.single (kohInObOderKoh (Or.inr (Or.inr (Or.inr hpol))))
  rcases hxob with heq | hob
  · rw [heq]
    exact Or.inr hxr
  · exact Or.inr (obOderKoh_trans (Relation.TransGen.single (obInObOderKoh hob)) hxr)

/-- **Coherence with a plain program-order prefix.** A same-location program-order edge followed by
     extended coherence closes a cycle in the target's coherence relation, which RVWMO forbids. -/
theorem kohaerentVonPo (L : LowerRiscVStandard G H W ab) (hk : RvwmoKonsistent H W)
    {a b : E} (hpo : G.po a b) (hort : G.ort a = G.ort b) (he : G.eco b a) : False := by
  have hpol : poLoc H W (ab a) (ab b) := by
    exact ⟨(L.einbettung.po a b).1 hpo, by rw [L.ort a, L.ort b, hort]⟩
  have hkoh1 : kohaerenzSchritt H W (ab a) (ab b) := Or.inr (Or.inr (Or.inr hpol))
  have hzyklus : Relation.TransGen (kohaerenzSchritt H W) (ab a) (ab a) :=
    Relation.TransGen.trans (Relation.TransGen.single hkoh1) (L.ecoInKoh he)
  exact hk.2.1 (ab a) hzyklus

end LowerRiscVStandard

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
