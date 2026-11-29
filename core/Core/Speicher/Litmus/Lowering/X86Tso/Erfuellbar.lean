/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Erfuellbar.lean
  Subject:   Satisfiability of the x86-TSO lowering: a nonempty source graph with two unrelated
             contexts whose lowering is x86-TSO consistent. The identity mapping suffices: in
             `rlx` every source access becomes one MOV, with no barrier to insert.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Korrekt
public import Core.Speicher.Litmus.X86Tso.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

open SbEv

/-- **The lowering relation is satisfiable with two contexts.** The store-buffering graph in
    `rlx` maps to itself: every access is one MOV, there is no fence and no update, and the two
    writes `a₁`, `a₂` are program-order incomparable. -/
def XLowerErfuellbarAussage : Prop :=
  ∃ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g ∧ G.XtsoKonsistent ∧ ∃ a b : F, a ≠ b ∧ ¬ H.po a b ∧ ¬ H.po b a

theorem xlower_erfuellbar : XLowerErfuellbarAussage := by
  refine ⟨SbEv, SbEv, Bool, Nat, sbGraph .rlx, sbGraph .rlx, id, ?_,
    sbXtsoKonsistent .rlx, a1, a2, ?_, ?_, ?_⟩
  · refine { inj := ?_, lab := ?_, zaun := ?_, po := ?_, rf := ?_, mo := ?_,
      scSchreiben := ?_, scZaun := ?_ }
    · intro a b h
      exact h
    · intro a h
      rfl
    · intro a hz
      exact False.elim (sb_kein_zaun .rlx a hz)
    · intro a b
      Iff.rfl
    · intro a b
      Iff.rfl
    · intro a b
      Iff.rfl
    · intro a b hsa hsc hpo
      cases a <;> simp only [Graph.sc, Graph.modus, sbLab] at hsc
    · intro a hza
      exact False.elim (sb_kein_zaun .rlx a hza.1)
  · decide
  · change ¬ sbPo a1 a2
    decide
  · change ¬ sbPo a2 a1
    decide

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
