/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Hb.lean
  Subject:   HAPPENS-BEFORE WITHOUT AN ORDERING HYPOTHESIS. A synchronisation is a `po ∪ rf` path
              (its release sequence consists of program-order and reads-from steps and both fence
              ends are program-order), so every `hb` step is a nonempty `po ∪ rf` path. The row's
              no-thin-air axiom, already carried by the mapping, therefore makes `hb` irreflexive.
              Another consequence of the strengthened context clause is that an internal coherence
              step is program order.
  -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Korrekt

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} {G : Graph E Ort Wert} {H : Graph F Ort Wert}
  {Z : a64Zusatz F} {ab : E → F}

namespace LowerAArch64

/-- A reflexive-transitive path is either empty or a nonempty transitive path. -/
theorem reflTransGen_oder_gleich {r : E → E → Prop} {a b : E}
    (h : Relation.ReflTransGen r a b) : a = b ∨ Relation.TransGen r a b := by
  induction h with
  | refl => exact Or.inl rfl
  | tail hprev hstep ih =>
      rcases ih with rfl | ht
      · exact Or.inr (.single hstep)
      · exact Or.inr (ht.tail hstep)

/-- An empty-or-nonempty path followed by a nonempty path is nonempty. -/
theorem reflTransGen_kette {r : E → E → Prop} {a b c : E}
    (h1 : Relation.ReflTransGen r a b) (h2 : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  rcases reflTransGen_oder_gleich h1 with rfl | ht
  · exact h2
  · exact ht.trans h2

/-- A nonempty path followed by an empty-or-nonempty path is nonempty. -/
theorem kette_reflTransGen {r : E → E → Prop} {a b c : E}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  rcases reflTransGen_oder_gleich h2 with rfl | ht
  · exact h1
  · exact h1.trans ht

/-- A synchronisation is a nonempty `po ∪ rf` path: its head and tail fences contribute program
    order, its release sequence contributes program order and reads-from, and its central edge is
    a reads-from edge. -/
theorem sw_in_porf {a b : E} (h : G.sw a b) : Relation.TransGen G.porf a b := by
  obtain ⟨w, x, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := h
  have h1 : Relation.ReflTransGen G.porf a w := by
    rcases hkopf with ⟨rfl, _, _⟩ | ⟨_, hpo, _⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl hpo)
  have h2all : ∀ (w' x' : E), G.Rs w' x' → Relation.ReflTransGen G.porf w' x' := by
    intro w' x' hrs'
    induction hrs' with
    | selbst _ _ => exact Relation.ReflTransGen.refl
    | po _ hpo _ _ _ => exact Relation.ReflTransGen.single (Or.inl hpo)
    | rmw _ hrfu _ ih => exact Relation.ReflTransGen.tail ih (Or.inr hrfu)
  have h2 : Relation.ReflTransGen G.porf w x := h2all w x hrs
  have h3 : Relation.TransGen G.porf x r := .single (Or.inr hrf)
  have h4 : Relation.ReflTransGen G.porf r b := by
    rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hpo, _⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (Or.inl hpo)
  exact kette_reflTransGen (reflTransGen_kette h1 (reflTransGen_kette h2 h3)) h4

/-- One happens-before step is a nonempty `po ∪ rf` path. -/
theorem hbSchritt_in_porf {a b : E} (h : G.hbSchritt a b) : Relation.TransGen G.porf a b := by
  rcases h with hpo | hsw
  · exact .single (Or.inl hpo)
  · exact sw_in_porf hsw

/-- Happens-before is contained in the transitive closure of `po ∪ rf`. -/
theorem hb_in_porf {a b : E} (h : G.hb a b) : Relation.TransGen G.porf a b := by
  induction h with
  | single h => exact hbSchritt_in_porf h
  | tail _ h2 ih => exact ih.trans (hbSchritt_in_porf h2)

/-- **Happens-before is irreflexive, from the mapping alone.** A source `hb` loop would be a
    `po ∪ rf` loop, which the mapping already excludes. -/
theorem hb_irrefl_aus_abbildung (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z) :
    ∀ a, ¬ G.hb a a := by
  intro a ha
  exact L.ohneLB_aus_abbildung hk a (hb_in_porf ha)

/-- An internal coherence step is program order: the context clause makes its two endpoints
    program-ordered, and the opposite orientation would close an internal-visibility cycle because
    the step stays at one location. -/
theorem internSchritt_eco_po (L : LowerAArch64 G H Z ab) (hk : H.a64AArch64Konsistent Z)
    (hw : G.Wohlgeformt) {a b : E} (h : G.ecoSchritt a b)
    (hgl : Z.gleich (ab a) (ab b)) : G.po a b := by
  have hne : a ≠ b := by
    intro he
    subst b
    exact hk.intern (ab a) (.single (L.eco_schritt_intern h))
  rcases L.gleich_po a b hgl with heq | hpo | hpo
  · exact False.elim (hne heq)
  · exact hpo
  · exfalso
    have hort : G.ort a = G.ort b := ecoSchritt_ort hw h
    have hiol : H.a64poLoc (ab b) (ab a) := by
      refine ⟨(L.einbettung.po b a).1 hpo, ?_⟩
      rw [L.ort b, L.ort a]
      exact hort.symm
    have hintern : H.a64internSchritt (ab a) (ab b) := L.eco_schritt_intern h
    exact hk.intern (ab a) (Relation.TransGen.tail (.single hintern) (Or.inl hiol))

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
