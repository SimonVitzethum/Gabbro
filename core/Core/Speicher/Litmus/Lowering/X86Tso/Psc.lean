/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Psc.lean
  Subject:   Lifting partial SC: every source `psc` edge is target global happens-before. An SC
             store is followed by MFENCE before any later source event (or is itself a LOCK'd op),
             an SC fence is MFENCE, and an SC load preserves every program-order pair except a
             plain write to a different location, which a preceding SC store has already drained.
             Acyclicity of `psc` therefore follows from acyclicity of target `ghb`.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Azyklisch

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type}
variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- An SC access or SC fence orders everything after it in program order: a store by the inserted
    MFENCE (or LOCK), a load or fence by preserved program order. -/
theorem sc_po_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a x : F}
    (hsca : H.sc a) (hp : H.po a x) : G.ghb (g a) (g x) := by
  by_cases hza : H.istZaun a
  · have hbarr : G.barriere (g a) := A.scZaun_barriere a ⟨hza, hsca⟩
    exact G.ghb_von_ppo (G.ppo_nach_barriere ((A.po a x).1 hp) hbarr)
  · by_cases hsw : H.schreibt a
    · rcases A.scSchreiben a x hsw hsca hp with hbarr | ⟨z, hbz, hpaz, hzx⟩
      · exact G.ghb_von_ppo (G.ppo_nach_barriere ((A.po a x).1 hp) hbarr)
      · exact G.ghb_trans (G.ghb_von_ppo (G.ppo_vor_barriere hpaz hbz))
          (G.ghb_von_ppo (G.ppo_nach_barriere hzx hbz))
    · exact G.ghb_von_ppo (G.ppo_von_po ((A.po a x).1 hp)
        (Or.inr (Or.inl (fun hs => hsw ((A.schreibt hza).2 hs.1)))))

/-- The SC base is either happens-before or coherence. -/
theorem scb_hb_oder_eco {c d : F} (h : H.scb c d) : H.hb c d ∨ H.eco c d := by
  rcases h with hp | h2 | h3 | hmo | hrb
  · exact Or.inl (H.hb_von_po hp)
  · obtain ⟨x, y, hcx, hox, hxy, hyd, hoy⟩ := h2
    exact Or.inl (H.hb_trans (H.hb_von_po hcx) (H.hb_trans hxy (H.hb_von_po hyd)))
  · exact Or.inl h3.1
  · exact Or.inr (H.eco_von_mo hmo)
  · exact Or.inr (H.eco_von_rb hrb)

/-- With SC accesses at both ends, the SC base lifts to target global happens-before. -/
theorem scb_ghb_sc (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {c d : F} (hscb : H.scb c d) (hsc : H.sc c) (hsd : H.sc d) : G.ghb (g c) (g d) := by
  rcases hscb with hpo | h2 | h3 | hmo | hrb
  · exact sc_po_ghb A hk hsc hpo
  · obtain ⟨x, y, hcx, hox, hxy, hyd, hoy⟩ := h2
    have hhb : H.hb c d := H.hb_trans (H.hb_von_po hcx) (H.hb_trans hxy (H.hb_von_po hyd))
    rcases hb_ghb_oder_po A hk hw hhb with hghb | hpo'
    · exact hghb
    · exact sc_po_ghb A hk hsc hpo'
  · by_cases hzc : H.istZaun c
    · have hbarr : G.barriere (g c) := A.scZaun_barriere c ⟨hzc, hsc⟩
      exact abbildung_hb_ghb A hk hw (Or.inl (Or.inr hbarr)) h3.1
    · by_cases hzd : H.istZaun d
      · have hbarr : G.barriere (g d) := A.scZaun_barriere d ⟨hzd, hsd⟩
        exact abbildung_hb_ghb A hk hw (Or.inr (Or.inl hbarr)) h3.1
      · have ho : G.ort (g c) = G.ort (g d) := by
          rw [← A.ort (a := c) hzc, ← A.ort (a := d) hzd]
          exact h3.2
        exact abbildung_hb_ghb A hk hw (Or.inr (Or.inr ho)) h3.1
  · exact G.xtso_mo_ghb hk ((A.mo c d).1 hmo)
  · exact G.xtso_rb_ghb hk (A.rb hrb)

/-- The SC base of a `pscBasis` lifts, using the SC fence at either end when present. -/
theorem pscBasis_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {a b : F} (h : H.pscBasis a b) : G.ghb (g a) (g b) := by
  rcases h with ⟨c, d, hscb, hleft, hright⟩
  have hlink_r : d = b ∨ G.ghb (g d) (g b) := by
    rcases hright with ⟨hscb', hdb⟩ | ⟨hzd, hpdb⟩
    · subst d
      exact Or.inl rfl
    · have hbarr : G.barriere (g b) := A.scZaun_barriere b ⟨hzd.1, hzd.2⟩
      rcases hpdb with rfl | hhb
      · exact Or.inl rfl
      · exact Or.inr (abbildung_hb_ghb A hk hw (Or.inr (Or.inl hbarr)) hhb)
  have hacd : G.ghb (g a) (g d) := by
    rcases scb_hb_oder_eco hscb with hhb_cd | heco_cd
    · rcases hleft with ⟨hsc, hac⟩ | ⟨hza, hpac⟩
      · subst c
        rcases hb_ghb_oder_po A hk hw hhb_cd with hghb | hpo'
        · exact hghb
        · exact sc_po_ghb A hk hsc hpo'
      · have hbarr : G.barriere (g a) := A.scZaun_barriere a ⟨hza.1, hza.2⟩
        rcases hpac with rfl | hhb
        · exact abbildung_hb_ghb A hk hw (Or.inl (Or.inr hbarr)) hhb_cd
        · exact abbildung_hb_ghb A hk hw (Or.inl (Or.inr hbarr)) (H.hb_trans hhb hhb_cd)
    · rcases hleft with ⟨hsc, hac⟩ | ⟨hza, hpac⟩
      · subst c
        exact G.xtso_eco_ghb hk (A.eco heco_cd)
      · have hbarr : G.barriere (g a) := A.scZaun_barriere a ⟨hza.1, hza.2⟩
        rcases hpac with rfl | hhb
        · exact G.xtso_eco_ghb hk (A.eco heco_cd)
        · exact G.ghb_trans (abbildung_hb_ghb A hk hw (Or.inl (Or.inr hbarr)) hhb)
            (G.xtso_eco_ghb hk (A.eco heco_cd))
  rcases hlink_r with rfl | hrg
  · exact hacd
  · exact G.ghb_trans hacd hrg

/-- An SC fence link lifts through happens-before and coherence. -/
theorem pscZaun_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {a b : F} (h : H.pscZaun a b) : G.ghb (g a) (g b) := by
  rcases h with ⟨hza, hzb, hrest⟩
  have hbarr_a : G.barriere (g a) := A.scZaun_barriere a hza
  rcases hrest with hhb | ⟨c, d, hhb_ac, heco_cd, hhb_db⟩
  · exact abbildung_hb_ghb A hk hw (Or.inl (Or.inr hbarr_a)) hhb
  · have hbarr_b : G.barriere (g b) := A.scZaun_barriere b hzb
    have hac : G.ghb (g a) (g c) := abbildung_hb_ghb A hk hw (Or.inl (Or.inr hbarr_a)) hhb_ac
    have hcd : G.ghb (g c) (g d) := G.xtso_eco_ghb hk (A.eco heco_cd)
    have hdb : G.ghb (g d) (g b) := abbildung_hb_ghb A hk hw (Or.inr (Or.inl hbarr_b)) hhb_db
    exact G.ghb_trans hac (G.ghb_trans hcd hdb)

/-- Every source `psc` edge is target global happens-before. -/
theorem psc_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {a b : F} (h : H.psc a b) : G.ghb (g a) (g b) :=
  Or.elim h (pscBasis_ghb A hk hw) (pscZaun_ghb A hk hw)

/-- **SC under the lowering.** A source `psc` cycle would map to a target `ghb` cycle. -/
theorem xlower_psc (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt) :
    Azyklisch H.psc :=
  azyklisch_abbild g (fun a b h => psc_ghb A hk hw h) hk.ghb

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
