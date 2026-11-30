/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Beziehung.lean
  Subject:   Target-side relation lemmas for the RC11-to-x86-TSO lowering: every reads-from,
             modification-order, from-read, release-sequence and synchronises-with edge of an
             x86-TSO execution lies in global happens-before. These are facts about
             `XtsoKonsistent` alone and are reused by every part of the correctness proof.

  Source: Owens/Sarkar/Sewell 2009; Sewell et al., CACM 2010 (x86-TSO), the preserved order and
  the three external communication relations of the hardware row.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Abbildung

@[expose] public section

namespace Gabbro.Core.Speicher.Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert)

/-- An access that both reads and writes is an update. -/
theorem xtso_istRmw_von_schreibt_liest {a : E} (hs : G.schreibt a) (hl : G.liest a) : G.istRmw a := by
  cases ha : (G.lab a).art with
  | lesen =>
      change (G.lab a).art.schreibt at hs
      rw [ha] at hs
      contradiction
  | schreiben =>
      change (G.lab a).art.liest at hl
      rw [ha] at hl
      contradiction
  | rmw => exact ha
  | aussen =>
      change (G.lab a).art.schreibt at hs
      rw [ha] at hs
      contradiction
  | zaun =>
      change (G.lab a).art.schreibt at hs
      rw [ha] at hs
      contradiction

/-- Reads-from is global happens-before. -/
theorem xtso_rf_ghb (hk : G.XtsoKonsistent) {w r : E} (hrf : G.rf w r) : G.ghb w r := by
  by_cases he : G.extern w r
  · exact G.ghb_von_rfe (G.rfe_von_rf hrf he)
  · have hgl : w = r ∨ G.po w r ∨ G.po r w := by
      by_cases h1 : w = r
      · exact Or.inl h1
      · by_cases h2 : G.po w r
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : G.po r w
          · exact Or.inr (Or.inr h3)
          · exact False.elim (he (fun h : w = r ∨ G.po w r ∨ G.po r w => by
              rcases h with h | h | h
              · exact h1 h
              · exact h2 h
              · exact h3 h))
    rcases hgl with rfl | hp | hp
    · have hw : G.schreibt w := hk.wf.rf_schreibt _ _ hrf
      have hl : G.liest w := hk.wf.rf_liest _ _ hrf
      have hu : G.istRmw w := G.xtso_istRmw_von_schreibt_liest hw hl
      exact False.elim (hk.wf.mo_irrefl w (hk.liest_vorher w w hrf hu))
    · have ho : G.ort w = G.ort r := hk.wf.rf_ort _ _ hrf
      exact G.ghb_von_ppo (G.ppo_von_po hp (Or.inl ho))
    · have ho : G.ort r = G.ort w := (hk.wf.rf_ort _ _ hrf).symm
      exact False.elim (hk.kohaerent r w hp ho (G.eco_von_rf hrf))

/-- Modification order is global happens-before; the internal direction is fixed by the FIFO
    write buffer of a context. -/
theorem xtso_mo_ghb (hk : G.XtsoKonsistent) {a b : E} (hm : G.mo a b) : G.ghb a b := by
  by_cases he : G.extern a b
  · exact G.ghb_von_coe (G.coe_von_mo hm he)
  · have hgl : a = b ∨ G.po a b ∨ G.po b a := by
      by_cases h1 : a = b
      · exact Or.inl h1
      · by_cases h2 : G.po a b
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : G.po b a
          · exact Or.inr (Or.inr h3)
          · exact False.elim (he (fun h : a = b ∨ G.po a b ∨ G.po b a => by
              rcases h with h | h | h
              · exact h1 h
              · exact h2 h
              · exact h3 h))
    have hs := hk.wf.mo_schreibt _ _ hm
    rcases hgl with rfl | hp | hp
    · exact False.elim (hk.wf.mo_irrefl a hm)
    · by_cases hb : G.istRmw b
      · exact G.ghb_von_ppo (G.ppo_vor_barriere hp (Or.inr hb))
      · exact G.ghb_von_ppo (G.ppo_von_po hp
          (Or.inl (fun hc => hb (G.xtso_istRmw_von_schreibt_liest hs.2 hc.2))))
    · have ho : G.ort b = G.ort a := (hk.wf.mo_ort _ _ hm).symm
      have hm' : G.mo b a := hk.fifo b a hp hs.2 hs.1 ho
      exact False.elim (hk.wf.mo_irrefl a (hk.wf.mo_trans a b a hm hm'))

/-- From-read is global happens-before. -/
theorem xtso_rb_ghb (hk : G.XtsoKonsistent) {r w : E} (hr : G.rb r w) : G.ghb r w := by
  obtain ⟨w', hrf, hm, hne⟩ := hr
  have hr_all : G.rb r w := ⟨w', hrf, hm, hne⟩
  have hort : G.ort r = G.ort w := (hk.wf.rf_ort w' r hrf).symm.trans (hk.wf.mo_ort w' w hm)
  by_cases he : G.extern r w
  · exact G.ghb_von_fre (G.fre_von_rb hr_all he)
  · have hgl : r = w ∨ G.po r w ∨ G.po w r := by
      by_cases h1 : r = w
      · exact Or.inl h1
      · by_cases h2 : G.po r w
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : G.po w r
          · exact Or.inr (Or.inr h3)
          · exact False.elim (he (fun h : r = w ∨ G.po r w ∨ G.po w r => by
              rcases h with h | h | h
              · exact h1 h
              · exact h2 h
              · exact h3 h))
    rcases hgl with rfl | hp | hp
    · exact False.elim (hne rfl)
    · by_cases hr : G.istRmw r
      · exact G.ghb_von_ppo (G.ppo_nach_barriere hp (Or.inr hr))
      · have hl : G.liest r := hk.wf.rf_liest _ _ hrf
        exact G.ghb_von_ppo (G.ppo_von_po hp
          (Or.inl (fun hc => hr (G.xtso_istRmw_von_schreibt_liest hc.1 hl))))
    · exact False.elim (hk.kohaerent w r hp hort.symm (G.eco_von_rb hr_all))

/-- Extended coherence order lies in global happens-before. -/
theorem xtso_eco_ghb (hk : G.XtsoKonsistent) {a b : E} (he : G.eco a b) : G.ghb a b := by
  have hstep : ∀ x y : E, G.ecoSchritt x y → G.ghb x y := by
    intro x y hxy
    rcases hxy with hrf | hm | hr
    · exact G.xtso_rf_ghb hk hrf
    · exact G.xtso_mo_ghb hk hm
    · exact G.xtso_rb_ghb hk hr
  have hpfad : Relation.TransGen G.ghb a b := transGen_mono hstep he
  exact transGen_von_trans (r := G.ghb) (fun _ _ _ h1 h2 => G.ghb_trans h1 h2) hpfad

/-- A release sequence carries global happens-before from its head to the reading acquire. -/
theorem xtso_rs_rf_ghb (hk : G.XtsoKonsistent) {w x : E} (hrs : G.Rs w x) {r : E}
    (hrf : G.rf x r) : G.ghb w r := by
  induction hrs generalizing r with
  | selbst _ _ => exact G.xtso_rf_ghb hk hrf
  | po _ hp hsx ho _ =>
      have hwx : G.ghb _ _ := by
        by_cases hx : G.istRmw x
        · exact G.ghb_von_ppo (G.ppo_vor_barriere hp (Or.inr hx))
        · exact G.ghb_von_ppo (G.ppo_von_po hp
            (Or.inl (fun hc => hx (G.xtso_istRmw_von_schreibt_liest hsx hc.2))))
      exact G.ghb_trans hwx (G.xtso_rf_ghb hk hrf)
  | rmw _ hrfx _ ih =>
      exact G.ghb_trans (ih hrfx) (G.xtso_rf_ghb hk hrf)

/-- Every synchronises-with edge is global happens-before. A release head is a write or a
    synchronising fence, and an acquire tail is a read or a synchronising fence. -/
theorem xtso_sw_ghb (hk : G.XtsoKonsistent) {a b : E} (hsw : G.sw a b) : G.ghb a b := by
  obtain ⟨w, x, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := hsw
  have hwr : G.ghb w r := G.xtso_rs_rf_ghb hk hrs hrf
  rcases hkopf with ⟨rfl, _, _⟩ | ⟨hza, hp, _⟩
  · rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hp', hzb⟩
    · exact hwr
    · exact G.ghb_trans hwr (G.ghb_von_ppo (G.ppo_vor_barriere hp' (Or.inl hzb.1)))
  · have haw : G.ghb a w := G.ghb_von_ppo (G.ppo_nach_barriere hp (Or.inl hza.1))
    rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hp', hzb⟩
    · exact G.ghb_trans haw hwr
    · exact G.ghb_trans (G.ghb_trans haw hwr)
        (G.ghb_von_ppo (G.ppo_vor_barriere hp' (Or.inl hzb.1)))

/-- A happens-before path is either plain program order or splits at a synchronises-with step:
    `po a b`, or `hb a c`, `sw c d`, `hb d b` (a degenerate end is covered by `hb` where
    possible; the reflexive case is carried by an equality). -/
theorem xtso_hb_zerlege (hk : G.XtsoKonsistent) {a b : E} (hh : G.hb a b) :
    G.po a b ∨ ∃ c d : E, (a = c ∨ G.hb a c) ∧ G.sw c d ∧ (d = b ∨ G.hb d b) := by
  induction hh with
  | single h =>
      rcases h with hp | hs
      · exact Or.inl hp
      · exact Or.inr ⟨_, _, Or.inl rfl, hs, Or.inl rfl⟩
  | tail hpre hstep ih =>
      rcases ih with hp1 | ⟨x, y, hax, hxy, hyc⟩
      · rcases hstep with hp2 | hs
        · exact Or.inl (hk.wf.po_trans _ _ _ hp1 hp2)
        · exact Or.inr ⟨_, _, Or.inr (G.hb_von_po hp1), hs, Or.inl rfl⟩
      · rcases hstep with hp2 | hs
        · refine Or.inr ⟨x, y, hax, hxy, ?_⟩
          rcases hyc with rfl | hyc
          · exact Or.inr (G.hb_von_po hp2)
          · exact Or.inr (G.hb_trans hyc (G.hb_von_po hp2))
        · refine Or.inr ⟨_, _, ?_, hs, Or.inl rfl⟩
          have hay : G.hb a y := by
            rcases hax with rfl | hax
            · exact G.hb_von_sw hxy
            · exact G.hb_trans hax (G.hb_von_sw hxy)
          exact Or.inr (by
            rcases hyc with rfl | hyc
            · exact hay
            · exact G.hb_trans hay hyc)

end Gabbro.Core.Speicher.Graph
