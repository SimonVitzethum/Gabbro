/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Pfad.lean
  Subject:   Mapping source happens-before paths to target order: a source `hb` path becomes a
             path whose steps are either target program order or the image of a source
             synchronises-with edge. Its first preserved-order segment is `ppo`; this lifts
             coherence and rules out happens-before cycles.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Korrekt

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type} {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- A target event is safe as the first node of a preserved-order step. -/
def Gut (G : Graph E Ort Wert) (a : E) : Prop := ¬ G.schreibt a ∨ G.barriere a

/-- The image of a source synchronises-with edge. -/
def SwBild (A : Abbildung H G g) (a b : E) : Prop :=
  ∃ x y : F, g x = a ∧ g y = b ∧ H.sw x y

/-- A step of a mapped happens-before path. -/
def SchrittBild (A : Abbildung H G g) (a b : E) : Prop := G.po a b ∨ SwBild A a b

/-- A path of mapped happens-before steps. -/
inductive PfadBild (A : Abbildung H G g) : E → E → Prop
| single {a b} (h : SchrittBild A a b) : PfadBild A a b
| tail {a b c} (h : SchrittBild A a b) (p : PfadBild A b c) : PfadBild A a c

namespace PfadBild

/-- Append a step at the end of a mapped path. -/
def append : PfadBild A a b → SchrittBild A b c → PfadBild A a c
| .single h1, h => .tail h1 (.single h)
| .tail h1 p, h => .tail h1 (p.append h)

/-- Any source happens-before path maps to a mapped path. -/
theorem vonHb (A : Abbildung H G g) {a b : F} (hh : H.hb a b) : PfadBild A (g a) (g b) := by
  induction hh with
  | single h =>
      rcases h with hp | hs
      · exact .single (Or.inl ((A.po _ _).1 hp))
      · exact .single (Or.inr ⟨_, _, rfl, rfl, hs⟩)
  | tail hpre hstep ih =>
      apply ih.append
      rcases hstep with hp | hs
      · exact Or.inl ((A.po _ _).1 hp)
      · exact Or.inr ⟨_, _, rfl, rfl, hs⟩

/-- A mapped path splits at its first synchronisation step. -/
theorem zerlege (hw : G.Wohlgeformt) {a b : E} (p : PfadBild A a b) :
    G.po a b ∨ ∃ c d : E, (a = c ∨ G.po a c) ∧ SwBild A c d ∧ (d = b ∨ PfadBild A d b) := by
  induction p with
  | single h =>
      rcases h with hp | hs
      · exact Or.inl hp
      · exact Or.inr ⟨_, _, Or.inl rfl, hs, Or.inl rfl⟩
  | tail h p' ih =>
      rcases h with hp | hs
      · rcases ih with hp' | ⟨x, y, hcx, hxy, hyb⟩
        · exact Or.inl (hw.po_trans _ _ _ hp hp')
        · refine Or.inr ⟨x, y, ?_, hxy, hyb⟩
          rcases hcx with rfl | hcx
          · exact Or.inr hp
          · exact Or.inr (hw.po_trans _ _ _ hp hcx)
      · rcases ih with hp' | ⟨x, y, hcx, hxy, hyb⟩
        · refine Or.inr ⟨_, _, Or.inl rfl, hs, Or.inr ?_⟩
          exact .single (Or.inl hp')
        · refine Or.inr ⟨_, _, Or.inl rfl, hs, Or.inr ?_⟩
          have hcb : PfadBild A _ b := by
            rcases hcx with rfl | hcx
            · have hcy : PfadBild A _ y := .single (Or.inr hxy)
              rcases hyb with rfl | hyb
              · exact hcy
              · exact hcy.append hyb
            · have hcy : PfadBild A _ y := .tail (Or.inl hcx) (.single (Or.inr hxy))
              rcases hyb with rfl | hyb
              · exact hcy
              · exact hcy.append hyb
          exact hcb

end PfadBild

/-- The target of a mapped synchronisation is safe as a first node. -/
theorem swBild_gut_rechts (A : Abbildung H G g) {a b : E} (h : SwBild A a b) : Gut G b := by
  obtain ⟨x, y, rfl, rfl, hs⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hschwanz⟩ := hs
  rcases hschwanz with ⟨rfl, hlb, _⟩ | ⟨_, _, _, hz⟩
  · by_cases hzaun : H.istZaun y
    · exact False.elim (by
        unfold Graph.istZaun at hzaun
        unfold Graph.liest at hlb
        rw [hzaun] at hlb
        contradiction)
    · by_cases hschr : H.schreibt y
      · exact Or.inr (A.rmw_barriere (H.xtso_istRmw_von_schreibt_liest hschr hlb))
      · exact Or.inl (fun hsw => hschr ((A.schreibt hzaun).2 hsw))
  · exact Or.inl (fun hsw => (A.zaun y hz.1).2.1 hsw)

/-- A release sequence of the source carried to target global order. -/
theorem rsBild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {w x : F} (hrs : H.Rs w x)
    {r : F} (hrf : H.rf x r) : G.ghb (g w) (g r) := by
  induction hrs generalizing r with
  | selbst _ _ => exact G.xtso_rf_ghb hk ((A.rf x r).1 hrf)
  | po hsw hp hsx ho _ =>
      have hnw : ¬ H.istZaun w := fun hz => (Abbildung.keinZaunSchreiben A hz) hsw
      have hnx : ¬ H.istZaun x := fun hz => (Abbildung.keinZaunSchreiben A hz) hsx
      have ho' : G.ort (g w) = G.ort (g x) :=
        (A.ort (a := w) hnw).symm.trans (ho.symm.trans (A.ort (a := x) hnx))
      have hwx : G.ghb (g w) (g x) :=
        G.ghb_von_ppo (G.ppo_von_po ((A.po w x).1 hp) (Or.inl ho'))
      exact G.ghb_trans hwx (G.xtso_rf_ghb hk ((A.rf x r).1 hrf))
  | rmw _ hrfx _ ih =>
      exact G.ghb_trans (ih hrfx) (G.xtso_rf_ghb hk ((A.rf x r).1 hrf))

/-- Program order from a safe node is preserved. -/
theorem ppo_von_gut {a b : E} (hg : Gut G a) (hp : G.po a b) : G.ppo a b := by
  rcases hg with hn | hb
  · exact G.ppo_von_po hp (Or.inr (Or.inl (fun hs => hn hs.1)))
  · exact G.ppo_nach_barriere hp hb

/-- The source of a mapped synchronisation is a write or a no-op fence: no target event reads it,
    unless it is a barrier. -/
theorem swBild_quelle (A : Abbildung H G g) {a b : E} (h : SwBild A a b) : ¬ G.liest a ∨ G.barriere a := by
  obtain ⟨x, y, rfl, rfl, hs⟩ := h
  obtain ⟨w, _, _, hkopf, _, _, _, _, _⟩ := hs
  rcases hkopf with ⟨rfl, hsw, _⟩ | ⟨hza, _, _⟩
  · by_cases hzaun : H.istZaun w
    · exact Or.inr (by
        unfold Graph.istZaun at hzaun
        unfold Graph.schreibt at hsw
        rw [hzaun] at hsw
        contradiction)
    · by_cases hrmw : H.istRmw w
      · exact Or.inr (A.rmw_barriere hrmw)
      · exact Or.inl (fun hl => hrmw (H.xtso_istRmw_von_schreibt_liest hsw ((A.liest hzaun).2 hl)))
  · by_cases hzaun : H.istZaun w
    · exact False.elim (by
        unfold Graph.istZaun at hzaun
        unfold Graph.istZaun at hza
        rw [hzaun] at hza
        contradiction)
    · exact Or.inl (fun hl => (A.zaun w hza.1).1 hl)

/-- Every program-order step into the source of a mapped synchronisation is preserved. -/
theorem ppo_in_swquelle (A : Abbildung H G g) {x c d : E} (h : SwBild A c d) (hp : G.po x c) : G.ppo x c := by
  rcases swBild_quelle A h with hnl | hb
  · exact G.ppo_von_po hp (Or.inr (Or.inl (fun hs => hnl hs.2)))
  · exact G.ppo_vor_barriere hp hb

/-- A source synchronises-with edge is target global happens-before. -/
theorem swBild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b : E} (h : SwBild A a b) : G.ghb a b := by
  obtain ⟨x, y, rfl, rfl, hs⟩ := h
  obtain ⟨w, u, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := hs
  have hwr : G.ghb (g w) (g r) := rsBild_ghb A hk hrs hrf
  rcases hkopf with ⟨rfl, _, _⟩ | ⟨hza, hp, _⟩
  · rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hp', hzb⟩
    · exact hwr
    · have hn : ¬ G.schreibt (g y) := fun hs' => (A.zaun y hzb.1).2.1 hs'
      exact G.ghb_trans hwr (G.ghb_von_ppo (G.ppo_von_po ((A.po r y).1 hp')
        (Or.inr (Or.inr (Or.inl hn)))))
  · have hn : ¬ G.schreibt (g x) := fun hs' => (A.zaun x hza.1).2.1 hs'
    have hxw : G.ghb (g x) (g w) := G.ghb_von_ppo (G.ppo_von_po ((A.po x w).1 hp)
      (Or.inr (Or.inr (Or.inl hn))))
    rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hp', hzb⟩
    · exact G.ghb_trans hxw hwr
    · have hn' : ¬ G.schreibt (g y) := fun hs' => (A.zaun y hzb.1).2.1 hs'
      exact G.ghb_trans (G.ghb_trans hxw hwr) (G.ghb_von_ppo (G.ppo_von_po ((A.po r y).1 hp')
        (Or.inr (Or.inr (Or.inl hn')))))

/-- A mapped path lifts to global happens-before when a program-order prefix from a safe node
    reaches its start. The recursion is on the path. -/
theorem pfbild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b c : E}
    (hp : a = b ∨ G.po a b) (ha : Gut G a) (p : PfadBild A b c) : G.ghb a c := by
  cases p with
  | single h =>
      rcases h with hpo | hsw
      · have hpoac : G.po a _ := by
          rcases hp with rfl | hp
          · exact hpo
          · exact hk.wf.po_trans _ _ _ hp hpo
        exact G.ghb_von_ppo (ppo_von_gut ha hpoac)
      · rcases hp with rfl | hp
        · exact swBild_ghb A hk hsw
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_von_gut ha hp)) (swBild_ghb A hk hsw)
  | tail h p' =>
      rcases h with hpo | hsw
      · have hp' : a = _ ∨ G.po a _ := by
          rcases hp with rfl | hp
          · exact Or.inr hpo
          · exact Or.inr (hk.wf.po_trans _ _ _ hp hpo)
        exact pfbild_ghb A hk hp' ha p'
      · rcases hp with rfl | hp
        · exact G.ghb_trans (swBild_ghb A hk hsw)
            (pfbild_ghb A hk (Or.inl rfl) (swBild_gut_rechts A hsw) p')
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_von_gut ha hp))
            (G.ghb_trans (swBild_ghb A hk hsw)
              (pfbild_ghb A hk (Or.inl rfl) (swBild_gut_rechts A hsw) p'))
termination_by p

/-- A source happens-before path lifts to target global happens-before when its start is safe or
    its endpoints have one location. -/
theorem abbildung_hb_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b : F}
    (hcond : Gut G (g a) ∨ G.ort (g a) = G.ort (g b)) (hh : H.hb a b) : G.ghb (g a) (g b) := by
  have p : PfadBild A (g a) (g b) := PfadBild.vonHb A hh
  rcases PfadBild.zerlege hk.wf p with hp | ⟨c, d, hac, hsw, hdb⟩
  · rcases hcond with hgut | ho
    · exact G.ghb_von_ppo (ppo_von_gut hgut hp)
    · exact G.ghb_von_ppo (G.ppo_von_po hp (Or.inl ho))
  · have hcd : G.ghb c d := swBild_ghb A hk hsw
    have htail : d = g b ∨ G.ghb d (g b) := by
      rcases hdb with rfl | hdb
      · exact Or.inl rfl
      · exact Or.inr (pfbild_ghb A hk (Or.inl rfl) (swBild_gut_rechts A hsw) hdb)
    rcases hac with rfl | hpac
    · rcases htail with rfl | hdtail
      · exact hcd
      · exact G.ghb_trans hcd hdtail
    · have hac' : G.ghb (g a) c := G.ghb_von_ppo (ppo_in_swquelle A hsw hpac)
      rcases htail with rfl | hdtail
      · exact G.ghb_trans hac' hcd
      · exact G.ghb_trans (G.ghb_trans hac' hcd) hdtail

/-- Extended coherence preserves location. -/
theorem eco_ort (hk : G.XtsoKonsistent) {a b : E} (he : G.eco a b) : G.ort a = G.ort b := by
  induction he with
  | single h =>
      rcases h with hrf | hm | hr
      · exact hk.wf.rf_ort _ _ hrf
      · exact hk.wf.mo_ort _ _ hm
      · exact G.rb_ort hk.wf hr
  | tail h1 h2 ih1 ih2 => exact ih1.trans ih2

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
