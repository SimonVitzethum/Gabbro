/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Pfad.lean
  Subject:   Mapping source happens-before into target global order. A source `hb` path becomes a
             target path whose steps are program order or the image of a synchronises-with edge.
             Induction from the front keeps the starting node generalized: program order into the
             source of a synchronisation is preserved because that source writes or bars, and every
             step out of a synchronisation target is preserved because that target reads or bars.
             A plain program-order path lifts when its start is safe, its target bars, or both ends
             have one location.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Beziehung

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type}
variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- A target event is safe as the first node of a preserved-order step: it does not write, or it
    is a barrier (a fence or a LOCK'd update). -/
def Gut (G : Graph E Ort Wert) (a : E) : Prop := ¬ G.schreibt a ∨ G.barriere a

/-- The image of a source synchronises-with edge. -/
def SwBild (A : Abbildung H G g) (a b : E) : Prop :=
  ∃ x y : F, g x = a ∧ g y = b ∧ H.sw x y

/-- A source happens-before path, with the source graph as an explicit parameter. -/
inductive HbPfad (H : Graph F Ort Wert) : F → F → Prop where
  | single {a b : F} (h : H.po a b ∨ H.sw a b) : HbPfad H a b
  | tail {a b c : F} (h : H.po a b ∨ H.sw a b) (p : HbPfad H b c) : HbPfad H a c

namespace HbPfad

/-- Append one step at the end. -/
def append {a b c : F} (p : HbPfad H a b) (h : H.po b c ∨ H.sw b c) : HbPfad H a c :=
  match p with
  | .single h1 => .tail h1 (.single h)
  | .tail h1 p' => .tail h1 (p'.append h)

/-- Every source happens-before path is such a path. -/
theorem vonHb {a b : F} (hh : H.hb a b) : HbPfad H a b := by
  induction hh with
  | single h => exact .single h
  | tail hpre hstep ih => exact ih.append hstep

end HbPfad

/-- Program order starting at a safe node is preserved. -/
theorem ppo_von_gut {a b : E} (hg : Gut G a) (hp : G.po a b) : G.ppo a b := by
  rcases hg with hn | hb
  · exact G.ppo_von_po hp (Or.inl (fun hs => hn hs.1))
  · exact G.ppo_nach_barriere hp hb

/-- The target of a mapped synchronisation is safe as a first node: an acquire read does not write,
    a synchronising fence becomes an invisible no-op, and an update is a barrier. -/
theorem swBild_gut_rechts (A : Abbildung H G g) {a b : E} (h : SwBild A a b) : Gut G b := by
  obtain ⟨x, y, hxa, hyb, hs⟩ := h
  subst a
  subst b
  obtain ⟨w, u, r, hkopf, hrs, hrf, hat, hlyr, hschwanz⟩ := hs
  rcases hschwanz with ⟨hry, hly, _⟩ | ⟨_, _, _, hzy⟩
  · subst r
    by_cases hzaun : H.istZaun y
    · exact False.elim (by
        unfold Graph.istZaun at hzaun
        unfold Graph.liest at hly
        rw [hzaun] at hly
        contradiction)
    · by_cases hschr : H.schreibt y
      · exact Or.inr (A.rmw_barriere ((A.istRmw hzaun).2
          (G.xtso_istRmw_von_schreibt_liest ((A.schreibt hzaun).1 hschr)
            ((A.liest hzaun).1 hly))))
      · exact Or.inl (fun hsw => hschr ((A.schreibt hzaun).2 hsw))
  · exact Or.inl (fun hsw => (A.zaun_schreibt_nicht hzy.1) hsw)

/-- A release sequence of the source carries target global happens-before from its head to the
    reading acquire. -/
theorem rsBild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {w x : F} (hrs : H.Rs w x)
    {r : F} (hrf : H.rf x r) : G.ghb (g w) (g r) := by
  induction hrs generalizing r with
  | selbst hsw hat =>
      exact G.xtso_rf_ghb hk ((A.rf w r).1 hrf)
  | po hsw hp hsx ho hat =>
      rename_i x
      have hnw : ¬ H.istZaun w := fun hz => (Abbildung.keinZaunSchreiben A hz) hsw
      have hnx : ¬ H.istZaun x := fun hz => (Abbildung.keinZaunSchreiben A hz) hsx
      have ho' : G.ort (g w) = G.ort (g x) :=
        (A.ort (a := w) hnw).symm.trans (ho.symm.trans (A.ort (a := x) hnx))
      have hwx : G.ghb (g w) (g x) := by
        by_cases hxrmw : G.istRmw (g x)
        · exact G.ghb_von_ppo (G.ppo_vor_barriere ((A.po w x).1 hp) (Or.inr hxrmw))
        · exact G.ghb_von_ppo (G.ppo_von_po ((A.po w x).1 hp)
            (Or.inl (fun hc => hxrmw
              (G.xtso_istRmw_von_schreibt_liest ((A.schreibt hnx).1 hsx) hc.2))))
      exact G.ghb_trans hwx (G.xtso_rf_ghb hk ((A.rf x r).1 hrf))
  | rmw hrs hrfx hu ih =>
      rename_i u
      exact G.ghb_trans (ih hrfx) (G.xtso_rf_ghb hk ((A.rf u r).1 hrf))

/-- The source of a mapped synchronisation is not read, or is a barrier: the head is a release
    write (a plain store) or a synchronising fence. -/
theorem swBild_quelle (A : Abbildung H G g) {a b : E} (h : SwBild A a b) :
    ¬ G.liest a ∨ G.barriere a := by
  obtain ⟨x, y, hxa, hyb, hs⟩ := h
  subst a
  subst b
  obtain ⟨w, u, r, hkopf, hrs, hrf, hat, hlyr, hschwanz⟩ := hs
  rcases hkopf with ⟨hxw, hsw, _⟩ | ⟨hza, _, _⟩
  · subst w
    by_cases hzaun : H.istZaun x
    · exact False.elim ((Abbildung.keinZaunSchreiben A hzaun) hsw)
    · by_cases hrmw : H.istRmw x
      · exact Or.inr (A.rmw_barriere hrmw)
      · exact Or.inl (fun hl => hrmw ((A.istRmw hzaun).2
          (G.xtso_istRmw_von_schreibt_liest ((A.schreibt hzaun).1 hsw) hl)))
  · exact Or.inl (fun hl => (A.zaun_liest_nicht hza.1) hl)

/-- Program order into the source of a mapped synchronisation is preserved. -/
theorem ppo_in_swquelle (A : Abbildung H G g) {x c d : E} (h : SwBild A c d) (hp : G.po x c) :
    G.ppo x c := by
  rcases swBild_quelle A h with hnl | hb
  · exact G.ppo_von_po hp (Or.inl (fun hs => hnl hs.2))
  · exact G.ppo_vor_barriere hp hb

/-- Every mapped synchronises-with edge is target global happens-before. -/
theorem swBild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b : E} (h : SwBild A a b) :
    G.ghb a b := by
  obtain ⟨x, y, hxa, hyb, hs⟩ := h
  subst a
  subst b
  obtain ⟨w, u, r, hkopf, hrs, hrf, hat, hlyr, hschwanz⟩ := hs
  have hwr : G.ghb (g w) (g r) := rsBild_ghb A hk hrs hrf
  rcases hkopf with ⟨hxw, hsw, hstark⟩ | ⟨hza, hp, _⟩
  · subst w
    rcases hschwanz with ⟨hry, hlyr', _⟩ | ⟨_, _, hp', hzb⟩
    · subst r
      exact hwr
    · have hn : ¬ (G.schreibt (g r) ∧ G.liest (g y)) := fun hs => (A.zaun_liest_nicht hzb.1) hs.2
      exact G.ghb_trans hwr (G.ghb_von_ppo (G.ppo_von_po ((A.po r y).1 hp')
        (Or.inl hn)))
  · have hn : ¬ (G.schreibt (g x) ∧ G.liest (g w)) := fun hs => (A.zaun_schreibt_nicht hza.1) hs.1
    have hxw : G.ghb (g x) (g w) := G.ghb_von_ppo (G.ppo_von_po ((A.po x w).1 hp)
      (Or.inl hn))
    rcases hschwanz with ⟨hry, hlyr', _⟩ | ⟨_, _, hp', hzb⟩
    · subst r
      exact G.ghb_trans hxw hwr
    · have hn' : ¬ (G.schreibt (g r) ∧ G.liest (g y)) := fun hs => (A.zaun_liest_nicht hzb.1) hs.2
      exact G.ghb_trans (G.ghb_trans hxw hwr) (G.ghb_von_ppo (G.ppo_von_po ((A.po r y).1 hp')
        (Or.inl hn')))

/-- A source happens-before path lifts to target global happens-before when the start is safe, the
    target bars, or both endpoints have one location. Induction is from the front; the start stays
    generalized so a suffix after a synchronisation can be restarted at its safe target. -/
theorem hbPfad_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {b c : F} (p : HbPfad H b c) {a : F} (hp : a = b ∨ H.po a b)
    (hcond : Gut G (g a) ∨ G.barriere (g c) ∨ G.ort (g a) = G.ort (g c)) : G.ghb (g a) (g c) := by
  revert a
  induction p with
  | single h =>
      rename_i b0 c0
      intro a hp hcond
      rcases h with hpo | hs
      · have hpac : H.po a c0 := by
          rcases hp with rfl | hp
          · exact hpo
          · exact hw.po_trans _ _ _ hp hpo
        rcases hcond with hgut | hrest
        · exact G.ghb_von_ppo (ppo_von_gut hgut ((A.po a c0).1 hpac))
        · rcases hrest with hbarr | ho
          · exact G.ghb_von_ppo (G.ppo_vor_barriere ((A.po a c0).1 hpac) hbarr)
          · exact G.ghb_von_ppo (G.ppo_von_po ((A.po a c0).1 hpac) (Or.inl ho))
      · have hbc : G.ghb (g b0) (g c0) := swBild_ghb A hk ⟨b0, c0, rfl, rfl, hs⟩
        rcases hp with rfl | hp
        · exact hbc
        · have hab : G.ghb (g a) (g b0) :=
            G.ghb_von_ppo (ppo_in_swquelle A ⟨b0, c0, rfl, rfl, hs⟩ ((A.po a b0).1 hp))
          exact G.ghb_trans hab hbc
  | tail h p' ih =>
      rename_i b0 b1 c0
      intro a hp hcond
      rcases h with hpo | hs
      · have hp' : a = b1 ∨ H.po a b1 := by
          rcases hp with rfl | hp
          · exact Or.inr hpo
          · exact Or.inr (hw.po_trans _ _ _ hp hpo)
        exact ih hp' hcond
      · have hsw : SwBild A (g b0) (g b1) := ⟨b0, b1, rfl, rfl, hs⟩
        have hbb' : G.ghb (g b0) (g b1) := swBild_ghb A hk hsw
        have hgut : Gut G (g b1) := swBild_gut_rechts A hsw
        rcases hp with rfl | hp
        · exact G.ghb_trans hbb' (ih (Or.inl rfl) (Or.inl hgut))
        · have hab : G.ghb (g a) (g b0) :=
            G.ghb_von_ppo (ppo_in_swquelle A hsw ((A.po a b0).1 hp))
          exact G.ghb_trans hab (G.ghb_trans hbb' (ih (Or.inl rfl) (Or.inl hgut)))

/-- A source happens-before path lifts when its start is safe, its target bars, or both endpoints
    have one location. -/
theorem abbildung_hb_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {a b : F} (hcond : Gut G (g a) ∨ G.barriere (g b) ∨ G.ort (g a) = G.ort (g b)) (hh : H.hb a b) :
    G.ghb (g a) (g b) :=
  hbPfad_ghb A hk hw (HbPfad.vonHb hh) (Or.inl rfl) hcond


/-- A source happens-before path either lifts to target global happens-before or is plain program
    order. Used when an SC endpoint makes a plain program-order path order-preserving by itself. -/
theorem hbPfad_ghb_oder_po (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {b c : F} (p : HbPfad H b c) {a : F} (hp : a = b ∨ H.po a b) :
    G.ghb (g a) (g c) ∨ H.po a c := by
  revert a
  induction p with
  | single h =>
      rename_i b0 c0
      intro a hp
      rcases h with hpo | hs
      · right
        rcases hp with rfl | hp
        · exact hpo
        · exact hw.po_trans _ _ _ hp hpo
      · left
        have hsw : SwBild A (g b0) (g c0) := ⟨b0, c0, rfl, rfl, hs⟩
        have hbc : G.ghb (g b0) (g c0) := swBild_ghb A hk hsw
        rcases hp with rfl | hp
        · exact hbc
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_in_swquelle A hsw ((A.po a b0).1 hp))) hbc
  | tail h p' ih =>
      rename_i b0 b1 c0
      intro a hp
      rcases h with hpo | hs
      · have hp' : a = b1 ∨ H.po a b1 := by
          rcases hp with rfl | hp
          · exact Or.inr hpo
          · exact Or.inr (hw.po_trans _ _ _ hp hpo)
        exact ih hp'
      · left
        have hsw : SwBild A (g b0) (g b1) := ⟨b0, b1, rfl, rfl, hs⟩
        have hbb' : G.ghb (g b0) (g b1) := swBild_ghb A hk hsw
        have hb'c : G.ghb (g b1) (g c0) :=
          hbPfad_ghb A hk hw p' (Or.inl rfl) (Or.inl (swBild_gut_rechts A hsw))
        rcases hp with rfl | hp
        · exact G.ghb_trans hbb' hb'c
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_in_swquelle A hsw ((A.po a b0).1 hp)))
            (G.ghb_trans hbb' hb'c)

/-- A source happens-before path either lifts or is plain program order. -/
theorem hb_ghb_oder_po (A : Abbildung H G g) (hk : G.XtsoKonsistent) (hw : H.Wohlgeformt)
    {a b : F} (hh : H.hb a b) : G.ghb (g a) (g b) ∨ H.po a b :=
  hbPfad_ghb_oder_po A hk hw (HbPfad.vonHb hh) (Or.inl rfl)

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
