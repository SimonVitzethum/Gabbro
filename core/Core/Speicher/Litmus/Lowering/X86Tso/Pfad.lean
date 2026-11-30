/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Pfad.lean
  Subject:   Mapping source happens-before into target global order. A source `hb` path becomes a
             target path whose steps are program order or the image of a synchronises-with edge.
             Splitting at the first synchronisation, every program-order segment is preserved by
             x86-TSO because it starts at a read/no-op or ends at a write/barrier. This yields an
             unconditional lift except for a plain program-order path between different locations,
             which is handled separately as same-location program order by coherence.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Korrekt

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

/-- One step of a mapped happens-before path. -/
def SchrittBild (A : Abbildung H G g) (a b : E) : Prop := G.po a b ∨ SwBild A a b

/-- A path of mapped happens-before steps. -/
inductive PfadBild (A : Abbildung H G g) : E → E → Prop where
  | single {a b : E} (h : SchrittBild A a b) : PfadBild A a b
  | tail {a b c : E} (h : SchrittBild A a b) (p : PfadBild A b c) : PfadBild A a c

namespace PfadBild

/-- Append one step at the end of a mapped path. -/
def append {A : Abbildung H G g} {a b c : E} (p : PfadBild A a b)
    (h : SchrittBild A b c) : PfadBild A a c :=
  match p with
  | .single h1 => .tail h1 (.single h)
  | .tail h1 p' => .tail h1 (p'.append h)

/-- Every source happens-before path maps to a mapped path. -/
theorem vonHb (A : Abbildung H G g) {a b : F} (hh : H.hb a b) : PfadBild A (g a) (g b) := by
  induction hh with
  | single h =>
      rcases h with hp | hs
      · exact .single (Or.inl ((A.po _ _).1 hp))
      · exact .single (Or.inr ⟨_, _, rfl, rfl, hs⟩)
  | tail hpre hstep ih =>
      exact ih.append (by
        rcases hstep with hp | hs
        · exact Or.inl ((A.po _ _).1 hp)
        · exact Or.inr ⟨_, _, rfl, rfl, hs⟩)

/-- A mapped path is plain program order, or splits at its first synchronisation step. -/
theorem zerlege (G : Graph E Ort Wert) (hw : G.Wohlgeformt) {a c : E} (p : PfadBild A a c) :
    G.po a c ∨ ∃ b d : E, (a = b ∨ G.po a b) ∧ SwBild A b d ∧ (d = c ∨ PfadBild A d c) := by
  induction p with
  | single h =>
      rcases h with hp | hs
      · exact Or.inl hp
      · exact Or.inr ⟨_, _, Or.inl rfl, hs, Or.inl rfl⟩
  | tail h p' ih =>
      rcases h with hp | hs
      · rcases ih with hp' | ⟨x, y, hax, hxy, hyc⟩
        · exact Or.inl (hw.po_trans _ _ _ hp hp')
        · refine Or.inr ⟨x, y, ?_, hxy, hyc⟩
          rcases hax with rfl | hax
          · exact Or.inr hp
          · exact Or.inr (hw.po_trans _ _ _ hp hax)
      · exact Or.inr ⟨_, _, Or.inl rfl, hs, Or.inr p'⟩

end PfadBild

/-- Program order starting at a safe node is preserved. -/
theorem ppo_von_gut {a b : E} (hg : Gut G a) (hp : G.po a b) : G.ppo a b := by
  rcases hg with hn | hb
  · exact G.ppo_von_po hp (Or.inr (Or.inl (fun hs => hn hs.1)))
  · exact G.ppo_nach_barriere hp hb

/-- The target of a mapped synchronisation is safe as a first node: an acquire read does not write,
    a synchronising fence becomes an invisible no-op, and an update is a barrier. -/
theorem swBild_gut_rechts (A : Abbildung H G g) {a b : E} (h : SwBild A a b) : Gut G b := by
  obtain ⟨x, y, rfl, rfl, hs⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hschwanz⟩ := hs
  rcases hschwanz with ⟨rfl, hly, _⟩ | ⟨_, _, _, hzy⟩
  · by_cases hzaun : H.istZaun y
    · exact False.elim (by
        unfold Graph.istZaun at hzaun
        unfold Graph.liest at hly
        rw [hzaun] at hly
        contradiction)
    · by_cases hschr : H.schreibt y
      · exact Or.inr (A.rmw_barriere (G.xtso_istRmw_von_schreibt_liest
          ((A.schreibt hzaun).1 hschr) hly))
      · exact Or.inl (fun hsw => hschr ((A.schreibt hzaun).2 hsw))
  · exact Or.inl (fun hsw => (A.zaun y hzy.1).2.1 hsw)

/-- A release sequence of the source carries target global happens-before from its head to the
    reading acquire. -/
theorem rsBild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {w x : F} (hrs : H.Rs w x)
    {r : F} (hrf : H.rf x r) : G.ghb (g w) (g r) := by
  induction hrs generalizing r with
  | selbst =>
      rename_i w _ _
      exact G.xtso_rf_ghb hk ((A.rf w r).1 hrf)
  | po =>
      rename_i w x hsw hp hsx ho _
      have hnw : ¬ H.istZaun w := fun hz => (Abbildung.keinZaunSchreiben A hz) hsw
      have hnx : ¬ H.istZaun x := fun hz => (Abbildung.keinZaunSchreiben A hz) hsx
      have ho' : G.ort (g w) = G.ort (g x) :=
        (A.ort (a := w) hnw).symm.trans (ho.symm.trans (A.ort (a := x) hnx))
      have hwx : G.ghb (g w) (g x) :=
        G.ghb_von_ppo (G.ppo_von_po ((A.po w x).1 hp) (Or.inl ho'))
      exact G.ghb_trans hwx (G.xtso_rf_ghb hk ((A.rf x r).1 hrf))
  | rmw =>
      rename_i w x u _ hrfx _ ih
      exact G.ghb_trans (ih hrfx) (G.xtso_rf_ghb hk ((A.rf u r).1 hrf))

/-- The target of a mapped synchronisation is not read, or is a barrier: the head is a release
    write (a plain store) or a synchronising fence. -/
theorem swBild_quelle (A : Abbildung H G g) {a b : E} (h : SwBild A a b) :
    ¬ G.liest a ∨ G.barriere a := by
  obtain ⟨x, y, rfl, rfl, hs⟩ := h
  obtain ⟨w, _, _, hkopf, _, _, _, _, _⟩ := hs
  rcases hkopf with ⟨rfl, hsw, _⟩ | ⟨hza, _, _⟩
  · by_cases hzaun : H.istZaun x
    · exact False.elim ((Abbildung.keinZaunSchreiben A hzaun) hsw)
    · by_cases hrmw : H.istRmw x
      · exact Or.inr (A.rmw_barriere hrmw)
      · exact Or.inl (fun hl => hrmw ((A.istRmw hzaun).2
          (G.xtso_istRmw_von_schreibt_liest ((A.schreibt hzaun).1 hsw) hl)))
  · exact Or.inl (fun hl => (A.zaun x hza.1).1 hl)

/-- Program order into the source of a mapped synchronisation is preserved. -/
theorem ppo_in_swquelle (A : Abbildung H G g) {x c d : E} (h : SwBild A c d) (hp : G.po x c) :
    G.ppo x c := by
  rcases swBild_quelle A h with hnl | hb
  · exact G.ppo_von_po hp (Or.inr (Or.inl (fun hs => hnl hs.2)))
  · exact G.ppo_vor_barriere hp hb

/-- Every mapped synchronises-with edge is target global happens-before. -/
theorem swBild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b : E} (h : SwBild A a b) :
    G.ghb a b := by
  obtain ⟨x, y, rfl, rfl, hs⟩ := h
  obtain ⟨w, u, r, hkopf, hrs, hrf, _, _, hschwanz⟩ := hs
  have hwr : G.ghb (g w) (g r) := rsBild_ghb A hk hrs hrf
  rcases hkopf with ⟨rfl, _, _⟩ | ⟨hza, hp, _⟩
  · rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hp', hzb⟩
    · exact hwr
    · have hn : ¬ (G.schreibt (g r) ∧ G.liest (g y)) := fun hs => (A.zaun y hzb.1).1 hs.2
      exact G.ghb_trans hwr (G.ghb_von_ppo (G.ppo_von_po ((A.po r y).1 hp')
        (Or.inr (Or.inl hn))))
  · have hn : ¬ (G.schreibt (g x) ∧ G.liest (g w)) := fun hs => (A.zaun x hza.1).2.1 hs.1
    have hxw : G.ghb (g x) (g w) := G.ghb_von_ppo (G.ppo_von_po ((A.po x w).1 hp)
      (Or.inr (Or.inl hn)))
    rcases hschwanz with ⟨rfl, _, _⟩ | ⟨_, _, hp', hzb⟩
    · exact G.ghb_trans hxw hwr
    · have hn' : ¬ (G.schreibt (g r) ∧ G.liest (g y)) := fun hs => (A.zaun y hzb.1).1 hs.2
      exact G.ghb_trans (G.ghb_trans hxw hwr) (G.ghb_von_ppo (G.ppo_von_po ((A.po r y).1 hp')
        (Or.inr (Or.inl hn'))))

/-- A mapped path reached by program order from a safe node lifts to target global
    happens-before. The recursion is structural on the path. -/
theorem pfbild_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b c : E}
    (hp : a = b ∨ G.po a b) (ha : Gut G a) (p : PfadBild A b c) : G.ghb a c := by
  cases p with
  | single h =>
      rcases h with hpo | hsw
      · have hpoac : G.po a c := by
          rcases hp with rfl | hp
          · exact hpo
          · exact hk.wf.po_trans _ _ _ hp hpo
        exact G.ghb_von_ppo (ppo_von_gut ha hpoac)
      · rcases hp with rfl | hp
        · exact swBild_ghb A hk hsw
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_von_gut ha hp)) (swBild_ghb A hk hsw)
  | tail h p' =>
      rename_i b'
      rcases h with hpo | hsw
      · have hp' : a = b' ∨ G.po a b' := by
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
termination_by sizeOf p

/-- A source happens-before path lifts to target global happens-before when its start is safe, its
    target is a barrier, or both endpoints have one location. The condition is only used for a
    plain program-order path; a path with a synchronisation lifts unconditionally. -/
theorem abbildung_hb_ghb (A : Abbildung H G g) (hk : G.XtsoKonsistent) {a b : F}
    (hcond : Gut G (g a) ∨ G.barriere (g b) ∨ G.ort (g a) = G.ort (g b)) (hh : H.hb a b) :
    G.ghb (g a) (g b) := by
  have p : PfadBild A (g a) (g b) := PfadBild.vonHb A hh
  rcases PfadBild.zerlege G hk.wf p with hp | ⟨c, d, hac, hsw, hdb⟩
  · rcases hcond with hgut | hrest
    · exact G.ghb_von_ppo (ppo_von_gut hgut hp)
    · rcases hrest with hbarr | ho
      · exact G.ghb_von_ppo (G.ppo_vor_barriere hp hbarr)
      · exact G.ghb_von_ppo (G.ppo_von_po hp (Or.inl ho))
  · have hcd : G.ghb c d := swBild_ghb A hk hsw
    have hac' : g a = c ∨ G.ghb (g a) c := by
      rcases hac with rfl | hpac
      · exact Or.inl rfl
      · exact Or.inr (G.ghb_von_ppo (ppo_in_swquelle A hsw hpac))
    have hdb' : d = g b ∨ G.ghb d (g b) := by
      rcases hdb with rfl | hdb
      · exact Or.inl rfl
      · exact Or.inr (pfbild_ghb A hk (Or.inl rfl) (swBild_gut_rechts A hsw) hdb)
    rcases hac' with rfl | hac'
    · rcases hdb' with rfl | hdb'
      · exact hcd
      · exact G.ghb_trans hcd hdb'
    · rcases hdb' with rfl | hdb'
      · exact G.ghb_trans hac' hcd
      · exact G.ghb_trans (G.ghb_trans hac' hcd) hdb'

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
