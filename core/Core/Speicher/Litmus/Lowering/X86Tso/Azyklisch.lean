/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Azyklisch.lean
  Subject:   Acyclicity of `po ∪ rf` and its lift under the x86-TSO lowering. On x86-TSO a
             `po ∪ rf` cycle is a load-buffering cycle: every program-order step into the source of
             a reads-from edge is preserved because that source writes, and every step out of the
             target of a reads-from edge is preserved because that target reads. The cycle is thus
             a global-happens-before cycle. The source relation maps along the event map.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Pfad

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type}
variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- A path of program-order and reads-from steps of the target, with the graph explicit. -/
inductive PorfPfad (G : Graph E Ort Wert) : E → E → Prop where
  | single {a b : E} (h : G.po a b ∨ G.rf a b) : PorfPfad G a b
  | tail {a b c : E} (h : G.po a b ∨ G.rf a b) (p : PorfPfad G b c) : PorfPfad G a c

namespace PorfPfad

/-- Append one step at the end. -/
def append {a b c : E} (p : PorfPfad G a b) (h : G.po b c ∨ G.rf b c) : PorfPfad G a c :=
  match p with
  | .single h1 => .tail h1 (.single h)
  | .tail h1 p' => .tail h1 (p'.append h)

/-- Every transitive `po ∪ rf` path is such a path. -/
theorem vonTransGen {a b : E} (h : Relation.TransGen G.porf a b) : PorfPfad G a b := by
  induction h with
  | single h1 => exact .single h1
  | tail h1 h2 ih => exact ih.append h2

end PorfPfad

/-- The target of reads-from reads; it is therefore safe as the first node of a preserved step. -/
theorem rf_gut (hk : G.XtsoKonsistent) {a b : E} (hrf : G.rf a b) : Gut G b := by
  have hly : G.liest b := hk.wf.rf_liest _ _ hrf
  by_cases hschr : G.schreibt b
  · exact Or.inr (Or.inr (G.xtso_istRmw_von_schreibt_liest hschr hly))
  · exact Or.inl hschr

/-- The source of reads-from writes; unless it also reads (then it is a barrier) nothing reads it. -/
theorem rf_quelle (hk : G.XtsoKonsistent) {a b : E} (hrf : G.rf a b) :
    ¬ G.liest a ∨ G.barriere a := by
  have hschr : G.schreibt a := hk.wf.rf_schreibt _ _ hrf
  by_cases hly : G.liest a
  · exact Or.inr (Or.inr (G.xtso_istRmw_von_schreibt_liest hschr hly))
  · exact Or.inl hly

/-- Program order into a reads-from source is preserved. -/
theorem ppo_in_rfquelle (hk : G.XtsoKonsistent) {x a b : E} (hrf : G.rf a b) (hp : G.po x a) :
    G.ppo x a := by
  rcases rf_quelle hk hrf with hnl | hb
  · exact G.ppo_von_po hp (Or.inr (Or.inl (fun hs => hnl hs.2)))
  · exact G.ppo_vor_barriere hp hb

/-- A target `po ∪ rf` path reached by program order from a safe node lifts to global
    happens-before. Induction is from the front; the start stays generalized. -/
theorem porfPfad_ghb (hk : G.XtsoKonsistent) {b c : E} (p : PorfPfad G b c)
    {a : E} (hp : a = b ∨ G.po a b) (ha : Gut G a) : G.ghb a c := by
  revert a
  induction p with
  | single h =>
      rename_i b0 c0
      intro a hp ha
      rcases h with hpo | hrf
      · have hpoac : G.po a c0 := by
          rcases hp with rfl | hp
          · exact hpo
          · exact hk.wf.po_trans _ _ _ hp hpo
        exact G.ghb_von_ppo (ppo_von_gut ha hpoac)
      · rcases hp with rfl | hp
        · exact G.xtso_rf_ghb hk hrf
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_von_gut ha hp)) (G.xtso_rf_ghb hk hrf)
  | tail h p' ih =>
      rename_i b0 b1 c0
      intro a hp ha
      rcases h with hpo | hrf
      · have hp' : a = b1 ∨ G.po a b1 := by
          rcases hp with rfl | hp
          · exact Or.inr hpo
          · exact Or.inr (hk.wf.po_trans _ _ _ hp hpo)
        exact ih hp' ha
      · have hbb' : G.ghb b0 _ := G.xtso_rf_ghb hk hrf
        rcases hp with rfl | hp
        · exact G.ghb_trans hbb' (ih (Or.inl rfl) (rf_gut hk hrf))
        · exact G.ghb_trans (G.ghb_von_ppo (ppo_von_gut ha hp))
            (G.ghb_trans hbb' (ih (Or.inl rfl) (rf_gut hk hrf)))

/-- A target `po ∪ rf` path is plain program order, or splits at its first reads-from step. -/
theorem porf_zerlege (hk : G.XtsoKonsistent) {a c : E} (p : PorfPfad G a c) :
    G.po a c ∨ ∃ b d : E, (a = b ∨ G.po a b) ∧ G.rf b d ∧ (d = c ∨ PorfPfad G d c) := by
  induction p with
  | single h =>
      rcases h with hp | hr
      · exact Or.inl hp
      · exact Or.inr ⟨_, _, Or.inl rfl, hr, Or.inl rfl⟩
  | tail h p' ih =>
      rcases h with hp | hr
      · rcases ih with hp' | ⟨x, y, hax, hxy, hyc⟩
        · exact Or.inl (hk.wf.po_trans _ _ _ hp hp')
        · refine Or.inr ⟨x, y, ?_, hxy, hyc⟩
          rcases hax with rfl | hax
          · exact Or.inr hp
          · exact Or.inr (hk.wf.po_trans _ _ _ hp hax)
      · exact Or.inr ⟨_, _, Or.inl rfl, hr, Or.inr p'⟩

/-- x86-TSO excludes load buffering: `po ∪ rf` is acyclic. -/
theorem xtso_porf_azyklisch (hk : G.XtsoKonsistent) : Azyklisch G.porf := by
  intro s hz
  have p : PorfPfad G s s := PorfPfad.vonTransGen hz
  rcases porf_zerlege hk p with hpo | ⟨b, d, hsb, hrf, hds⟩
  · exact hk.wf.po_irrefl s hpo
  · have hbd : G.ghb b d := G.xtso_rf_ghb hk hrf
    have hsb' : s = b ∨ G.ghb s b := by
      rcases hsb with hsb | hsb
      · exact Or.inl hsb
      · exact Or.inr (G.ghb_von_ppo (ppo_in_rfquelle hk hrf hsb))
    have hds' : d = s ∨ G.ghb d s := by
      rcases hds with hds | hds
      · exact Or.inl hds
      · exact Or.inr (porfPfad_ghb hk hds (Or.inl rfl) (rf_gut hk hrf))
    rcases hsb' with hsb | hsb
    · subst s
      rcases hds' with hds | hds
      · subst d
        exact hk.ghb b (.single hbd)
      · exact hk.ghb b (.single (G.ghb_trans hbd hds))
    · rcases hds' with hds | hds
      · subst d
        exact hk.ghb s (.single (G.ghb_trans hsb hbd))
      · exact hk.ghb s (.single (G.ghb_trans (G.ghb_trans hsb hbd) hds))

/-- **No thin air under the lowering.** A source `po ∪ rf` cycle would map to a target
    `po ∪ rf` cycle, which x86-TSO forbids. -/
theorem xlower_ohne_lb (A : Abbildung H G g) (hk : G.XtsoKonsistent) : Azyklisch H.porf :=
  azyklisch_abbild g (fun a b h => by
    rcases h with hp | hr
    · exact Or.inl ((A.po _ _).1 hp)
    · exact Or.inr ((A.rf _ _).1 hr)) (xtso_porf_azyklisch hk)

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
