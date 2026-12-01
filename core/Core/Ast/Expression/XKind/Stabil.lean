/-
  File:      core/Core/Ast/Expression/XKind/Stabil.lean
  Subject:   THE FOOTPRINT RULE OF THE EXTENDED PREDICATES (stability).

  `XPraedikat.haelt_stabil` is the stability certificate of the checker: a
  predicate depends only on the cells it observes, so agreeing contents agree
  on it. `XPraedikat.gilt_of_initial` lifts stability to states, mirroring
  `Praedikat.gilt_of_initial`. The footprint infrastructure lives in
  `Core.Ast.Expression.XKind.Fussabdruck`.
-/
module

public import Core.Ast.Expression.XKind.Fussabdruck

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- A predicate depends only on the cells it observes: agreeing contents agree
    on it. This is the footprint rule — the stability certificate of the
    checker. -/
theorem XPraedikat.haelt_stabil (q : XPraedikat) :
    ∀ (f₁ f₂ : Zelle → Int) (e : XUmgebung),
      (∀ z ∈ q.beobachtet e, f₁ z = f₂ z) → q.haelt f₁ e → q.haelt f₂ e := by
  induction q with
  | atom q =>
    intro f₁ f₂ _ h hq
    exact Praedikat.haelt_stabil q f₁ f₂ h hq
  | alle bereich gebunden rumpf ih =>
    intro f₁ f₂ e h hq w hmem
    have hfrei : ∀ u ∈ rumpf.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_alle, beobachtet_existiert, List.append_assoc, List.mem_append]
        exact Or.inr (ohneGebunden_beobachtet hcell hne))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_alle, beobachtet_existiert, List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    exact ih _ _ e
      (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem) (hq w hmem)
  | existiert bereich gebunden rumpf ih =>
    intro f₁ f₂ e h hq
    obtain ⟨w, hmem, hw⟩ := hq
    have hfrei : ∀ u ∈ rumpf.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_alle, beobachtet_existiert, List.append_assoc, List.mem_append]
        exact Or.inr (ohneGebunden_beobachtet hcell hne))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_alle, beobachtet_existiert, List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    exact ⟨w, hmem, ih _ _ e
      (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem) hw⟩
  | zaehlt bereich gebunden rumpf erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ rumpf.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_zaehlt, List.append_assoc, List.mem_append]
        exact Or.inr (Or.inl (ohneGebunden_beobachtet hcell hne)))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_zaehlt, List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    have herw : erwartet.wert f₁ = erwartet.wert f₂ := by
      apply erwartet.wert_kongruent
      intro u hcell
      exact h u (by
        simp only [beobachtet_zaehlt, List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr hcell))
    have hfil : ∀ w ∈ e.zellen bereich,
        rumpf.werteAus (Function.update f₁ gebunden (f₁ w)) e =
          rumpf.werteAus (Function.update f₂ gebunden (f₂ w)) e := by
      intro w hmem
      have h1 := ih _ _ e
        (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem)
      have h2 := ih _ _ e
        fun u hcell =>
          (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem u hcell).symm
      have hr1 : rumpf.werteAus (Function.update f₁ gebunden (f₁ w)) e = true ↔
          rumpf.haelt (Function.update f₁ gebunden (f₁ w)) e :=
        XPraedikat.werteAus_richtig rumpf _ _
      have hr2 : rumpf.werteAus (Function.update f₂ gebunden (f₂ w)) e = true ↔
          rumpf.haelt (Function.update f₂ gebunden (f₂ w)) e :=
        XPraedikat.werteAus_richtig rumpf _ _
      exact bool_gleich_von_gleich_wahr _ _
        (hr1.trans ((Iff.intro h1 h2).trans hr2.symm))
    have herf : erfuellte
        (fun w => rumpf.werteAus (Function.update f₁ gebunden (f₁ w)) e)
        (e.zellen bereich) =
        erfuellte
          (fun w => rumpf.werteAus (Function.update f₂ gebunden (f₂ w)) e)
          (e.zellen bereich) := by
      unfold erfuellte
      exact List.filter_congr hfil
    have hhq : ((erfuellte
        (fun w => rumpf.werteAus (Function.update f₁ gebunden (f₁ w)) e)
        (e.zellen bereich)).length : Int) = erwartet.wert f₁ := hq
    have hgoal : ((erfuellte
        (fun w => rumpf.werteAus (Function.update f₂ gebunden (f₂ w)) e)
        (e.zellen bereich)).length : Int) = erwartet.wert f₂ := by
      rw [← herf, ← herw]
      exact hhq
    exact hgoal
  | enthaelt element bereich gebunden =>
    intro f₁ f₂ e h hq
    obtain ⟨w, hmem, hw⟩ := hq
    have hdom : f₁ w = f₂ w :=
      h w (by
        simp only [beobachtet_enthaelt, List.append_assoc, List.mem_append]
        exact Or.inr hmem)
    have hag : ∀ u ∈ element.zellen, f₁ u = f₂ u := by
      intro u hcell
      exact h u (by
        simp only [beobachtet_enthaelt, List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    have hval := ausdruck_update_stimmt element f₁ f₂ gebunden w hag hdom
    simp only [XPraedikat.haelt]
    exact ⟨w, hmem, by rw [← hval, hw, hdom]⟩
  | erreicht von bis feld schranke =>
    intro f₁ f₂ e h hq
    have hvon : von.wert f₁ = von.wert f₂ :=
      von.wert_kongruent _ _ fun u hcell =>
        h u (by
          simp only [beobachtet_erreicht, List.append_assoc, List.mem_append]
          exact Or.inl hcell)
    have hbis : bis.wert f₁ = bis.wert f₂ :=
      bis.wert_kongruent _ _ fun u hcell =>
        h u (by
          simp only [beobachtet_erreicht, List.append_assoc, List.mem_append]
          exact Or.inr hcell)
    simp only [XPraedikat.haelt, hvon, hbis] at hq ⊢
    exact hq
  | folgt a b iha ihb =>
    intro f₁ f₂ e h hq ha
    have ha1 : a.haelt f₁ e := by
      have hsym : ∀ z ∈ a.beobachtet e, f₂ z = f₁ z := by
        intro z hcell
        exact (h z (by
          simp only [beobachtet_folgt, List.append_assoc, List.mem_append]
          exact Or.inl hcell)).symm
      exact iha f₂ f₁ e hsym ha
    have hb1 := hq ha1
    have hbeo : ∀ z ∈ b.beobachtet e, f₁ z = f₂ z := by
      intro z hcell
      exact h z (by
        simp only [beobachtet_folgt, List.append_assoc, List.mem_append]
        exact Or.inr hcell)
    exact ihb f₁ f₂ e hbeo hb1
  | ruft ort argumente =>
    intro f₁ f₂ e h hq
    have hargs : (argumente.map fun a => a.wert f₁) =
        (argumente.map fun a => a.wert f₂) := by
      apply List.map_congr_left
      intro a hmem
      exact a.wert_kongruent _ _ fun u hcell =>
        h u (by
          show u ∈ (argumente.map Ausdruck.zellen).flatten
          exact List.mem_flatten.mpr
            ⟨a.zellen, List.mem_map.mpr ⟨a, hmem, rfl⟩, hcell⟩)
    simp only [XPraedikat.haelt, hargs] at hq ⊢
    exact hq
  | markiert markierung wert ih =>
    intro f₁ f₂ e h hq
    exact ih f₁ f₂ e h hq
  | erzeugt spezifikation nutzlast =>
    intro f₁ f₂ e h hq
    have hval : nutzlast.wert f₁ = nutzlast.wert f₂ :=
      nutzlast.wert_kongruent _ _ fun u hcell =>
        h u hcell
    simp only [XPraedikat.haelt, hval] at hq ⊢
    exact hq
  | setztEin aufrufender schreibweisen argumente =>
    intro f₁ f₂ e h hq
    have hargs : (argumente.map fun a => a.wert f₁) =
        (argumente.map fun a => a.wert f₂) := by
      apply List.map_congr_left
      intro a hmem
      exact a.wert_kongruent _ _ fun u hcell =>
        h u (by
          show u ∈ (argumente.map Ausdruck.zellen).flatten
          exact List.mem_flatten.mpr
            ⟨a.zellen, List.mem_map.mpr ⟨a, hmem, rfl⟩, hcell⟩)
    simp only [XPraedikat.haelt, hargs] at hq ⊢
    exact hq
  | faltetAdd bereich gebunden filter wert leer erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inl (ohneGebunden_beobachtet hcell hne)))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    have hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u := by
      intro u hcell
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inl hcell)))
    have herw : erwartet.wert f₁ = erwartet.wert f₂ := by
      apply erwartet.wert_kongruent
      intro u hcell
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hcell))))
    have hleer : ∀ d ∈ leer.toList, d.wert f₁ = d.wert f₂ := by
      intro d hd
      exact d.wert_kongruent _ _ fun u hcell => by
        have hflat : u ∈ (leer.toList.map Ausdruck.zellen).flatten :=
          List.mem_flatten.mpr
            ⟨d.zellen, List.mem_map.mpr ⟨d, hd, rfl⟩, hcell⟩
        exact h u (by
          simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
            List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (Or.inl hflat))))
    have haus := auswahlWerte_stabil filter wert gebunden f₁ f₂ e
      (e.zellen bereich) (fun g₁ g₂ => ih g₁ g₂ e) hfrei hdom hwert
    have hleerV : (leer.map fun d => d.wert f₁) = (leer.map fun d => d.wert f₂) := by
      cases leer with
      | none => rfl
      | some d =>
        show some (d.wert f₁) = some (d.wert f₂)
        exact congrArg some (hleer d (List.mem_singleton.mpr rfl))
    have hhq : summeMitLeer
        (auswahlWerte
          (fun w => filter.werteAus (Function.update f₁ gebunden (f₁ w)) e)
          (fun w => wert.wert (Function.update f₁ gebunden (f₁ w)))
          (e.zellen bereich))
        (leer.map fun d => d.wert f₁) = erwartet.wert f₁ := hq
    rw [haus, herw, hleerV] at hhq
    exact hhq
  | faltetMin bereich gebunden filter wert leer erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inl (ohneGebunden_beobachtet hcell hne)))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    have hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u := by
      intro u hcell
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inl hcell)))
    have herw : erwartet.wert f₁ = erwartet.wert f₂ := by
      apply erwartet.wert_kongruent
      intro u hcell
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hcell))))
    have hleer : ∀ d ∈ leer.toList, d.wert f₁ = d.wert f₂ := by
      intro d hd
      exact d.wert_kongruent _ _ fun u hcell => by
        have hflat : u ∈ (leer.toList.map Ausdruck.zellen).flatten :=
          List.mem_flatten.mpr
            ⟨d.zellen, List.mem_map.mpr ⟨d, hd, rfl⟩, hcell⟩
        exact h u (by
          simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
            List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (Or.inl hflat))))
    have haus := auswahlWerte_stabil filter wert gebunden f₁ f₂ e
      (e.zellen bereich) (fun g₁ g₂ => ih g₁ g₂ e) hfrei hdom hwert
    have hleerV : (leer.map fun d => d.wert f₁) = (leer.map fun d => d.wert f₂) := by
      cases leer with
      | none => rfl
      | some d =>
        show some (d.wert f₁) = some (d.wert f₂)
        exact congrArg some (hleer d (List.mem_singleton.mpr rfl))
    have hhq : kleinsterMitLeer
        (auswahlWerte
          (fun w => filter.werteAus (Function.update f₁ gebunden (f₁ w)) e)
          (fun w => wert.wert (Function.update f₁ gebunden (f₁ w)))
          (e.zellen bereich))
        (leer.map fun d => d.wert f₁) = some (erwartet.wert f₁) := hq
    rw [haus, herw, hleerV] at hhq
    exact hhq
  | faltetMax bereich gebunden filter wert leer erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inl (ohneGebunden_beobachtet hcell hne)))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    have hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u := by
      intro u hcell
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inl hcell)))
    have herw : erwartet.wert f₁ = erwartet.wert f₂ := by
      apply erwartet.wert_kongruent
      intro u hcell
      exact h u (by
        simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (Or.inr (Or.inr hcell))))
    have hleer : ∀ d ∈ leer.toList, d.wert f₁ = d.wert f₂ := by
      intro d hd
      exact d.wert_kongruent _ _ fun u hcell => by
        have hflat : u ∈ (leer.toList.map Ausdruck.zellen).flatten :=
          List.mem_flatten.mpr
            ⟨d.zellen, List.mem_map.mpr ⟨d, hd, rfl⟩, hcell⟩
        exact h u (by
          simp only [beobachtet_faltetAdd, beobachtet_faltetMin, beobachtet_faltetMax,
            List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (Or.inr (Or.inl hflat))))
    have haus := auswahlWerte_stabil filter wert gebunden f₁ f₂ e
      (e.zellen bereich) (fun g₁ g₂ => ih g₁ g₂ e) hfrei hdom hwert
    have hleerV : (leer.map fun d => d.wert f₁) = (leer.map fun d => d.wert f₂) := by
      cases leer with
      | none => rfl
      | some d =>
        show some (d.wert f₁) = some (d.wert f₂)
        exact congrArg some (hleer d (List.mem_singleton.mpr rfl))
    have hhq : groessterMitLeer
        (auswahlWerte
          (fun w => filter.werteAus (Function.update f₁ gebunden (f₁ w)) e)
          (fun w => wert.wert (Function.update f₁ gebunden (f₁ w)))
          (e.zellen bereich))
        (leer.map fun d => d.wert f₁) = some (erwartet.wert f₁) := hq
    rw [haus, herw, hleerV] at hhq
    exact hhq
  | faltetUnd bereich gebunden filter wert ihf ihv =>
    intro f₁ f₂ e h hq w hmem hfil
    have hfreiF : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetUnd, beobachtet_faltetOder,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inl (ohneGebunden_beobachtet hcell hne)))
    have hfreiV : ∀ u ∈ wert.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetUnd, beobachtet_faltetOder,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (ohneGebunden_beobachtet hcell hne)))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_faltetUnd, beobachtet_faltetOder,
          List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    have hfil1 : filter.haelt (Function.update f₁ gebunden (f₁ w)) e :=
      ihf _ _ e
        (fun u hcell =>
          (update_stimmt f₁ f₂ e filter gebunden _ w hfreiF hdom hmem u hcell).symm)
        hfil
    have hval1 : wert.haelt (Function.update f₁ gebunden (f₁ w)) e :=
      hq w hmem hfil1
    exact ihv _ _ e
      (update_stimmt f₁ f₂ e wert gebunden _ w hfreiV hdom hmem) hval1
  | faltetOder bereich gebunden filter wert ihf ihv =>
    intro f₁ f₂ e h hq
    obtain ⟨w, hmem, hfil, hval⟩ := hq
    have hfreiF : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetUnd, beobachtet_faltetOder,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inl (ohneGebunden_beobachtet hcell hne)))
    have hfreiV : ∀ u ∈ wert.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      exact h u (by
        simp only [beobachtet_faltetUnd, beobachtet_faltetOder,
          List.append_assoc, List.mem_append]
        exact Or.inr (Or.inr (ohneGebunden_beobachtet hcell hne)))
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      exact h v (by
        simp only [beobachtet_faltetUnd, beobachtet_faltetOder,
          List.append_assoc, List.mem_append]
        exact Or.inl hcell)
    exact ⟨w, hmem,
      ihf _ _ e (update_stimmt f₁ f₂ e filter gebunden _ w hfreiF hdom hmem) hfil,
      ihv _ _ e (update_stimmt f₁ f₂ e wert gebunden _ w hfreiV hdom hmem) hval⟩

/-- Equal memory content gives equal denotation. -/
theorem XPraedikat.gilt_of_initial (q : XPraedikat) (e : XUmgebung)
    (s₁ s₂ : Zustand) (h : s₁.initial = s₂.initial) :
    q.gilt s₁ e → q.gilt s₂ e := by
  simp only [XPraedikat.gilt]
  intro hq
  have hag : ∀ z ∈ q.beobachtet e, s₁.initial z = s₂.initial z := by
    intro z _
    exact congrFun h z
  exact q.haelt_stabil s₁.initial s₂.initial e hag hq

end Gabbro.Core.Ast.Semantik
