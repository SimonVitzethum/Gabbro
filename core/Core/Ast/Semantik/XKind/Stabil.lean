/-
  File:      core/Core/Ast/Semantik/XKind/Stabil.lean
  Subject:   THE FOOTPRINT RULE OF THE EXTENDED PREDICATES (stability).

  `XPraedikat.haelt_stabil` is the stability certificate of the checker: a
  predicate depends only on the cells it observes, so agreeing contents agree
  on it. Bound cells are overwritten by the domain update before they are read,
  hence the observed list drops them (`ohneGebunden`); domain extents come
  from the environment, hence the extent cells are observed wherever domain
  values flow through memory. `XPraedikat.gilt_of_initial` lifts stability to
  states, mirroring `Praedikat.gilt_of_initial`.
-/
module

public import Core.Ast.Semantik.XKind.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- Membership survives dropping the bound cell. -/
theorem ohneGebunden_mem {gebunden : Zelle} {u : Zelle} {xs : List Zelle}
    (h : u ∈ ohneGebunden gebunden xs) : u ∈ xs := by
  simp only [ohneGebunden, List.mem_filter] at h
  exact h.1

/-- A free cell kept by the drop is observed with its proof. -/
theorem ohneGebunden_beobachtet {gebunden : Zelle} {u : Zelle} {xs : List Zelle}
    (hmem : u ∈ xs) (hfrei : u ≠ gebunden) :
    u ∈ ohneGebunden gebunden xs := by
  simp only [ohneGebunden, List.mem_filter]
  exact ⟨hmem, decide_eq_true_eq.mpr hfrei⟩

/-- Two updates with the same bound cell agree wherever the underlying
    contents agree on the free cells and on the domain value. -/
theorem update_agree (f₁ f₂ : Zelle → Int) (gebunden w : Zelle)
    (xs : List Zelle) (h : ∀ u ∈ xs, f₁ u = f₂ u) (hdom : f₁ w = f₂ w)
    (u : Zelle) (hmem : u ∈ xs) :
    Function.update f₁ gebunden (f₁ w) u =
      Function.update f₂ gebunden (f₂ w) u := by
  by_cases heq : u = gebunden
  · subst heq
    simp only [Function.update_self]
    exact hdom
  · simp only [Function.update_of_ne heq]
    exact h u hmem

/-- The update agreement over the observed cells of a body: the bound cell
    takes the domain values (which agree on the extent), every other observed
    cell is free. -/
theorem update_stimmt (f₁ f₂ : Zelle → Int) (e : XUmgebung) (r : XPraedikat)
    (gebunden : Zelle) (zellen : List Zelle) (w : Zelle)
    (hfrei : ∀ u ∈ r.beobachtet e, u ≠ gebunden → f₁ u = f₂ u)
    (hdom : ∀ v ∈ zellen, f₁ v = f₂ v) (hmem : w ∈ zellen) :
    ∀ u ∈ r.beobachtet e,
      Function.update f₁ gebunden (f₁ w) u =
        Function.update f₂ gebunden (f₂ w) u := by
  intro u hcell
  by_cases heq : u = gebunden
  · subst heq
    simp only [Function.update_self]
    exact hdom w hmem
  · simp only [Function.update_of_ne heq]
    exact hfrei u hcell heq

/-- An expression read under two updates agrees when the contents agree on its
    cells and on the domain value. -/
theorem ausdruck_update_stimmt (a : Ausdruck) (f₁ f₂ : Zelle → Int)
    (gebunden w : Zelle)
    (h : ∀ u ∈ a.zellen, f₁ u = f₂ u) (hdom : f₁ w = f₂ w) :
    a.wert (Function.update f₁ gebunden (f₁ w)) =
      a.wert (Function.update f₂ gebunden (f₂ w)) := by
  exact a.wert_kongruent _ _
    fun u hmem => update_agree f₁ f₂ gebunden w _ h hdom u hmem

/-- The selected values agree under two contents when the filter is stable and
    the contents agree on the filter cells, the extent and the value cells. -/
theorem auswahlWerte_stabil (filter : XPraedikat) (wert : Ausdruck)
    (gebunden : Zelle) (f₁ f₂ : Zelle → Int) (e : XUmgebung)
    (zellen : List Zelle)
    (ihf : ∀ (g₁ g₂ : Zelle → Int),
      (∀ u ∈ filter.beobachtet e, g₁ u = g₂ u) →
        filter.haelt g₁ e → filter.haelt g₂ e)
    (hfrei : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u)
    (hdom : ∀ w ∈ zellen, f₁ w = f₂ w)
    (hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u) :
    auswahlWerte filter wert gebunden f₁ e zellen =
      auswahlWerte filter wert gebunden f₂ e zellen := by
  unfold auswahlWerte
  have hupd : ∀ w ∈ zellen, ∀ u ∈ filter.beobachtet e,
      Function.update f₁ gebunden (f₁ w) u =
        Function.update f₂ gebunden (f₂ w) u := by
    intro w hmem
    exact update_stimmt f₁ f₂ e filter gebunden zellen w hfrei hdom hmem
  have hbool : ∀ w ∈ zellen,
      filter.werteAus (Function.update f₁ gebunden (f₁ w)) e =
        filter.werteAus (Function.update f₂ gebunden (f₂ w)) e := by
    intro w hmem
    have h1 := ihf _ _ (hupd w hmem)
    have h2 := ihf _ _
      fun u hcell => (hupd w hmem u hcell).symm
    have hr1 : filter.werteAus (Function.update f₁ gebunden (f₁ w)) e = true ↔
        filter.haelt (Function.update f₁ gebunden (f₁ w)) e :=
      XPraedikat.werteAus_richtig filter _ _
    have hr2 : filter.werteAus (Function.update f₂ gebunden (f₂ w)) e = true ↔
        filter.haelt (Function.update f₂ gebunden (f₂ w)) e :=
      XPraedikat.werteAus_richtig filter _ _
    exact bool_gleich_von_gleich_wahr _ _ (hr1.trans ((Iff.intro h1 h2).trans hr2.symm))
  have hval : ∀ w ∈ zellen.filter (fun w =>
        filter.werteAus (Function.update f₂ gebunden (f₂ w)) e),
      (fun w => wert.wert (Function.update f₁ gebunden (f₁ w))) w =
        (fun w => wert.wert (Function.update f₂ gebunden (f₂ w))) w := by
    intro w hmem
    simp only [List.mem_filter] at hmem
    exact ausdruck_update_stimmt wert f₁ f₂ gebunden w hwert (hdom w hmem.1)
  rw [List.filter_congr hbool]
  exact List.map_congr_left hval

/-- The observed cells of each constructor, as rewrite equations. -/
theorem beobachtet_alle (bereich : XBereich) (gebunden : Zelle)
    (rumpf : XPraedikat) (e : XUmgebung) :
    (XPraedikat.alle bereich gebunden rumpf).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) := rfl

theorem beobachtet_zaehlt (bereich : XBereich) (gebunden : Zelle)
    (rumpf : XPraedikat) (erwartet : Ausdruck) (e : XUmgebung) :
    (XPraedikat.zaehlt bereich gebunden rumpf erwartet).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) ++
        erwartet.zellen := rfl

theorem beobachtet_existiert (bereich : XBereich) (gebunden : Zelle)
    (rumpf : XPraedikat) (e : XUmgebung) :
    (XPraedikat.existiert bereich gebunden rumpf).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) := rfl

theorem beobachtet_enthaelt (element : Ausdruck) (bereich : XBereich)
    (gebunden : Zelle) (e : XUmgebung) :
    (XPraedikat.enthaelt element bereich gebunden).beobachtet e =
      element.zellen ++ e.zellen bereich := rfl

theorem beobachtet_erreicht (von bis : Ausdruck) (feld : String)
    (schranke : Nat) (e : XUmgebung) :
    (XPraedikat.erreicht von bis feld schranke).beobachtet e =
      von.zellen ++ bis.zellen := rfl

theorem beobachtet_folgt (a b : XPraedikat) (e : XUmgebung) :
    (XPraedikat.folgt a b).beobachtet e =
      a.beobachtet e ++ b.beobachtet e := rfl

theorem beobachtet_faltetAdd (bereich : XBereich) (gebunden : Zelle)
    (filter : XPraedikat) (wert : Ausdruck) (leer : Option Ausdruck)
    (erwartet : Ausdruck) (e : XUmgebung) :
    (XPraedikat.faltetAdd bereich gebunden filter wert leer erwartet).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++
        erwartet.zellen := rfl

theorem beobachtet_faltetMin (bereich : XBereich) (gebunden : Zelle)
    (filter : XPraedikat) (wert : Ausdruck) (leer : Option Ausdruck)
    (erwartet : Ausdruck) (e : XUmgebung) :
    (XPraedikat.faltetMin bereich gebunden filter wert leer erwartet).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++
        erwartet.zellen := rfl

theorem beobachtet_faltetMax (bereich : XBereich) (gebunden : Zelle)
    (filter : XPraedikat) (wert : Ausdruck) (leer : Option Ausdruck)
    (erwartet : Ausdruck) (e : XUmgebung) :
    (XPraedikat.faltetMax bereich gebunden filter wert leer erwartet).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++
        erwartet.zellen := rfl

theorem beobachtet_faltetUnd (bereich : XBereich) (gebunden : Zelle)
    (filter wert : XPraedikat) (e : XUmgebung) :
    (XPraedikat.faltetUnd bereich gebunden filter wert).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        ohneGebunden gebunden (wert.beobachtet e) := rfl

theorem beobachtet_faltetOder (bereich : XBereich) (gebunden : Zelle)
    (filter wert : XPraedikat) (e : XUmgebung) :
    (XPraedikat.faltetOder bereich gebunden filter wert).beobachtet e =
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        ohneGebunden gebunden (wert.beobachtet e) := rfl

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
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) :=
        List.mem_append_right (e.zellen bereich) (ohneGebunden_beobachtet hcell hne)
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) :=
        List.mem_append_left (ohneGebunden gebunden (rumpf.beobachtet e)) hcell
      exact h v hmem
    exact ih _ _ e
      (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem) (hq w hmem)
  | existiert bereich gebunden rumpf ih =>
    intro f₁ f₂ e h hq
    obtain ⟨w, hmem, hw⟩ := hq
    have hfrei : ∀ u ∈ rumpf.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) :=
        List.mem_append_right (e.zellen bereich) (ohneGebunden_beobachtet hcell hne)
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) :=
        List.mem_append_left (ohneGebunden gebunden (rumpf.beobachtet e)) hcell
      exact h v hmem
    exact ⟨w, hmem, ih _ _ e
      (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem) hw⟩
  | zaehlt bereich gebunden rumpf erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ rumpf.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) ++
          erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_left (erwartet.zellen)
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) ++
          erwartet.zellen :=
        List.mem_append_left
          (ohneGebunden gebunden (rumpf.beobachtet e) ++ erwartet.zellen) hcell
      exact h v hmem
    have herw : erwartet.wert f₁ = erwartet.wert f₂ :=
      erwartet.wert_kongruent _ _ fun u hcell =>
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) ++
            erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right
              (ohneGebunden gebunden (rumpf.beobachtet e)) hcell)
        h u hmem
    have hfil : ∀ w ∈ e.zellen bereich,
        rumpf.werteAus (Function.update f₁ gebunden (f₁ w)) e =
          rumpf.werteAus (Function.update f₂ gebunden (f₂ w)) e := by
      intro w hmem
      have h1 := ih _ _ e
        (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem)
      have h2 := ih _ _ e
        fun u hcell =>
          (update_stimmt f₁ f₂ e rumpf gebunden _ w hfrei hdom hmem u hcell).symm
      have hr1 := XPraedikat.werteAus_richtig rumpf _ _
      have hr2 := XPraedikat.werteAus_richtig rumpf _ _
      exact bool_gleich_von_gleich_wahr _ _
        (hr1.trans ((Iff.intro h1 h2).trans hr2.symm))
    have herf : erfuellte rumpf gebunden f₁ e (e.zellen bereich) =
        erfuellte rumpf gebunden f₂ e (e.zellen bereich) := by
      unfold erfuellte
      exact List.filter_congr hfil
    have hhq : ((erfuellte rumpf gebunden f₁ e (e.zellen bereich)).length : Int)
        = erwartet.wert f₁ := hq
    have hgoal : ((erfuellte rumpf gebunden f₂ e (e.zellen bereich)).length : Int)
        = erwartet.wert f₂ := by
      rw [← herf, ← herw]
      exact hhq
    exact hgoal
  | enthaelt element bereich gebunden =>
    intro f₁ f₂ e h hq
    obtain ⟨w, hmem, hw⟩ := hq
    have hdom : f₁ w = f₂ w := by
      have hmem : w ∈ element.zellen ++ e.zellen bereich :=
        List.mem_append_right (element.zellen) hmem
      exact h w hmem
    have hag : ∀ u ∈ element.zellen, f₁ u = f₂ u := by
      intro u hcell
      have hmem : u ∈ element.zellen ++ e.zellen bereich :=
        List.mem_append_left (e.zellen bereich) hcell
      exact h u hmem
    have hval := ausdruck_update_stimmt element f₁ f₂ gebunden w hag hdom
    simp only [XPraedikat.haelt]
    exact ⟨w, hmem, by rw [← hval, hw, hdom]⟩
  | erreicht von bis feld schranke =>
    intro f₁ f₂ e h hq
    have hvon : von.wert f₁ = von.wert f₂ :=
      von.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ von.zellen ++ bis.zellen :=
          List.mem_append_left (bis.zellen) hcell
        exact h u hmem
    have hbis : bis.wert f₁ = bis.wert f₂ :=
      bis.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ von.zellen ++ bis.zellen :=
          List.mem_append_right (von.zellen) hcell
        exact h u hmem
    simp only [XPraedikat.haelt, hvon, hbis] at hq ⊢
    exact hq
  | folgt a b iha ihb =>
    intro f₁ f₂ e h hq ha
    have ha1 : a.haelt f₁ e := by
      have hsym : ∀ z ∈ a.beobachtet e, f₂ z = f₁ z := by
        intro z hcell
        have hmem : z ∈ a.beobachtet e ++ b.beobachtet e :=
          List.mem_append_left (b.beobachtet e) hcell
        exact (h z hmem).symm
      exact iha f₂ f₁ e hsym ha
    have hb1 := hq ha1
    have hbeo : ∀ z ∈ b.beobachtet e, f₁ z = f₂ z := by
      intro z hcell
      have hmem : z ∈ a.beobachtet e ++ b.beobachtet e :=
        List.mem_append_right (a.beobachtet e) hcell
      exact h z hmem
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
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_left
            (wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen)
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_left
          (ohneGebunden gebunden (filter.beobachtet e) ++ wert.zellen ++
            (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen) hcell
      exact h v hmem
    have hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u := by
      intro u hcell
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
            (List.mem_append_left
              ((leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen) hcell))
      exact h u hmem
    have herw : erwartet.wert f₁ = erwartet.wert f₂ :=
      erwartet.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
            wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
              (List.mem_append_right (wert.zellen)
                (List.mem_append_right ((leer.toList.map Ausdruck.zellen).flatten) hcell)))
        exact h u hmem
    have hleer : ∀ d ∈ leer.toList, d.wert f₁ = d.wert f₂ := by
      intro d hd
      exact d.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
            wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
              (List.mem_append_right (wert.zellen)
                (List.mem_append_left (erwartet.zellen)
                  (List.mem_flatten.mpr
                    ⟨d.zellen, List.mem_map.mpr ⟨d, hd, rfl⟩, hcell⟩))))
        exact h u hmem
    have haus := auswahlWerte_stabil filter wert gebunden f₁ f₂ e
      (e.zellen bereich) (fun g₁ g₂ => ih g₁ g₂ e) hfrei hdom hwert
    have hleerV : (leer.map fun d => d.wert f₁) = (leer.map fun d => d.wert f₂) := by
      cases leer with
      | none => rfl
      | some d =>
        show some (d.wert f₁) = some (d.wert f₂)
        exact congrArg some (hleer d (by simp))
    have hhq : summeMitLeer (auswahlWerte filter wert gebunden f₁ e (e.zellen bereich))
        (leer.map fun d => d.wert f₁) = erwartet.wert f₁ := hq
    rw [haus, herw, hleerV] at hhq
    exact hhq
  | faltetMin bereich gebunden filter wert leer erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_left
            (wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen)
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_left
          (ohneGebunden gebunden (filter.beobachtet e) ++ wert.zellen ++
            (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen) hcell
      exact h v hmem
    have hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u := by
      intro u hcell
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
            (List.mem_append_left
              ((leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen) hcell))
      exact h u hmem
    have herw : erwartet.wert f₁ = erwartet.wert f₂ :=
      erwartet.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
            wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
              (List.mem_append_right (wert.zellen)
                (List.mem_append_right ((leer.toList.map Ausdruck.zellen).flatten) hcell)))
        exact h u hmem
    have hleer : ∀ d ∈ leer.toList, d.wert f₁ = d.wert f₂ := by
      intro d hd
      exact d.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
            wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
              (List.mem_append_right (wert.zellen)
                (List.mem_append_left (erwartet.zellen)
                  (List.mem_flatten.mpr
                    ⟨d.zellen, List.mem_map.mpr ⟨d, hd, rfl⟩, hcell⟩))))
        exact h u hmem
    have haus := auswahlWerte_stabil filter wert gebunden f₁ f₂ e
      (e.zellen bereich) (fun g₁ g₂ => ih g₁ g₂ e) hfrei hdom hwert
    have hleerV : (leer.map fun d => d.wert f₁) = (leer.map fun d => d.wert f₂) := by
      cases leer with
      | none => rfl
      | some d =>
        show some (d.wert f₁) = some (d.wert f₂)
        exact congrArg some (hleer d (by simp))
    have hhq : kleinsterMitLeer (auswahlWerte filter wert gebunden f₁ e (e.zellen bereich))
        (leer.map fun d => d.wert f₁) = some (erwartet.wert f₁) := hq
    rw [haus, herw, hleerV] at hhq
    exact hhq
  | faltetMax bereich gebunden filter wert leer erwartet ih =>
    intro f₁ f₂ e h hq
    have hfrei : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_left
            (wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen)
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_left
          (ohneGebunden gebunden (filter.beobachtet e) ++ wert.zellen ++
            (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen) hcell
      exact h v hmem
    have hwert : ∀ u ∈ wert.zellen, f₁ u = f₂ u := by
      intro u hcell
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
            (List.mem_append_left
              ((leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen) hcell))
      exact h u hmem
    have herw : erwartet.wert f₁ = erwartet.wert f₂ :=
      erwartet.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
            wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
              (List.mem_append_right (wert.zellen)
                (List.mem_append_right ((leer.toList.map Ausdruck.zellen).flatten) hcell)))
        exact h u hmem
    have hleer : ∀ d ∈ leer.toList, d.wert f₁ = d.wert f₂ := by
      intro d hd
      exact d.wert_kongruent _ _ fun u hcell => by
        have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
            wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen :=
          List.mem_append_right (e.zellen bereich)
            (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
              (List.mem_append_right (wert.zellen)
                (List.mem_append_left (erwartet.zellen)
                  (List.mem_flatten.mpr
                    ⟨d.zellen, List.mem_map.mpr ⟨d, hd, rfl⟩, hcell⟩))))
        exact h u hmem
    have haus := auswahlWerte_stabil filter wert gebunden f₁ f₂ e
      (e.zellen bereich) (fun g₁ g₂ => ih g₁ g₂ e) hfrei hdom hwert
    have hleerV : (leer.map fun d => d.wert f₁) = (leer.map fun d => d.wert f₂) := by
      cases leer with
      | none => rfl
      | some d =>
        show some (d.wert f₁) = some (d.wert f₂)
        exact congrArg some (hleer d (by simp))
    have hhq : groessterMitLeer (auswahlWerte filter wert gebunden f₁ e (e.zellen bereich))
        (leer.map fun d => d.wert f₁) = some (erwartet.wert f₁) := hq
    rw [haus, herw, hleerV] at hhq
    exact hhq
  | faltetUnd bereich gebunden filter wert ihf ihv =>
    intro f₁ f₂ e h hq w hmem hfil
    have hfreiF : ∀ u ∈ filter.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          ohneGebunden gebunden (wert.beobachtet e) :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_left (ohneGebunden gebunden (wert.beobachtet e))
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hfreiV : ∀ u ∈ wert.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          ohneGebunden gebunden (wert.beobachtet e) :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          ohneGebunden gebunden (wert.beobachtet e) :=
        List.mem_append_left
          (ohneGebunden gebunden (filter.beobachtet e) ++
            ohneGebunden gebunden (wert.beobachtet e)) hcell
      exact h v hmem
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
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          ohneGebunden gebunden (wert.beobachtet e) :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_left (ohneGebunden gebunden (wert.beobachtet e))
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hfreiV : ∀ u ∈ wert.beobachtet e, u ≠ gebunden → f₁ u = f₂ u := by
      intro u hcell hne
      have hmem : u ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          ohneGebunden gebunden (wert.beobachtet e) :=
        List.mem_append_right (e.zellen bereich)
          (List.mem_append_right (ohneGebunden gebunden (filter.beobachtet e))
            (ohneGebunden_beobachtet hcell hne))
      exact h u hmem
    have hdom : ∀ v ∈ e.zellen bereich, f₁ v = f₂ v := by
      intro v hcell
      have hmem : v ∈ e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
          ohneGebunden gebunden (wert.beobachtet e) :=
        List.mem_append_left
          (ohneGebunden gebunden (filter.beobachtet e) ++
            ohneGebunden gebunden (wert.beobachtet e)) hcell
      exact h v hmem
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
