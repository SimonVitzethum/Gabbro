/-
  File:      core/Core/Ast/Expression/XKind/Fussabdruck.lean
  Subject:   THE FOOTPRINT INFRASTRUCTURE OF THE EXTENDED PREDICATES.

  Observed cells without the bound cell, agreement of updated contents
  and selected values, and the unfolding equations of the observation.
-/
module

public import Core.Ast.Expression.XKind.Meaning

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
    auswahlWerte
        (fun w => filter.werteAus (Function.update f₁ gebunden (f₁ w)) e)
        (fun w => wert.wert (Function.update f₁ gebunden (f₁ w))) zellen =
      auswahlWerte
        (fun w => filter.werteAus (Function.update f₂ gebunden (f₂ w)) e)
        (fun w => wert.wert (Function.update f₂ gebunden (f₂ w))) zellen := by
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

end Gabbro.Core.Ast.Semantik
