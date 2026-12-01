/-
  File:      core/Core/Ast/Expression/XKind/LaeufeVollstaendig.lean
  Subject:   COMPLETENESS of the extended predicates over runs.

  The proofs behind `XInvariantCompleteAussage` of
  `Core/Ast/Expression/XKind/Laeufe`: a refused loader premise exhibits a
  violated predicate on its content, a refused command premise a command
  writing an observed cell, and the completeness theorem lifts both to a
  constructed ideal cut or a step-level counterexample.
-/
module

public import Core.Ast.Expression.XKind.Laeufe

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core

/-- A refused loader premise exhibits a violated predicate on its content. -/
theorem xStartVerletzt (inhalt : Zelle → Int) (e : XUmgebung) (qs : List XPraedikat)
    (h : pruefeStartX inhalt e qs = false) : ∃ q ∈ qs, ¬ q.haelt inhalt e := by
  induction qs with
  | nil =>
    simp only [pruefeStartX, List.all_nil] at h
    exact (Bool.false_ne_true h.symm).elim
  | cons q qs ih =>
    have hcons : (q.werteAus inhalt e && pruefeStartX inhalt e qs) = false := h
    by_cases hA : q.werteAus inhalt e = true
    · have hB : pruefeStartX inhalt e qs = false := by
        cases hBv : pruefeStartX inhalt e qs with
        | true => rw [hA, hBv] at hcons; exact (Bool.false_ne_true hcons.symm).elim
        | false => rfl
      obtain ⟨r, hr, hviol⟩ := ih hB
      exact ⟨r, List.mem_cons.mpr (Or.inr hr), hviol⟩
    · refine ⟨q, List.mem_cons.mpr (Or.inl rfl), fun hh => hA ?_⟩
      exact (XPraedikat.werteAus_richtig q inhalt e).mpr hh

/-- A refused footprint exhibits a written observed cell. -/
theorem xZelleSchreibt (zs : List Zelle) (schreibt : Zelle → Bool)
    (h : (zs.all fun z => decide (schreibt z = false)) = false) :
    ∃ z ∈ zs, schreibt z = true := by
  induction zs with
  | nil =>
    simp only [List.all_nil] at h
    exact (Bool.false_ne_true h.symm).elim
  | cons z zs ih =>
    have hcons : (decide (schreibt z = false) &&
      (zs.all fun z => decide (schreibt z = false))) = false := h
    by_cases hd : decide (schreibt z = false) = true
    · have hrest : (zs.all fun z => decide (schreibt z = false)) = false := by
        cases hr : (zs.all fun z => decide (schreibt z = false)) with
        | true => rw [hd, hr] at hcons; exact (Bool.false_ne_true hcons.symm).elim
        | false => rfl
      obtain ⟨w, hw, htrue⟩ := ih hrest
      exact ⟨w, List.mem_cons.mpr (Or.inr hw), htrue⟩
    · cases hsz : schreibt z with
      | true => exact ⟨z, List.mem_cons.mpr (Or.inl rfl), hsz⟩
      | false => exact absurd hsz (fun heq => hd (decide_eq_true_eq.mpr heq))

/-- A refused command premise exhibits a command writing an observed cell. -/
theorem xSchreibtVerletzt (qs : List XPraedikat) (e : XUmgebung)
    (schreibt : Zelle → Bool)
    (h : pruefeBefehlErhaltX qs e schreibt = false) :
    ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, schreibt z = true := by
  induction qs with
  | nil =>
    simp only [pruefeBefehlErhaltX, List.all_nil] at h
    exact (Bool.false_ne_true h.symm).elim
  | cons q qs ih =>
    have hcons : (((q.beobachtet e).all fun z => decide (schreibt z = false)) &&
      pruefeBefehlErhaltX qs e schreibt) = false := h
    by_cases hA : ((q.beobachtet e).all fun z => decide (schreibt z = false)) = true
    · have hB : pruefeBefehlErhaltX qs e schreibt = false := by
        cases hBv : pruefeBefehlErhaltX qs e schreibt with
        | true => rw [hA, hBv] at hcons; exact (Bool.false_ne_true hcons.symm).elim
        | false => rfl
      obtain ⟨r, hr, z, hz, htrue⟩ := ih hB
      exact ⟨r, List.mem_cons.mpr (Or.inr hr), z, hz, htrue⟩
    · have hA' : ((q.beobachtet e).all fun z => decide (schreibt z = false)) = false := by
        cases hv : ((q.beobachtet e).all fun z => decide (schreibt z = false)) with
        | true => exact (hA hv).elim
        | false => rfl
      obtain ⟨z, hz, htrue⟩ := xZelleSchreibt _ _ hA'
      exact ⟨q, List.mem_cons.mpr (Or.inl rfl), z, hz, htrue⟩

/-- A refused code premise exhibits a command writing an observed cell. -/
theorem xCodeVerletzt (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (h : p.code.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false) :
    ∃ b ∈ p.code, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true := by
  suffices aux : ∀ bs : List Befehl,
      bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false →
      ∃ b ∈ bs, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true from
    aux p.code h
  intro bs hbs
  induction bs with
  | nil =>
    simp only [List.all_nil] at hbs
    exact (Bool.false_ne_true hbs.symm).elim
  | cons b bs ih =>
    have hcons : (pruefeBefehlErhaltX qs e b.schreibtMoeglich &&
      bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich)) = false := hbs
    by_cases hA : pruefeBefehlErhaltX qs e b.schreibtMoeglich = true
    · have hB : bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false := by
        have hne : ¬ bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = true := by
          intro hT
          rw [hA, hT] at hcons
          exact Bool.false_ne_true hcons.symm
        cases heq : bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) with
        | true => exact (hne heq).elim
        | false => rfl
      obtain ⟨c, hc, q, hq, z, hz, htrue⟩ := ih hB
      exact ⟨c, List.mem_cons.mpr (Or.inr hc), q, hq, z, hz, htrue⟩
    · have hA' : pruefeBefehlErhaltX qs e b.schreibtMoeglich = false := by
        cases heq : pruefeBefehlErhaltX qs e b.schreibtMoeglich with
        | true => exact (hA heq).elim
        | false => rfl
      obtain ⟨q, hq, z, hz, htrue⟩ := xSchreibtVerletzt qs e _ hA'
      exact ⟨b, List.mem_cons.mpr (Or.inl rfl), q, hq, z, hz, htrue⟩

/-- COMPLETENESS: a refused fragment violates a predicate at a constructed
    cut or writes an observed cell. -/
theorem xInvariantComplete (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (P : Katalog.Plattform) (h : pruefeEinheitX p e qs = false) :
    (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
      ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ qs, ¬ q.gilt (ρ.zeit.zustand t.val) e)
    ∨ (∃ b ∈ p.code, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true) := by
  by_cases hstart : pruefeStartX p.speicher.initial e qs = true
  · by_cases hrestart : pruefeNeustartX qs e = true
    · have hcode : p.code.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false := by
        have hunfold : (pruefeStartX p.speicher.initial e qs &&
            pruefeNeustartX qs e &&
            p.code.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich)) = false := h
        rw [hstart, hrestart] at hunfold
        simp only [Bool.true_and] at hunfold
        exact hunfold
      exact Or.inr (xCodeVerletzt p e qs hcode)
    · have hrestartF : pruefeNeustartX qs e = false := by
        cases hv : pruefeNeustartX qs e with
        | true => exact (hrestart hv).elim
        | false => rfl
      have hneustart : pruefeStartX (fun _ => 0) e qs = false := hrestartF
      obtain ⟨q, hq, hviol⟩ := xStartVerletzt _ _ _ hneustart
      obtain ⟨ρ, hρ, hspur, hstep⟩ := xAbsturzLauf p P
      have hw0 : (p.einheit P).einrichtung.wiederanlauf.initial = fun _ _ => 0 := rfl
      have h1 : (ρ.zeit.zustand 1).initial = (fun _ => 0) := by
        have hns := hstep.neustart.2.2.2.1
        rw [hw0] at hns
        exact hns
      refine Or.inl ⟨ρ, hρ, ⟨1, Or.inr ⟨0, (_, _), rfl, hspur⟩⟩, q, hq, ?_⟩
      intro hg
      apply hviol
      simp only [XPraedikat.gilt] at hg
      rw [h1] at hg
      exact hg
  · have hstartF : pruefeStartX p.speicher.initial e qs = false := by
      cases hv : pruefeStartX p.speicher.initial e qs with
      | true => exact (hstart hv).elim
      | false => rfl
    obtain ⟨q, hq, hviol⟩ := xStartVerletzt _ _ _ hstartF
    obtain ⟨ρ, hρ⟩ := xIdealLauf p P
    have hinit : (ρ.zeit.zustand 0).initial = p.speicher.initial := by
      rw [hρ.2.2.2.1]
      rfl
    refine Or.inl ⟨ρ, hρ, ⟨0, Or.inl rfl⟩, q, hq, ?_⟩
    intro hg
    apply hviol
    simp only [XPraedikat.gilt] at hg
    rw [hinit] at hg
    exact hg

/-- The completeness sentence holds. -/
theorem xInvariantComplete_beweist : XInvariantCompleteAussage :=
  fun p e qs P h => xInvariantComplete p e qs P h

end Gabbro.Core.Ast.Semantik
