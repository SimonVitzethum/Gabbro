module

public import Core.Annahme.Klausel.Wirkung.Pruefer
public import Core.Annahme.Klausel.Wirkung.LaufGut
public import Core.Annahme.Klausel.Wirkung.GutErhaltung
public import Core.Annahme.Klausel.Wirkung.Invarianten
public import Core.Annahme.Klausel.Wirkung.Transitiv

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- A step of context `c` belongs to the call of `f`: a frame of `f` lies on
    the continuation stack of `c`, or is the top frame. Steps in the frame
    of a transitively called function are covered: while the callee runs,
    the caller frame waits on the stack. -/
def AufrufEbene (frame : Rahmen) (f : Identifier) : Prop :=
  frame.funktion = some f ∨ ∃ k ∈ frame.fortsetzungen, k.funktion = some f

theorem aufrufEbene_top {frame : Rahmen} {f : Identifier}
    (h : frame.funktion = some f) : AufrufEbene frame f :=
  Or.inl h

theorem aufrufEbene_kont {frame : Rahmen} {f : Identifier}
    {k : Fortsetzung} (hmem : k ∈ frame.fortsetzungen)
    (h : k.funktion = some f) : AufrufEbene frame f :=
  Or.inr ⟨k, hmem, h⟩

/-- The static call chain of a frame: an empty top frame, the running entry
    with an empty stack, a one-deep frame over a recorded continuation, or a
    two-deep frame over two recorded continuations. A named continuation
    names the static caller of the function below it and resumes inside the
    caller body; an anonymous continuation restores a top-level frame. The
    entry function anchors the top of the chain: a running frame with an
    empty stack runs the entry. -/
def KettenGut (code : List Befehl) (tab : List (Identifier × Nat × Nat))
    (haupt : Identifier) (frame : Rahmen) : Prop :=
  (frame.funktion = none ∧ frame.fortsetzungen = []) ∨
  (frame.funktion = some haupt ∧ frame.fortsetzungen = []) ∨
  (∃ g k, frame.funktion = some g ∧ frame.fortsetzungen = [k] ∧
    KontGut code tab k ∧
    (k.funktion = none ∨
      (∃ h, k.funktion = some h ∧ g ∈ direkteRufe code h))) ∨
  (∃ g k₁ k₂ h₁, frame.funktion = some g ∧ frame.fortsetzungen = [k₁, k₂] ∧
    KontGut code tab k₁ ∧ k₁.funktion = some h₁ ∧ g ∈ direkteRufe code h₁ ∧
    KontGut code tab k₂ ∧
    (k₂.funktion = none ∨
      (∃ h₂, k₂.funktion = some h₂ ∧ h₁ ∈ direkteRufe code h₂)))

/-- An empty frame starts a chain: no function, no continuation. -/
theorem kette_leer {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {frame : Rahmen}
    (hfn : frame.funktion = none) (hst : frame.fortsetzungen = []) :
    KettenGut code tab haupt frame :=
  Or.inl ⟨hfn, hst⟩

/-- A top-level frame keeps an empty stack. -/
theorem kette_top_stack {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {frame : Rahmen}
    (hk : KettenGut code tab haupt frame) (hfn : frame.funktion = none) :
    frame.fortsetzungen = [] := by
  rcases hk with ⟨_, hst⟩ | ⟨hhaupt, _⟩ | ⟨_, _, hg, _, _, _⟩ |
    ⟨_, _, _, _, hg, _, _, _, _, _, _⟩
  · exact hst
  · rw [hfn] at hhaupt
    cases hhaupt
  · rw [hfn] at hg
    cases hg
  · rw [hfn] at hg
    cases hg

/-- The chain law: the running function of a chained frame is the watched
    function or a direct callee of it; on a two-deep stack whose bottom
    continuation is named, the witnesses name both static callers and the
    bottom caller is the watched function. -/
theorem kette_aktiv {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {frame : Rahmen} {f : Identifier}
    (hk : KettenGut code tab haupt frame) (haktiv : Aktiv frame f) :
    ∃ g, frame.funktion = some g ∧
      (g = f ∨ g ∈ direkteRufe code f ∨
        ∃ h₁ k₁ k₂ h₂, KontGut code tab k₁ ∧ k₁.funktion = some h₁ ∧
          h₁ ∈ direkteRufe code f ∧ g ∈ direkteRufe code h₁ ∧
          KontGut code tab k₂ ∧ k₂.funktion = some h₂ ∧ h₂ = f) := by
  rcases hk with ⟨hfn, hst⟩ | ⟨hhaupt, hst⟩   | ⟨g, k, hg, hst, _, hfall⟩ |
    ⟨g, k₁, k₂, h₁, hg, hst, hkont1, hk1, hgdir, hkont2, hfall⟩
  · rcases haktiv with h | ⟨k, hmem, _⟩
    · rw [hfn] at h
      cases h
    · rw [hst] at hmem
      cases hmem
  · rcases haktiv with h | ⟨k, hmem, _⟩
    · exact ⟨haupt, hhaupt, Or.inl (Option.some.inj (hhaupt.symm.trans h))⟩
    · rw [hst] at hmem
      cases hmem
  · refine ⟨g, hg, ?_⟩
    rcases haktiv with h | ⟨k', hmem, hkf⟩
    · exact Or.inl (Option.some.inj (hg.symm.trans h))
    · rw [hst] at hmem
      have heq : k' = k := List.mem_singleton.mp hmem
      subst heq
      rcases hfall with hnone | ⟨h, hh, hgdir⟩
      · rw [hnone] at hkf
        cases hkf
      · have heq2 : h = f := Option.some.inj (hh.symm.trans hkf)
        subst heq2
        exact Or.inr (Or.inl hgdir)
  · refine ⟨g, hg, ?_⟩
    rcases haktiv with h | ⟨k', hmem, hkf⟩
    · exact Or.inl (Option.some.inj (hg.symm.trans h))
    · rw [hst] at hmem
      rcases List.mem_cons.mp hmem with rfl | hmem2
      · have heq : h₁ = f := Option.some.inj (hk1.symm.trans hkf)
        subst heq
        exact Or.inr (Or.inl hgdir)
      · have heq : k' = k₂ := List.mem_singleton.mp hmem2
        subst heq
        rcases hfall with hnone | ⟨h₂, hh2, hh1dir⟩
        · rw [hnone] at hkf
          cases hkf
        · have heq : h₂ = f := Option.some.inj (hh2.symm.trans hkf)
          have hh1f : h₁ ∈ direkteRufe code f := by
            rw [heq] at hh1dir
            exact hh1dir
          exact Or.inr (Or.inr ⟨h₁, k₁, k', h₂, hkont1, hk1, hh1f, hgdir,
            hkont2, hh2, heq⟩)

/-- A named continuation that a running call returns through names the entry:
    under the one-level discipline every other body is call-free, so a body
    with a call is the entry body. -/
theorem kette_flach {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {k : Fortsetzung} {h g : Identifier}
    (hfakten : StrukturFakten code tab haupt)
    (hkont : KontGut code tab k) (hkf : k.funktion = some h)
    (hgdir : g ∈ direkteRufe code h) :
    h = haupt := by
  obtain ⟨start, len, hmem_tab, _, _⟩ := hkont h hkf
  rcases hfakten.blaetter _ hmem_tab with hval | hleer
  · exact Subtype.ext hval
  · exfalso
    have hempty : direkteRufe code h = [] := direkteRufe_leer hleer
    rw [hempty] at hgdir
    cases hgdir

/-- Reachability over the frame stack: the head instruction of a chained
    good frame lies in the call hull of every function active at the frame.
    The running body holds the head; a one-deep chain is the watched body or
    a direct callee body; a two-deep chain collapses because both static
    callers are the entry. -/
theorem kette_huelle_mem {code : List Befehl} {tab : List (Identifier × Nat × Nat)}
    {haupt : Identifier} {frame : Rahmen} {s : Zustand} {c : Kontext}
    {f : Identifier} {b : Befehl}
    (hfakten : StrukturFakten code tab haupt)
    (hg : RahmenVollGut code tab haupt frame)
    (hk : KettenGut code tab haupt frame)
    (haktiv : Aktiv frame f)
    (hkopf : kopf code s c = some b)
    (hframe : s.lokal c = frame) :
    b ∈ huelleKoerper code f := by
  obtain ⟨g, hfn, hfall⟩ := kette_aktiv hk haktiv
  have hmem_body : b ∈ koerperVon code g := by
    have hgut : RahmenGut code tab (s.lokal c) := by
      rw [hframe]
      exact hg.1
    have hfn' : (s.lokal c).funktion = some g := by
      rw [hframe]
      exact hfn
    obtain ⟨f', start, len, hfind, hlo, hhi⟩ :=
      koerper_find hgut hfakten.eindeutig hfn' hfakten.parse
    have hpc : code[(s.lokal c).pc]? = some b := kopf_an_pc hkopf
    exact koerper_mem hfind hpc hlo hhi
  rcases hfall with rfl | hgdir | ⟨h₁, _, _, h₂, hkont1, hk1, hh1dir, hgdir, hkont2, hh2, hfeq⟩
  · exact huelle_kette.mpr (Or.inl hmem_body)
  · exact huelle_kette.mpr (Or.inr ⟨g, hgdir, hmem_body⟩)
  · have e1 : h₁ = haupt := kette_flach hfakten hkont1 hk1 hgdir
    rw [e1] at hgdir hh1dir
    rw [← hfeq] at hh1dir
    have e2 : h₂ = haupt := kette_flach hfakten hkont2 hh2 hh1dir
    rw [← e2, hfeq] at hgdir
    exact huelle_kette.mpr (Or.inr ⟨g, hgdir, hmem_body⟩)

/-- The run invariant over the frame stack: along an ideal run whose start
    state is fully good and whose every step preserves full goodness, every
    state is fully good. The run premise anchors the induction at the start
    state; the step premise is the preservation work of the checker. -/
theorem lauf_gut (q : Fragment) (P : Katalog.Plattform)
    (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (hlauf : Maschine.I.Laeufe (Fragment.einheit q P) ρ)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (hinit : ZustandVollGut q.code tab haupt
      (Maschine.I.startzustand (Fragment.einheit q P) ρ.start).2)
    (herhalt : ∀ t, ZustandVollGut q.code tab haupt (ρ.zeit.zustand t) →
      ZustandVollGut q.code tab haupt (ρ.zeit.zustand (t + 1)))
    (t : Nat) : ZustandVollGut q.code tab haupt (ρ.zeit.zustand t) := by
  induction t with
  | zero =>
      obtain ⟨_, _, _, h0, _, _, _⟩ := hlauf
      rw [h0]
      exact hinit
  | succ t ih => exact herhalt t ih

end Gabbro.Core.Annahme.Klausel.Wirkung
