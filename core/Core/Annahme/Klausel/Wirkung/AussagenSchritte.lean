module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf
public import Core.Annahme.Klausel.Wirkung.AufrufEbene
public import Core.Annahme.Klausel.Wirkung.Transitiv

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The `effs` leg reading: at every step of a call of `f`, the head lies in
    the transitive call hull and the machine reports its effect class, which
    is admitted by `E`. Pinned for the future `clausesHold` leg: the hull
    reachability goes through the frame-stack invariant of the ideal run,
    and the admission through the transitive checker decision. -/
def EffsCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
    vertragVon p f = some v →
    pruefeEffs p f = true →
    q.code = p.code →
    StrukturFakten q.code tab haupt →
    Maschine.I.Laeufe (Fragment.einheit q P) ρ →
    ZustandVollGut q.code tab haupt
      (Maschine.I.startzustand (Fragment.einheit q P) ρ.start).2 →
    (∀ t', ZustandVollGut q.code tab haupt (ρ.zeit.zustand t') →
      ZustandVollGut q.code tab haupt (ρ.zeit.zustand (t' + 1))) →
    (∀ t' c', KettenGut q.code tab haupt ((ρ.zeit.zustand t').lokal c')) →
    ρ.zeit.zustand t = s →
    GehoertZu q.code s c f b →
    b ∈ huelleKoerper p.code f ∧ klassenIndex b.klasse ∈ v.effs

theorem effsCall : EffsCallAussage := by
  intro q P ρ p f v tab haupt t c s b hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  exact ⟨hmem, pruefeEffs_sound p f v hvertrag hok hmem⟩

def effsVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def effsZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, effsVertrag)]⟩

def EffsErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefeEffs p f = true

theorem effs_erfuellbar : EffsErfuellbarAussage :=
  ⟨effsZeug, zeugF, effsVertrag, rfl, rfl⟩

def EffsAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeEffs p f = false

theorem effs_abgelehnt : EffsAbgelehntAussage :=
  ⟨⟨zeugCode, [(zeugF, ⟨[], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩)]⟩,
    zeugF, rfl⟩

/-- The `refs` leg reading: at every step of a call of `f`, the head lies in
    the transitive call hull and every resource it touches is named by `R`.
    Pinned for the future `clausesHold` leg. -/
def RefsCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
    vertragVon p f = some v →
    pruefeRefs p f = true →
    q.code = p.code →
    StrukturFakten q.code tab haupt →
    Maschine.I.Laeufe (Fragment.einheit q P) ρ →
    ZustandVollGut q.code tab haupt
      (Maschine.I.startzustand (Fragment.einheit q P) ρ.start).2 →
    (∀ t', ZustandVollGut q.code tab haupt (ρ.zeit.zustand t') →
      ZustandVollGut q.code tab haupt (ρ.zeit.zustand (t' + 1))) →
    (∀ t' c', KettenGut q.code tab haupt ((ρ.zeit.zustand t').lokal c')) →
    ρ.zeit.zustand t = s →
    GehoertZu q.code s c f b →
    b ∈ huelleKoerper p.code f ∧ ∀ r ∈ befehlRessourcen b, r ∈ v.refs

theorem refsCall : RefsCallAussage := by
  intro q P ρ p f v tab haupt t c s b hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  exact ⟨hmem, pruefeRefs_sound p f v hvertrag hok hmem⟩

def refsVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def refsZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, refsVertrag)]⟩

def RefsErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefeRefs p f = true

theorem refs_erfuellbar : RefsErfuellbarAussage :=
  ⟨refsZeug, zeugF, refsVertrag, rfl, rfl⟩

def RefsAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeRefs p f = false

theorem refs_abgelehnt : RefsAbgelehntAussage :=
  ⟨⟨zeugCode, []⟩, zeugF, rfl⟩

/-- The `moves` leg reading: without a `moves` clause, the head of every step
    of a call of `f` lies in the transitive call hull and never hands
    authority of the caller away. Pinned for the future `clausesHold` leg:
    the report is whether the head instruction transfers, and it never does.
    The `moves` postcondition itself (the caller no longer holds `a` and `d`
    holds it after normal return) needs booking-level handover machinery the
    model does not carry; it is open work. -/
def MovesCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
    vertragVon p f = some v →
    pruefeMovesWeg p f = true →
    q.code = p.code →
    StrukturFakten q.code tab haupt →
    Maschine.I.Laeufe (Fragment.einheit q P) ρ →
    ZustandVollGut q.code tab haupt
      (Maschine.I.startzustand (Fragment.einheit q P) ρ.start).2 →
    (∀ t', ZustandVollGut q.code tab haupt (ρ.zeit.zustand t') →
      ZustandVollGut q.code tab haupt (ρ.zeit.zustand (t' + 1))) →
    (∀ t' c', KettenGut q.code tab haupt ((ρ.zeit.zustand t').lokal c')) →
    ρ.zeit.zustand t = s →
    GehoertZu q.code s c f b →
    b ∈ huelleKoerper p.code f ∧ uebertraegt b = false

theorem movesCall : MovesCallAussage := by
  intro q P ρ p f v tab haupt t c s b hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  have hmoves : v.moves = none := by
    simp only [pruefeMovesWeg, hvertrag] at hok
    cases hm : v.moves with
    | some m =>
        simp only [hm] at hok
        cases hok
    | none => rfl
  exact ⟨hmem, pruefeMovesWeg_sound p f v hvertrag hmoves hok hmem⟩

def movesVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def movesZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, movesVertrag)]⟩

def MovesErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefeMovesWeg p f = true

theorem moves_erfuellbar : MovesErfuellbarAussage :=
  ⟨movesZeug, zeugF, movesVertrag, rfl, rfl⟩

def MovesAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeMovesWeg p f = false

theorem moves_abgelehnt : MovesAbgelehntAussage :=
  ⟨⟨zeugCode, [(zeugF, ⟨[0, 1], [], some ("a", "d"), 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩)]⟩,
    zeugF, rfl⟩

end Gabbro.Core.Annahme.Klausel.Wirkung
