module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf
public import Core.Annahme.Klausel.Wirkung.AufrufEbene
public import Core.Annahme.Klausel.Wirkung.Transitiv

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The `quits` leg reading: at every step of a call of `f`, the head lies
    in the transitive call hull, a returning head exits through the admitted
    return channel and a halted frame through the admitted abort channel. A
    refusing call or start ends through abort, which the checker therefore
    requires in `Q`. Pinned for the future `clausesHold` leg. Exit
    completeness (no other way to leave a call) awaits the run induction
    over whole calls. -/
def QuitsCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
    vertragVon p f = some v →
    pruefeQuits p f = true →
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
    b ∈ huelleKoerper p.code f ∧
      ((istRueckkehr b = true → "return" ∈ v.quits) ∧
      ((s.lokal c).stopp.isSome = true → "abort" ∈ v.quits))

theorem quitsCall : QuitsCallAussage := by
  intro q P ρ p f v tab haupt t c s b hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  have hquits : "return" ∈ v.quits ∧ "abort" ∈ v.quits := by
    simp only [pruefeQuits, hvertrag] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨_hstruct, hret⟩, habort⟩ := hok
    exact ⟨decide_eq_true_eq.mp hret, decide_eq_true_eq.mp habort⟩
  exact ⟨hmem, fun _ => hquits.1, fun _ => hquits.2⟩

def quitsVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def quitsZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, quitsVertrag)]⟩

def QuitsErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefeQuits p f = true

theorem quits_erfuellbar : QuitsErfuellbarAussage :=
  ⟨quitsZeug, zeugF, quitsVertrag, rfl, rfl⟩

def QuitsAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeQuits p f = false

theorem quits_abgelehnt : QuitsAbgelehntAussage :=
  ⟨⟨zeugCode, [(zeugF, ⟨[0, 1], [], none, 2, 2, [], [], "code", [.x86_64]⟩)]⟩,
    zeugF, rfl⟩

/-- The `load` leg reading: at every step of a call of `f`, the head lies in
    the transitive call hull and a call head names either a defined function
    or a declared load interface. Pinned for the future `clausesHold` leg. -/
def LoadCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl) (z : Identifier),
    vertragVon p f = some v →
    pruefeLoad p f = true →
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
    rufName b = some z →
    b ∈ huelleKoerper p.code f ∧
      (z.val ∈ definierteNamen p.code ∨ String.mk z.val ∈ v.load)

theorem loadCall : LoadCallAussage := by
  intro q P ρ p f v tab haupt t c s b z hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos hruf
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  have hzb : z ∈ (rufName b).toList ++ (starteName b).toList := by
    have h1 : z ∈ (rufName b).toList := by
      rw [hruf]
      exact List.mem_singleton.mpr rfl
    exact List.mem_append.mpr (Or.inl h1)
  have hz : z ∈ rufZieleAlle (huelleKoerper p.code f) :=
    List.mem_flatMap.mpr ⟨b, hmem, hzb⟩
  exact ⟨hmem, pruefeLoad_sound p f v hvertrag hok (Or.inl hz)⟩

def loadVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def loadZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, loadVertrag)]⟩

def LoadErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefeLoad p f = true

theorem load_erfuellbar : LoadErfuellbarAussage :=
  ⟨loadZeug, zeugF, loadVertrag, rfl, rfl⟩

def zeugG : Identifier :=
  keywordName 'g' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

def LoadAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeLoad p f = false

theorem load_abgelehnt : LoadAbgelehntAussage :=
  ⟨⟨[.starte zeugG, .ende], [(zeugF, loadVertrag)]⟩, zeugF, rfl⟩

/-- The `part` leg reading: at every step of a call of `f`, the head lies in
    the transitive call hull and the executing position lies inside the
    declared placement section. Pinned for the future `clausesHold` leg. -/
def PartCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
    vertragVon p f = some v →
    pruefePart p f = true →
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
    b ∈ huelleKoerper p.code f ∧
      (s.lokal c).pc < (abschnittVonName v.part).2

theorem partCall : PartCallAussage := by
  intro q P ρ p f v tab haupt t c s b hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  have hlt : (s.lokal c).pc < q.code.length := pc_im_code (gehoertZu_kopf hpos)
  rw [hcode] at hlt
  have hlen := pruefePart_sound p f v hvertrag hok
  exact ⟨hmem, lt_of_lt_of_le hlt (le_trans hlen (Nat.sub_le _ _))⟩

def partVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def partZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, partVertrag)]⟩

def PartErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefePart p f = true

theorem part_erfuellbar : PartErfuellbarAussage :=
  ⟨partZeug, zeugF, partVertrag, rfl, rfl⟩

def PartAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefePart p f = false

theorem part_abgelehnt : PartAbgelehntAussage :=
  ⟨⟨zeugCode, [(zeugF, ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "daten", [.x86_64]⟩)]⟩,
    zeugF, rfl⟩

/-- The `arch` leg reading: every call of an accepted unit runs on an
    admitted target row, and every step it executes lies in the transitive
    call hull and is allowed there. Pinned for the future `clausesHold`
    leg. -/
def ArchCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9)
    (tab : List (Identifier × Nat × Nat)) (haupt : Identifier)
    (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
    vertragVon p f = some v →
    pruefeArch p f P = true →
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
    b ∈ huelleKoerper p.code f ∧
      P ∈ v.arch ∧ Befehl.platformAllowed P b = true

theorem archCall : ArchCallAussage := by
  intro q P ρ p f v tab haupt t c s b hvertrag hok hcode hfakten hlauf hinit herhalt hkette hs hpos
  have hg := lauf_gut q P ρ hlauf tab haupt hinit herhalt t
  rw [hs] at hg
  have hk := hkette t c
  rw [hs] at hk
  have hmem : b ∈ huelleKoerper q.code f :=
    kette_huelle_mem hfakten (hg c) hk (gehoertZu_aktiv hpos) (gehoertZu_kopf hpos) rfl
  rw [hcode] at hmem
  have harch := pruefeArch_sound p f P v hvertrag hok hmem
  exact ⟨hmem, harch.1, harch.2⟩

def archVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", [.x86_64]⟩

def archZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, archVertrag)]⟩

def ArchErfuellbarAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v ∧ pruefeArch p f .x86_64 = true

theorem arch_erfuellbar : ArchErfuellbarAussage :=
  ⟨archZeug, zeugF, archVertrag, rfl, rfl⟩

def ArchAbgelehntAussage : Prop :=
  ∃ (p : Programm9) (f : Identifier), pruefeArch p f .x86_64 = false

def archAbgelehntVertrag : Vertrag9 :=
  ⟨[0, 1], [], none, 2, 2, ["return", "abort"], [], "code", []⟩

def archAbgelehntZeug : Programm9 :=
  ⟨zeugCode, [(zeugF, archAbgelehntVertrag)]⟩

theorem arch_abgelehnt : ArchAbgelehntAussage :=
  ⟨archAbgelehntZeug, zeugF, rfl⟩

end Gabbro.Core.Annahme.Klausel.Wirkung
