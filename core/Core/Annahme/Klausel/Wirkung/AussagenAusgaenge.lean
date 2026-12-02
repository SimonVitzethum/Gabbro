module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The `quits` leg reading: at every step of a call of `f`, a returning
    head exits through the admitted return channel and a halted frame
    through the admitted abort channel. A refusing call or start ends
    through abort, which the checker therefore requires in `Q`. Pinned for
    the future `clausesHold` leg. Exit completeness (no other way to leave
    a call) awaits the run induction over whole calls. -/
def QuitsCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeQuits p f = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      (istRueckkehr b = true → "return" ∈ v.quits) ∧
      ((s.lokal c).stopp.isSome = true → "abort" ∈ v.quits)

theorem quitsCall : QuitsCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b hs hpos
  have hquits : "return" ∈ v.quits ∧ "abort" ∈ v.quits := by
    simp only [pruefeQuits, hvertrag] at hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨_hstruct, hret⟩, habort⟩ := hok
    exact ⟨decide_eq_true_eq.mp hret, decide_eq_true_eq.mp habort⟩
  exact ⟨fun _ => hquits.1, fun _ => hquits.2⟩
  exact ⟨fun _ => hquits.1, fun _ => hquits.2⟩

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

/-- The `load` leg reading: at every step of a call of `f`, a call head
    names either a defined function or a declared load interface. Pinned for
    the future `clausesHold` leg. -/
def LoadCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeLoad p f = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl) (z : Identifier),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      rufName b = some z →
      z.val ∈ definierteNamen p.code ∨ String.mk z.val ∈ v.load

theorem loadCall : LoadCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b z hs hpos hruf
  have hmem : b ∈ p.code := by
    rw [← hcode]
    exact kopf_mem (gehoertZu_kopf hpos)
  have h1 : z ∈ (rufName b).toList := by
    rw [hruf]
    exact List.mem_singleton.mpr rfl
  have h2 : z ∈ (rufName b).toList ++ (starteName b).toList :=
    List.mem_append.mpr (Or.inl h1)
  have hz : z ∈ rufZieleAlle p.code := by
    simp only [rufZieleAlle]
    exact List.mem_flatMap.mpr ⟨b, hmem, h2⟩
  exact pruefeLoad_sound p f v hvertrag hok hz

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

/-- The `part` leg reading: at every step of a call of `f`, the executing
    position lies inside the declared placement section. Pinned for the
    future `clausesHold` leg. -/
def PartCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefePart p f = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      (s.lokal c).pc < (abschnittVonName v.part).2

theorem partCall : PartCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b hs hpos
  have hlt : (s.lokal c).pc < q.code.length := pc_im_code (gehoertZu_kopf hpos)
  rw [hcode] at hlt
  have hlen := pruefePart_sound p f v hvertrag hok
  exact lt_of_lt_of_le hlt (le_trans hlen (Nat.sub_le _ _))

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
    admitted target row, and every step it executes is allowed there.
    Pinned for the future `clausesHold` leg. -/
def ArchCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeArch p f P = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      P ∈ v.arch ∧ Befehl.platformAllowed P b = true

theorem archCall : ArchCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b hs hpos
  have hmem : b ∈ p.code := by
    rw [← hcode]
    exact kopf_mem (gehoertZu_kopf hpos)
  have harch := pruefeArch_sound p f P v hvertrag hok
  exact ⟨harch.1, harch.2 b hmem⟩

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
