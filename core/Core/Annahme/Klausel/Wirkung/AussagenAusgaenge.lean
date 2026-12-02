module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf
public import Core.Annahme.Klausel.Wirkung.Transitiv

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The `quits` hull statement: the checker accepts `f`, so the admitted exits
    carry the normal return through the return channel and the halted frame
    through the abort channel. A refusing call or start ends through abort,
    which the checker therefore requires in `Q`. Static statement over the code
    of the hull, not over runs ("über dem Code der Hülle, nicht über Läufen"). -/
def QuitsHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeQuits p f = true →
    "return" ∈ v.quits ∧ "abort" ∈ v.quits

theorem quits_huelle : QuitsHuelleAussage := by
  intro p f v hvertrag hok
  simp only [pruefeQuits, hvertrag] at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨_hstruct, hret⟩, habort⟩ := hok
  exact ⟨decide_eq_true_eq.mp hret, decide_eq_true_eq.mp habort⟩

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

/-- The `load` hull statement: the checker accepts `f`, so every call target
    of the call hull of `f` (and the entry target) names either a defined
    function or a declared load interface. Static statement over the code of the
    hull, not over runs ("über dem Code der Hülle, nicht über Läufen"). -/
def LoadHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeLoad p f = true →
    ∀ z : Identifier,
      z ∈ rufZieleAlle (huelleKoerper p.code f) ∨ z ∈ (starteZiel p.code).toList →
      z.val ∈ definierteNamen p.code ∨ String.mk z.val ∈ v.load

theorem load_huelle : LoadHuelleAussage :=
  fun p f v hvertrag hok z hmem => pruefeLoad_sound p f v hvertrag hok hmem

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

/-- The `part` hull statement: the checker accepts `f`, so the code lies in
    the declared placement section. Static statement over the code of the hull,
    not over runs ("über dem Code der Hülle, nicht über Läufen"). -/
def PartHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefePart p f = true →
    p.code.length ≤ (abschnittVonName v.part).2 - (abschnittVonName v.part).1

theorem part_huelle : PartHuelleAussage :=
  fun p f v hvertrag hok => pruefePart_sound p f v hvertrag hok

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

/-- The `arch` hull statement: the checker accepts `f` for the target row `P`,
    so the row is admitted and every command of the call hull of `f` is allowed
    there. Static statement over the code of the hull, not over runs ("über dem
    Code der Hülle, nicht über Läufen"). -/
def ArchHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (P : Katalog.Plattform) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeArch p f P = true →
    ∀ b ∈ huelleKoerper p.code f,
      P ∈ v.arch ∧ Befehl.platformAllowed P b = true

theorem arch_huelle : ArchHuelleAussage :=
  fun p f P v hvertrag hok b hmem => pruefeArch_sound p f P v hvertrag hok hmem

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
