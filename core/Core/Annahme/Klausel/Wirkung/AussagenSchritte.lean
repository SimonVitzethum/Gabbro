module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf
public import Core.Annahme.Klausel.Wirkung.Transitiv

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The `effs` hull statement: the checker accepts `f`, so every command of
    the call hull of `f` (body plus transitively called bodies) carries an
    effect class admitted by `E`. Static statement over the code of the hull,
    not over runs ("über dem Code der Hülle, nicht über Läufen"). -/
def EffsHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeEffs p f = true →
    ∀ b ∈ huelleKoerper p.code f, klassenIndex b.klasse ∈ v.effs

theorem effs_huelle : EffsHuelleAussage :=
  fun p f v hvertrag hok b hmem => pruefeEffs_sound p f v hvertrag hok hmem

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

/-- The `refs` hull statement: the checker accepts `f`, so every command of
    the call hull of `f` touches only resources named by `R`. Static statement
    over the code of the hull, not over runs ("über dem Code der Hülle, nicht
    über Läufen"). -/
def RefsHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeRefs p f = true →
    ∀ b ∈ huelleKoerper p.code f, ∀ r ∈ befehlRessourcen b, r ∈ v.refs

theorem refs_huelle : RefsHuelleAussage :=
  fun p f v hvertrag hok b hmem => pruefeRefs_sound p f v hvertrag hok hmem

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

/-- The `moves` hull statement (without a `moves` clause): the checker accepts
    `f`, so no command of the call hull of `f` hands authority of the caller
    away. Static statement over the code of the hull, not over runs ("über dem
    Code der Hülle, nicht über Läufen"). -/
def MovesHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeMovesWeg p f = true →
    ∀ b ∈ huelleKoerper p.code f, uebertraegt b = false

theorem moves_huelle : MovesHuelleAussage := by
  intro p f v hvertrag hok b hmem
  have hmoves : v.moves = none := by
    simp only [pruefeMovesWeg, hvertrag] at hok
    cases hm : v.moves with
    | some m =>
        simp only [hm] at hok
        cases hok
    | none => rfl
  exact pruefeMovesWeg_sound p f v hvertrag hmoves hok hmem

/-- The `moves` handover hull statement (with a `moves` clause): the checker
    accepts `f`, so the handover is realised in the hull — a transferring
    command is present in the body of `f` or of a direct callee. Static
    statement over the code of the hull, not over runs ("über dem Code der
    Hülle, nicht über Läufen"). -/
def MovesVorhandenHuelleAussage : Prop :=
  ∀ (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeMovesVorhanden p f = true →
    ∃ b ∈ huelleKoerper p.code f, uebertraegt b = true

theorem movesVorhanden_huelle : MovesVorhandenHuelleAussage :=
  fun p f v hvertrag hok => pruefeMovesVorhanden_sound p f v hvertrag hok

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
