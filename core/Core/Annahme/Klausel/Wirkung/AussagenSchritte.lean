module

public import Core.Annahme.Klausel.Wirkung.AussagenAufruf

@[expose] public section

namespace Gabbro.Core.Annahme.Klausel.Wirkung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Maschine

/-- The `effs` leg reading: at every step of a call of `f`, the machine
    reports the effect class of the step, and the reported class is admitted
    by `E`. Pinned for the future `clausesHold` leg: the report is the class
    index of the head instruction, and it holds because the checker decides
    every class of the elaborated body. -/
def EffsCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeEffs p f = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      klassenIndex b.klasse ∈ v.effs

theorem effsCall : EffsCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b hs hpos
  have hmem : b ∈ p.code := by
    rw [← hcode]
    exact kopf_mem (gehoertZu_kopf hpos)
  exact pruefeEffs_sound p f v hvertrag hok hmem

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

/-- The `refs` leg reading: at every step of a call of `f`, the machine
    reports the resources the step touches, and every reported resource is
    named by `R`. Pinned for the future `clausesHold` leg. -/
def RefsCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeRefs p f = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      ∀ r ∈ befehlRessourcen b, r ∈ v.refs

theorem refsCall : RefsCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b hs hpos
  have hmem : b ∈ p.code := by
    rw [← hcode]
    exact kopf_mem (gehoertZu_kopf hpos)
  exact pruefeRefs_sound p f v hvertrag hok hmem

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

/-- The `moves` leg reading: without a `moves` clause, no step of a call of
    `f` hands authority of the caller away. Pinned for the future
    `clausesHold` leg: the report is whether the head instruction transfers,
    and it never does. The `moves` postcondition itself (the caller no longer
    holds `a` and `d` holds it after normal return) needs booking-level
    handover machinery the model does not carry; it is open work. -/
def MovesCallAussage : Prop :=
  ∀ (q : Fragment) (P : Katalog.Plattform) (ρ : Maschine.I.Lauf (Fragment.einheit q P))
    (p : Programm9) (f : Identifier) (v : Vertrag9),
    vertragVon p f = some v →
    pruefeMovesWeg p f = true →
    q.code = p.code →
    ∀ (t : Nat) (c : Kontext) (s : Zustand) (b : Befehl),
      ρ.zeit.zustand t = some s →
      GehoertZu q.code s c f b →
      uebertraegt b = false

theorem movesCall : MovesCallAussage := by
  intro q P ρ p f v hvertrag hok hcode t c s b hs hpos
  have hmem : b ∈ p.code := by
    rw [← hcode]
    exact kopf_mem (gehoertZu_kopf hpos)
  have hmoves : v.moves = none := by
    simp only [pruefeMovesWeg, hvertrag] at hok
    cases hm : v.moves with
    | some m =>
        simp only [hm] at hok
        cases hok
    | none => rfl
  exact pruefeMovesWeg_sound p f v hvertrag hmoves hok hmem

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

/-- With `moves`, the handover is present in the called code: some
    instruction of the code transfers. Whether that step executes in a call
    is a run question the booking level answers; the checker only decides
    the presence. -/
theorem pruefeMovesVorhanden_sound (p : Programm9) (f : Identifier) (v : Vertrag9)
    (hvertrag : vertragVon p f = some v) (hok : pruefeMovesVorhanden p f = true) :
    ∃ b ∈ p.code, uebertraegt b = true := by
  simp only [pruefeMovesVorhanden, hvertrag] at hok
  cases hm : v.moves with
  | none =>
      simp only [hm] at hok
      cases hok
  | some m =>
      simp only [hm] at hok
      exact List.any_eq_true.mp hok

end Gabbro.Core.Annahme.Klausel.Wirkung
