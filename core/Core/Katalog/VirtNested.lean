module

public import Core.Katalog.VirtUnit

@[expose] public section

namespace Gabbro.Core.Katalog

/-- L1 owns this translation view. Its output addresses belong to L1's guest-physical
    address space and must be translated again using the host's installed entry. -/
structure NestedGuestTable where
  config : VirtConfig
  entries : List (Nat × Seiteneintrag) := []

def NestedGuestTable.lookup (table : NestedGuestTable) (page : Nat) : Option Seiteneintrag :=
  (table.entries.find? fun cell => cell.1 == page).map Prod.snd

def NestedGuestTable.install (table : NestedGuestTable) (page : Nat)
    (entry : Seiteneintrag) : NestedGuestTable :=
  { table with entries := (page, entry) :: table.entries.filter (fun cell => cell.1 != page) }

def NestedGuestTable.entry (table : NestedGuestTable) (outer : VirtEntry) : VirtEntry :=
  { outer with
    config := table.config
    table := table.lookup }

inductive NestedGuestFault where
  | inner (reason : MmuFehler)
  | outer (intermediary : Nat) (reason : MmuFehler)

structure NestedGuestTranslation where
  intermediary : Nat
  innerGeneration : Nat
  physical : Nat
  outerGeneration : Nat

def NestedGuestTable.translate (table : NestedGuestTable) (outer : VirtEntry) (z : ZielDaten)
    (address : Nat) (right : Speicherdienst) : Except NestedGuestFault NestedGuestTranslation :=
  match (table.entry outer).translated z address right with
  | .error reason => .error (.inner reason)
  | .ok (intermediary, innerGeneration) =>
    match outer.translated z intermediary right with
    | .error reason => .error (.outer intermediary reason)
    | .ok (physical, outerGeneration) =>
      .ok ⟨intermediary, innerGeneration, physical, outerGeneration⟩

def NestedGuestTranslationAussage : Prop :=
  ∀ {table : NestedGuestTable} {outer z address right result},
    table.translate outer z address right = .ok result ↔
      (table.entry outer).translated z address right = .ok (result.intermediary, result.innerGeneration) ∧
      outer.translated z result.intermediary right = .ok (result.physical, result.outerGeneration)

theorem nestedGuestTranslation : NestedGuestTranslationAussage := by
  intro table outer z address right result
  unfold NestedGuestTable.translate
  constructor
  · intro translated
    cases inner : (table.entry outer).translated z address right with
    | error reason => rw [inner] at translated; cases translated
    | ok mapped =>
      obtain ⟨intermediary, innerGeneration⟩ := mapped
      rw [inner] at translated
      dsimp only at translated
      cases external : outer.translated z intermediary right with
      | error reason => rw [external] at translated; cases translated
      | ok mapped =>
        obtain ⟨physical, outerGeneration⟩ := mapped
        rw [external] at translated
        cases translated
        constructor
        · first | exact inner | rfl
        · first | exact external | rfl
  · rintro ⟨inner, external⟩
    rw [inner]
    dsimp only
    rw [external]

end Gabbro.Core.Katalog
