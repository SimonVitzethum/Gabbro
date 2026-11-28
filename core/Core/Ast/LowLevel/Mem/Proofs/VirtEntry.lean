module

public import Core.Ast.LowLevel.Mem.Proofs.Tabelle.Deckung
public import Core.Ast.LowLevel.Mem.Execution
public import Core.Katalog.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Entry installs exactly the table found in the acting frame and saves that frame's
    continuation. A stale slot, a host table or unfinished invalidation cannot bind. -/
def StageTwoBindingAussage : Prop :=
  ∀ z s c core slot config entry,
    bindVirtEntry z s c core slot config = some entry ↔
      ∃ space, (s.lokal c).spaces[slot]? = some space ∧ stageTwoReady z s c core slot space ∧
        entry = ⟨core, config, space.tabellen, space.abbildung, (s.lokal c).pc + 1⟩

theorem stageTwoBinding : StageTwoBindingAussage := by
  intro z s c core slot config entry
  constructor
  · intro bind
    unfold bindVirtEntry at bind
    cases found : (s.lokal c).spaces[slot]? with
    | none => rw [found] at bind; cases bind
    | some space =>
      rw [found, Option.bind_eq_bind, Option.bind_some] at bind
      split at bind
      · rename_i ready
        exact ⟨space, rfl, ready, (Option.some.inj bind).symm⟩
      · cases bind
  · rintro ⟨space, found, ready, rfl⟩
    simp only [bindVirtEntry, found, Option.bind_eq_bind, Option.bind_some, if_pos ready]

/-- Hardware translations are justified by a right of the live stage-two table, with the
    translated byte still reserved. Every modeled exit targets the acting frame's continuation. -/
def StageTwoIsolationAussage : Prop :=
  ∀ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) s c core slot config,
    VirtUnitAussage k h u →
    (∀ addr right phys gen,
      BoundVirtStep h u s c core slot config (.memory addr right) (.translated phys gen) →
      ∃ space cell, (s.lokal c).spaces[slot]? = some space ∧
        space.guestPhysical = true ∧ space.abbildung (addr / h.ziel.seitengranule) = some cell ∧
        right ∈ cell.rights ∧ phys = cell.frame * h.ziel.seitengranule + addr % h.ziel.seitengranule ∧
        gen = cell.generation ∧ (s.lokal c).unreserved h.ziel.seitengranule ⟨phys, phys + 1⟩ = false) ∧
    (∀ request resume reason,
      BoundVirtStep h u s c core slot config request (.exit resume reason) →
      resume = (s.lokal c).pc + 1) ∧
    (∀ access outcome, BoundVirtStep h u s c core slot config (.host access) outcome →
      outcome = .exit ((s.lokal c).pc + 1) (.mandatory access))

theorem stageTwoIsolation : StageTwoIsolationAussage := by
  intro k h u s c core slot config row
  refine ⟨?_, ?_, ?_⟩
  · rintro addr right phys gen ⟨entry, bind, step⟩
    obtain ⟨space, found, ready, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bind
    have exactStep := ((row _ _ _).mp step).2.2.2
    obtain ⟨cell, hit, rights, physical, generation, _, _⟩ :=
      VirtEntry.translated_source (VirtEntry.memory_translated exactStep.symm)
    have positive : 0 < h.ziel.seitengranule := Nat.two_pow_pos _
    have reserved := Adressraum.eintrag_reserviert found hit physical (Nat.mod_lt addr positive)
    exact ⟨space, cell, found, ready.2.1, hit, rights, physical, generation, reserved⟩
  · rintro request resume reason ⟨entry, bind, step⟩
    obtain ⟨_, _, _, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bind
    exact VirtEntry.exit_resume (((row _ _ _).mp step).2.2.2).symm
  · rintro access outcome ⟨entry, bind, step⟩
    obtain ⟨_, _, _, rfl⟩ := (stageTwoBinding _ _ _ _ _ _ _).mp bind
    exact ((row _ _ _).mp step).2.2.2

/-- The premises hold jointly after a reachable allocation and mapping. The same entry
    translates a granted read, faults on a denied write and traps mandatory host access. -/
def StageTwoEntryErfuellbarAussage : Prop :=
  ∃ (k : Katalog) (h : Katalog.Umgebung) (u : VirtUnit) code start s config,
    Hardware k h ∧ VirtUnitAussage k h u ∧
    (memProgram k code).system.IErreichbar (I.start (memProgram k code) start).2 s ∧
    BoundVirtStep h u s entryContext 0 0 config (.memory 0 .read) (.translated 4096 0) ∧
    BoundVirtStep h u s entryContext 0 0 config (.memory 0 .write) (.exit 3 (.memoryFault 0 .write .rights)) ∧
    BoundVirtStep h u s entryContext 0 0 config (.host .translationControl)
      (.exit 3 (.mandatory .translationControl))

theorem stageTwoEntry_erfuellbar : StageTwoEntryErfuellbarAussage := by
  let k := Plattform.x86_64.katalog
  let h := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let start : AussenStart := ⟨0, (fun _ => some 0), [⟨0, 4096⟩, ⟨4096, 8192⟩],
    (fun _ => none), AussenSicht.leer⟩
  let create := MemInstruction.newGuestSpace 0
  let map := MemInstruction.mapSpace 0 0 1 [.read]
  let code := [create, map]
  let E := memProgram k code
  let s0 := (I.start E start).2
  have allocates : (create.evaluate h.ziel s0 entryContext).isSome = true := by rfl
  let f1 := (create.evaluate h.ziel s0 entryContext).get allocates
  let s1 := f1.advance entryContext s0
  have maps : (map.evaluate h.ziel s1 entryContext).isSome = true := by
    simp only [s1, MemFrame.advance, Function.update_self]
    rfl
  let f2 := (map.evaluate h.ziel s1 entryContext).get maps
  let s2 := f2.advance entryContext s1
  have reach : E.system.IErreichbar s0 s2 := by
    have head0 : E.system.kopf s0 entryContext = some create := by rfl
    have head1 : E.system.kopf s1 entryContext = some map := by
      simp only [E, memProgram, memHead, s1, MemFrame.advance, Function.update_self]
      rfl
    exact System.IErreichbar.schritt entryContext () [map.schrittPlan s1 entryContext]
      (System.IErreichbar.schritt entryContext () [create.schrittPlan s0 entryContext] .start
        ⟨create, head0, ⟨f1, Option.eq_some_iff_get_eq.mpr ⟨allocates, rfl⟩, rfl, rfl⟩⟩)
      ⟨map, head1, ⟨f2, Option.eq_some_iff_get_eq.mpr ⟨maps, rfl⟩, rfl, rfl⟩⟩
  let config : VirtConfig := ⟨16, []⟩
  let supports := fun (core : Nat) (_ : VirtConfig) => core == 0
  let u : VirtUnit := ⟨supports, fun entry request result =>
    k.enthaelt .virtUnit ∧ entry.core < h.kernzahl ∧ supports entry.core entry.config = true ∧
      result = entry.perform h.ziel request⟩
  have row : VirtUnitAussage k h u := fun _ _ _ => Iff.rfl
  have selected : k.enthaelt .virtUnit := by decide
  have bound : (bindVirtEntry h.ziel s2 entryContext 0 0 config).isSome = true := by
    simp only [bindVirtEntry, s2, MemFrame.advance, Function.update_self]
    rfl
  let entry := (bindVirtEntry h.ziel s2 entryContext 0 0 config).get bound
  have bind : bindVirtEntry h.ziel s2 entryContext 0 0 config = some entry :=
    Option.eq_some_iff_get_eq.mpr ⟨bound, rfl⟩
  have hardware : Hardware k h :=
    Katalog.Umgebung.referenz_hardware _ _ _ (Plattform.katalog_wohlgeformt .x86_64) (by decide)
  refine ⟨k, h, u, code, start, s2, config, hardware, row, reach, ?_, ?_, ?_⟩
  all_goals exact ⟨entry, bind, selected, by decide, rfl, rfl⟩

end Gabbro.Core.Ast.LowLevel
