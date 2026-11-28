module

public import Core.Beobachtung.Unentscheidbar.Beweise
public import Core.Beobachtung.Unentscheidbar.Simulation.Nummer
public import Core.Beobachtung.Unentscheidbar.Simulation.BlockTreue
public import Core.Beobachtung.Unentscheidbar.Simulation.BrueckeRueck

noncomputable section

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation

open Ast.Semantik Uebersetzer
open Nat.Partrec (Code)

def quellnummer (p : List Befehl) : Option Nat :=
  match p.getLast? with
  | some (.literal 0 n) => some n
  | _ => none

/-- Even numbers index compiler output by its source code. All other
    programs retain their structural numbering in the odd numbers. A suffix
    only selects the even number if recompilation yields the entire program. -/
def substratKodiere (p : List Befehl) : Nat :=
  let ordinary := 2 * kodiere p + 1
  match quellnummer p with
  | none => ordinary
  | some n =>
    match Encodable.decode (α := Code) n with
    | none => ordinary
    | some c => if kodiere (programm c) = kodiere p then 2 * n else ordinary

def substratDekodiere (n : Nat) : Option (List Befehl) :=
  if n % 2 = 0 then (Encodable.decode (α := Code) (n / 2)).map programm else dekodiere (n / 2)

theorem substratDekodiere_links (p : List Befehl) : substratDekodiere (substratKodiere p) = some p := by
  have htwo : 0 < (2 : Nat) := Nat.zero_lt_succ 1
  have hodd : substratDekodiere (2 * kodiere p + 1) = some p := by
    have hmod : (2 * kodiere p + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod_right]
    have hne : (2 * kodiere p + 1) % 2 ≠ 0 :=
      fun h => Nat.succ_ne_zero 0 (hmod.symm.trans h)
    have hdiv : (2 * kodiere p + 1) / 2 = kodiere p :=
      (Nat.mul_add_div htwo (kodiere p) 1).trans (Nat.add_zero _)
    rw [substratDekodiere, if_neg hne, hdiv]
    exact dekodiere_links p
  cases htag : quellnummer p with
  | none => simpa only [substratKodiere, htag] using hodd
  | some n =>
    cases hdecode : Encodable.decode (α := Code) n with
    | none => simpa only [substratKodiere, htag, hdecode] using hodd
    | some c =>
      by_cases h : kodiere (programm c) = kodiere p
      · have hnum : substratKodiere p = 2 * n := by
          simp only [substratKodiere, htag, hdecode, if_pos h]
        have heq : programm c = p := by
          have hinj := congrArg dekodiere h
          rw [dekodiere_links, dekodiere_links] at hinj
          exact Option.some.inj hinj
        rw [hnum, substratDekodiere, if_pos (Nat.mul_mod_right 2 n),
          Nat.mul_div_cancel_left n htwo, hdecode]
        exact congrArg some heq
      · simpa only [substratKodiere, htag, hdecode, if_neg h] using hodd

theorem substratKodiere_programm (c : Code) :
    substratKodiere (programm c) = 2 * Encodable.encode c := by
  have hTag : quellnummer (programm c) = some (Encodable.encode c) := by
    unfold quellnummer programm
    rw [List.getLast?_concat]
    rfl
  simp only [substratKodiere, hTag, Encodable.encodek, if_pos rfl, if_true]

theorem komposition_berechenbar : Computable (fun c => substratKodiere (programm c)) :=
  (Primrec.nat_double.to_comp.comp Computable.encode).of_eq
    (fun c => (substratKodiere_programm c).symm)

theorem programm_treu (c : Code) (n a : Nat) :
    Code.eval c n = Part.some a ↔ HaeltMit (programm c) (startVon n) a := by
  let blk := uebersetze c 0 1 2
  let tail : List Befehl := [.literal 0 (Encodable.encode c)]
  obtain ⟨layout, correct⟩ := uebersetze_korrekt c 0 1 2 (by omega) (by omega) (by omega)
  change _ ↔ HaeltMit (abschliessen blk 1 ++ tail) (startVon n) a
  exact ⟨fun h => haeltMitAusBlock blk c 0 1 2 correct n (startVon n) rfl rfl a h tail,
    ausBlockHaeltMit blk tail c 0 1 2 correct layout.localPc layout.relocatable layout.noReturn
      n (startVon n) rfl rfl rfl a⟩

def substrat : SimulationsSubstrat where
  programm := programm
  kodiere := substratKodiere
  dekodiere := substratDekodiere
  startVon := startVon
  komposition_berechenbar := komposition_berechenbar
  dekodiere_links := substratDekodiere_links
  start_offen := start_offen
  treue := programm_treu

theorem substrat_erfuellbar : SubstratAussage := ⟨substrat⟩

theorem halteKernprogramme_unentscheidbar (n : Nat) : ¬ ComputablePred (HaeltProg substrat n) :=
  halteUnentscheidbar substrat n

theorem kernprogramme_rice (Q : List Befehl → Prop)
    (extensional : ∀ p q, GleichVerhalten substrat p q → (Q p ↔ Q q))
    (nontrivial : (∃ c, Q (programm c)) ∧ (∃ c, ¬ Q (programm c))) :
    ¬ ComputablePred (fun i => ∃ p, substratDekodiere i = some p ∧ Q p) :=
  riceUnentscheidbar substrat Q extensional nontrivial

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation
