module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.ProfilEigenschaften
public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Static targets of an instruction that moves the instruction pointer forward.
    Both outcomes of a conditional jump are included. -/
def vorwaertsZiele (b : Befehl) (pc : Nat) : List Nat :=
  match b with
  | .springe distance => [pc + distance]
  | .springeWenn _ _ distance => [pc + 1, pc + distance]
  | .definiere _ _ _ _ skip _ _ _ => [pc + skip]
  | .waehleVariante _ _ _ _ branches => branches.map (fun branch => pc + branch.1)
  | _ => []

/-- A profile segment supplies one row per instruction, every row stays under
    the tail plus its estimated cost, and forward edges either spend enough
    inside the segment or reserve the exit tick. -/
def ProfilGueltig (code : List Befehl) (rows : List KostenRestZeile) (pcStart : Nat)
    (tail : KostenRestZeile) (cost : Nat) (counts : Nat → Option Nat) : Prop :=
  rows.length = code.length ∧
  ProfilObergrenze rows tail cost counts ∧
  (∀ (offset : Nat) (b : Befehl) (target : Nat),
    offset < rows.length → code[offset]? = some b →
    target ∈ vorwaertsZiele b (pcStart + offset) →
    pcStart + offset < target →
    ((target < pcStart + rows.length →
      ((rows[target - pcStart]?).map (fun row => row.wert counts)).getD 0 + 1 ≤
        ((rows[offset]?).map (fun row => row.wert counts)).getD 0) ∧
     (pcStart + rows.length ≤ target →
      tail.wert counts + 1 ≤ ((rows[offset]?).map (fun row => row.wert counts)).getD 0)))

end Gabbro.Core.Beobachtung
