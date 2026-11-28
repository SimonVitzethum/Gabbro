module

public import Core.Beobachtung.Unentscheidbar.Simulation.Bruecke
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.PrecBlock
public import Core.Beobachtung.Unentscheidbar.Simulation.Uebersetzer.Schleife.RfindBlock

@[expose] public section

namespace Gabbro.Core.Beobachtung.Unentscheidbar.Simulation

open Ast.Semantik Uebersetzer

/-- Translate a code into a relocatable block. The caller reserves the slots below
    `frei`; each constructor reserves its own working slots before placing its sub-blocks. -/
def uebersetze : Nat.Partrec.Code → Nat → Nat → Nat → List Befehl
  | .zero, ein, aus, frei => zeroBlk ein aus frei
  | .succ, ein, aus, frei => succBlk ein aus frei
  | .left, ein, aus, frei => leftBlk ein aus frei
  | .right, ein, aus, frei => rightBlk ein aus frei
  | .pair f g, ein, aus, frei =>
      (uebersetze f ein frei (frei + 2) ++ uebersetze g ein (frei + 1) (frei + 2)) ++
        paarBerechnung frei (frei + 1) aus (frei + 2)
  | .comp f g, ein, aus, frei =>
      uebersetze g ein frei (frei + 1) ++ uebersetze f frei aus (frei + 1)
  | .prec f g, ein, aus, frei =>
      precBlk (uebersetze f (frei + 0) aus (frei + 21))
        (uebersetze g (frei + 5) aus (frei + 20)) ein aus frei (frei + 2) (frei + 21)
  | .rfind' f, ein, aus, frei =>
      rfindBlk (uebersetze f (frei + 4) (frei + 6) (frei + 10)) ein aus frei (frei + 2)

/-- Read slot zero, return slot one, and record the source code in the unreachable
    suffix after the return. The suffix supplies an index for the program numbering. -/
def programm (c : Nat.Partrec.Code) : List Befehl :=
  abschliessen (uebersetze c 0 1 2) 1 ++ [.literal 0 (Encodable.encode c)]

end Gabbro.Core.Beobachtung.Unentscheidbar.Simulation
