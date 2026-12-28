module

public import Core.Lang.M0a.Proofs.NonVacuous.Reach.Slow
public import Core.Lang.M0a.Proofs.NonVacuous.Single.Overlaid
import all Core.Lang.M0a.Code
import all Core.Lang.M0a.Header
import all Core.Lang.M0a.Instr
import all Core.Lang.M0a.Lower

/-!
  Two texts with one header: an accepted one, and a refused one that reads a register nobody wrote. `Twin.Text`
  compares what they do.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Goal

/-- An accepted text whose only send is one its runs do not reach. -/
def Prog.twin : Prog :=
  ⟨[(['d'], 0)], [['p']], [⟨['c'], false, ['p']⟩], ['m'], ['d'],
    .letNum ['n'] false (some .u64) (.lit 0) <|
    .ite ⟨⟨.eq, .var ['n'], .lit 1⟩, []⟩ (.send ['c'] (.var ['n']) .done) .done, []⟩

theorem Prog.twin_ok : twin.Lone := ⟨Prog.ok_of rfl (Nat.le_of_ble_eq_true rfl), rfl⟩

/-- Its header. -/
def unsetHead : List DeclLine := Prog.twin.headLines.map HLine.toDecl

/-- The refused text: it reads register `0` before it writes it, and where that holds `1` a clause fails. -/
def unsetText : List Stmt :=
  [.const (.num 5) 0, .arith .lor (.num 6) (.num 0) (.num 0), .const (.num 7) 1,
    .arith .eq (.num 1) (.num 6) (.num 7), .branch (.num 1) 29, .jump 33, .assert (.num 3), .jump 33, .jump 33,
    .jump 33, .stop]

theorem twin_pin : Pin unsetHead unsetText := pin_of rfl

theorem twin_lines : Readable unsetHead unsetText := readable_of twin_pin.ok

theorem twin_declared : declLines Prog.twin.text = unsetHead := by
  rw [Prog.text, Prog.headLines_eq, declLines_core, ← Prog.headLines_eq]
  rfl

end Gabbro.Core.Lang.M0a
