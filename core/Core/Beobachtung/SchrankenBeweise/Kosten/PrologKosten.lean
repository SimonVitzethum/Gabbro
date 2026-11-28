module

public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Sequencing fragments adds their instruction costs. -/
theorem fragmentKosten_anhaengen
    (a b : Fragment) :
    fragmentKosten (a.anhaengen b) = fragmentKosten a + fragmentKosten b := by
  let f := fun (acc : Nat) (i : Befehl) => acc + befehlKosten i
  have shift (code : List Befehl) (start base : Nat) :
      code.foldl f (start + base) = start + code.foldl f base := by
    induction code generalizing base with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons, f] at *
      rw [Nat.add_assoc, ih]
  change (a.code ++ b.code).foldl f 0 = a.code.foldl f 0 + b.code.foldl f 0
  rw [List.foldl_append]
  simpa only [Nat.add_zero] using shift b.code (a.code.foldl f 0) 0

theorem fragmentKosten_einzel (b : Befehl) :
    fragmentKosten (.einzel b) = befehlKosten b := by
  exact Nat.zero_add _

/-- The prologue charges the expression and the final check. -/
theorem measurePrologue_kosten
    (m : Measure scope) :
    fragmentKosten (measurePrologue (some m)) =
      fragmentKosten (expr 0 m.expression) + Wirkungsklasse.lokal.kostenZeile.kosten := by
  simp only [measurePrologue, fragmentKosten_anhaengen, fragmentKosten_einzel, befehlKosten, Befehl.klasse]

/-- The charged prologue is the prefix of the elaborated function code. -/
theorem functionCode_prologKosten
    (result : Option WrittenType) (mass : Option (Measure scope))
    (body : BracedBlock (writtenResult result) scope) :
    fragmentKosten (functionCode result mass body) =
      (FunktionsKern.mk ⟨scope, writtenResult result, body⟩ mass).prologKosten +
        fragmentKosten (bracedBlock body) + Wirkungsklasse.lokal.kostenZeile.kosten := by
  change fragmentKosten (((measurePrologue mass).anhaengen (bracedBlock body)).anhaengen
    (.einzel .rueckVoid)) = _
  simp only [fragmentKosten_anhaengen, fragmentKosten_einzel,
    FunktionsKern.prologKosten, befehlKosten, Befehl.klasse]

/-- The measured entry with an empty body has a two-instruction prologue.
    Its static estimate is seven, so a ceiling of five is refused. -/
theorem prologKosten_erfuellbar :
    ∃ u : Ast.Unit, schaetzeEinheit Wirkungsklasse.kostenZeile [] u = some 7 ∧
      pruefeSchrankenEndlich
        ⟨u, { Schrankendeklaration.leer with kosten := some 5 }⟩
        [] Wirkungsklasse.kostenZeile = false := by
  let measure : Measure [] := ⟨6, 6, Expr.lit 6, by omega⟩
  let entry := Decl.function mainName mainName_direct [] none
    (by intro t mem; cases mem) (some measure) (BracedBlock.braces Block.done)
    List.nodup_nil (by intro h; cases h) none
  exact ⟨⟨[], UnitBody.step entry UnitBody.done⟩, rfl, rfl⟩

end Gabbro.Core.Beobachtung
