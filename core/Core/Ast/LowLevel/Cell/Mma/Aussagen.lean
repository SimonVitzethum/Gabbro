module

public import Core.Ast.LowLevel.Cell.Mma.Werte
public import Core.Katalog.Rows.Mma.Zeilen

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog.Mma Katalog

/-- A matrix kernel: the launched element format, its tile dimensions, the
    value slots it reads and writes, and the selected catalogue row. The
    `else` channel runs when the row does not carry the format. -/
structure MmaKernel where
  format : MmaFormat
  m : Nat
  n : Nat
  k : Nat
  a : Identifier
  b : Identifier
  c : Identifier
  out : Identifier
  otherwise : Identifier
  reihe : MmaReihe

def MmaKernel.baum (kern : MmaKernel) : CellTree .mma :=
  .mma kern.m kern.n kern.k kern.format kern.a kern.b kern.c kern.out kern.otherwise

def MmaKernel.angenommen (kern : MmaKernel) : Prop :=
  kern.reihe.traegt kern.format

/-- The format fragment of the checker: a kernel runs exactly when the
    selected row carries its format; otherwise the `else` channel runs. -/
def mmaEntscheidung (reihe : MmaReihe) (format : MmaFormat) : Bool :=
  reihe.pruefe format

/-- The result contract of one matrix format: every run of an accepted kernel
    writes the exact sum of the loaded products, converted once by the
    accumulator rule of the format; NaN propagates and infinities saturate to
    the largest finite magnitude with the sign kept. -/
def MmaErgebnisFuer (f : MmaFormat) : Prop :=
  (∀ (kern : MmaKernel), kern.format = f → kern.angenommen →
    ∀ (A B C : List (List Rat)) (s : CellState),
      cellValue s kern.a = some (.tile A) →
      cellValue s kern.b = some (.tile B) →
      cellValue s kern.c = some (.tile C) →
      cellFormatEvaluate kern.baum s =
        some (.tile (mmaFormatSpecTile f kern.m kern.n kern.k A B C))) ∧
  rundeW f .nan = .nan ∧
  rundeW f .posInf = .endlich (kennMax f) ∧
  rundeW f .negInf = .endlich (-(kennMax f)) ∧
  ∀ x, rundeW f (.endlich x) = .endlich (rundeFin f x)

def MmaF16ErgebnisAussage : Prop := MmaErgebnisFuer .f16

def MmaBf16ErgebnisAussage : Prop := MmaErgebnisFuer .bf16

def MmaF8ErgebnisAussage : Prop := MmaErgebnisFuer .f8

def MmaI8ErgebnisAussage : Prop := MmaErgebnisFuer .i8

def MmaTf32ErgebnisAussage : Prop := MmaErgebnisFuer .tf32

def MmaF8e5m2ErgebnisAussage : Prop := MmaErgebnisFuer .f8e5m2

def MmaF4ErgebnisAussage : Prop := MmaErgebnisFuer .f4

def MmaI4ErgebnisAussage : Prop := MmaErgebnisFuer .i4

/-- The refusal contract of one matrix format: a kernel whose row does not
    carry the format is refused, and the `else` channel runs. -/
def MmaAbgelehntFuer (f : MmaFormat) : Prop :=
  ∀ (kern : MmaKernel), kern.format = f → ¬ kern.reihe.traegt f →
    mmaEntscheidung kern.reihe f = false

def MmaF16AbgelehntAussage : Prop := MmaAbgelehntFuer .f16

def MmaBf16AbgelehntAussage : Prop := MmaAbgelehntFuer .bf16

def MmaF8AbgelehntAussage : Prop := MmaAbgelehntFuer .f8

def MmaI8AbgelehntAussage : Prop := MmaAbgelehntFuer .i8

def MmaTf32AbgelehntAussage : Prop := MmaAbgelehntFuer .tf32

def MmaF8e5m2AbgelehntAussage : Prop := MmaAbgelehntFuer .f8e5m2

def MmaF4AbgelehntAussage : Prop := MmaAbgelehntFuer .f4

def MmaI4AbgelehntAussage : Prop := MmaAbgelehntFuer .i4

/-- The satisfiability of one matrix format: a kernel with the format, a
    carrying row and a successful run. -/
def MmaErfuellbarFuer (f : MmaFormat) : Prop :=
  ∃ (kern : MmaKernel) (s : CellState),
    kern.format = f ∧ kern.angenommen ∧
    (cellFormatEvaluate kern.baum s).isSome = true

def MmaF16ErfuellbarAussage : Prop := MmaErfuellbarFuer .f16

def MmaBf16ErfuellbarAussage : Prop := MmaErfuellbarFuer .bf16

def MmaF8ErfuellbarAussage : Prop := MmaErfuellbarFuer .f8

def MmaI8ErfuellbarAussage : Prop := MmaErfuellbarFuer .i8

def MmaTf32ErfuellbarAussage : Prop := MmaErfuellbarFuer .tf32

def MmaF8e5m2ErfuellbarAussage : Prop := MmaErfuellbarFuer .f8e5m2

def MmaF4ErfuellbarAussage : Prop := MmaErfuellbarFuer .f4

def MmaI4ErfuellbarAussage : Prop := MmaErfuellbarFuer .i4

end Gabbro.Core.Ast.LowLevel
