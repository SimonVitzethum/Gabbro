module

public import Core.Katalog.Rows.Form

@[expose] public section

namespace Gabbro.Core.Katalog.Mma

open Gabbro.Core.Katalog

/-- Matrix accelerator families with a documented fixed function. AMD RDNA/CDNA
    and Intel Xe are catalogue rows; NVIDIA is reachable only through a vendor
    component as an environment row, never as a catalogue row. -/
inductive MmaFamilie where
  | rdna
  | cdna
  | xe
  | vendor
  deriving DecidableEq, Repr

def MmaFamilie.dokumentiert : MmaFamilie → Bool
  | .rdna => true
  | .cdna => true
  | .xe => true
  | .vendor => false

/-- One fixed-function catalogue row for matrix formats. Only what the row
    names is guaranteed: the element formats its matrix unit offers. A format
    the row does not name stays free; omission excludes no hardware property.
    Accumulation is in `f32` for every floating-point format and in `i32`
    (two's complement wrap) for every integer format. -/
structure MmaReihe where
  familie : MmaFamilie
  formate : List MmaFormat
  deriving DecidableEq, Repr

/-- Well-formedness of a matrix row: documented family, distinct names and a
    non-empty format list. -/
def MmaReihe.gut (reihe : MmaReihe) : Prop :=
  reihe.familie.dokumentiert = true ∧ reihe.formate.Nodup ∧ reihe.formate ≠ []

/-- What a row grants: the named element formats. -/
def MmaReihe.traegt (reihe : MmaReihe) (format : MmaFormat) : Prop :=
  format ∈ reihe.formate

def MmaReihe.pruefe (reihe : MmaReihe) (format : MmaFormat) : Bool :=
  reihe.formate.contains format

theorem MmaReihe.pruefe_stimmt (reihe : MmaReihe) (format : MmaFormat) :
    reihe.pruefe format = true ↔ reihe.traegt format := by
  simp only [MmaReihe.pruefe, MmaReihe.traegt]
  induction reihe.formate with
  | nil => simp only [List.contains_nil, List.not_mem_nil, Bool.false_eq_true]
  | cons head rest ih =>
    simp only [List.contains_cons, List.mem_cons, Bool.or_eq_true]
    rw [beq_iff_eq, ih]

/-- The AMD RDNA catalogue row. RDNA3 WMMA takes `f16`, `bf16`, `iu8` and
    `iu4` inputs; floating-point accumulates in `f32`, integers in `i32`. -/
def MmaReihe.rdna : MmaReihe :=
  { familie := .rdna, formate := [.f16, .bf16, .i8, .i4] }

/-- The AMD CDNA catalogue row. CDNA3 MFMA takes `f16`, `bf16`, FP8 in both
    OCP variants, `tf32` and `i8`; CDNA4 adds FP4. Accumulators are `f32`
    and `i32`. -/
def MmaReihe.cdna : MmaReihe :=
  { familie := .cdna
    formate := [.f16, .bf16, .f8, .f8e5m2, .tf32, .i8, .f4] }

/-- The Intel Xe catalogue row. XMX takes `f16`, `bf16`, `tf32` and `i8`;
    floating-point accumulates in `f32`, integers in `i32`. -/
def MmaReihe.xe : MmaReihe :=
  { familie := .xe, formate := [.f16, .bf16, .tf32, .i8] }

/-- The NVIDIA path is a vendor component as an environment row: it carries
    every matrix format, and it is never a well-formed catalogue row. -/
def MmaReihe.vendor : MmaReihe :=
  { familie := .vendor
    formate := [.f16, .bf16, .f8, .i8, .tf32, .f8e5m2, .f4, .i4] }

theorem MmaReihe.rdna_gut : MmaReihe.rdna.gut := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [MmaReihe.rdna, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · intro h
    cases h

theorem MmaReihe.cdna_gut : MmaReihe.cdna.gut := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [MmaReihe.cdna, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · intro h
    cases h

theorem MmaReihe.xe_gut : MmaReihe.xe.gut := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [MmaReihe.xe, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      List.nodup_nil, reduceCtorEq, false_or, not_false_eq_true, true_and, and_true]
  · intro h
    cases h

theorem MmaReihe.vendor_verweigert : ¬ MmaReihe.vendor.gut := by
  intro h
  simp only [MmaReihe.gut, MmaReihe.vendor, MmaFamilie.dokumentiert] at h
  rcases h with ⟨hdoc, _⟩
  cases hdoc

end Gabbro.Core.Katalog.Mma
