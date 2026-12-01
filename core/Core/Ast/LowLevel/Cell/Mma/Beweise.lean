module

public import Core.Ast.LowLevel.Cell.Mma.Aussagen

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Gabbro.Core.Katalog.Mma Katalog

theorem mmaErgebnisFuer_beweis (f : MmaFormat) : MmaErgebnisFuer f := by
  refine ⟨?_, rundeW_nan f, rundeW_posInf f, rundeW_negInf f, fun x => rundeW_endlich f x⟩
  intro kern hfmt hang A B C s ha hb hc
  calc cellFormatEvaluate kern.baum s
      = cellFormatSpec kern.baum s := cellFormatEvaluate_eq_spec _ _
    _ = some (.tile (mmaFormatSpecTile f kern.m kern.n kern.k A B C)) := by
        simp only [cellFormatSpec, cellEvalWith, baumFormat, MmaKernel.baum,
          ha, hb, hc, hfmt]

theorem mmaF16Ergebnis : MmaF16ErgebnisAussage := mmaErgebnisFuer_beweis .f16

theorem mmaBf16Ergebnis : MmaBf16ErgebnisAussage := mmaErgebnisFuer_beweis .bf16

theorem mmaF8Ergebnis : MmaF8ErgebnisAussage := mmaErgebnisFuer_beweis .f8

theorem mmaI8Ergebnis : MmaI8ErgebnisAussage := mmaErgebnisFuer_beweis .i8

theorem mmaTf32Ergebnis : MmaTf32ErgebnisAussage := mmaErgebnisFuer_beweis .tf32

theorem mmaF8e5m2Ergebnis : MmaF8e5m2ErgebnisAussage := mmaErgebnisFuer_beweis .f8e5m2

theorem mmaF4Ergebnis : MmaF4ErgebnisAussage := mmaErgebnisFuer_beweis .f4

theorem mmaI4Ergebnis : MmaI4ErgebnisAussage := mmaErgebnisFuer_beweis .i4

theorem mmaAbgelehntFuer_beweis (f : MmaFormat) : MmaAbgelehntFuer f := by
  intro kern hfmt htraegt
  simp only [mmaEntscheidung]
  cases h : kern.reihe.pruefe f with
  | true =>
    rw [MmaReihe.pruefe_stimmt] at h
    exact absurd h htraegt
  | false => rfl

theorem mmaF16Abgelehnt : MmaF16AbgelehntAussage := mmaAbgelehntFuer_beweis .f16

theorem mmaBf16Abgelehnt : MmaBf16AbgelehntAussage := mmaAbgelehntFuer_beweis .bf16

theorem mmaF8Abgelehnt : MmaF8AbgelehntAussage := mmaAbgelehntFuer_beweis .f8

theorem mmaI8Abgelehnt : MmaI8AbgelehntAussage := mmaAbgelehntFuer_beweis .i8

theorem mmaTf32Abgelehnt : MmaTf32AbgelehntAussage := mmaAbgelehntFuer_beweis .tf32

theorem mmaF8e5m2Abgelehnt : MmaF8e5m2AbgelehntAussage := mmaAbgelehntFuer_beweis .f8e5m2

theorem mmaF4Abgelehnt : MmaF4AbgelehntAussage := mmaAbgelehntFuer_beweis .f4

theorem mmaI4Abgelehnt : MmaI4AbgelehntAussage := mmaAbgelehntFuer_beweis .i4

private def mmaStart (c : Char) (h : isNameStart c) : Identifier :=
  ⟨[c], ⟨c, [], rfl, h, by intro a ha; cases ha⟩⟩

private def mmaLowerStart (c : Char) (lo : 'a' ≤ c) (hi : c ≤ 'z') : isNameStart c := by
  unfold isNameStart isLetter
  left
  left
  exact ⟨lo, hi⟩

private def mmaA : Identifier := mmaStart 'a' (mmaLowerStart 'a' (by decide) (by decide))
private def mmaB : Identifier := mmaStart 'b' (mmaLowerStart 'b' (by decide) (by decide))
private def mmaC : Identifier := mmaStart 'c' (mmaLowerStart 'c' (by decide) (by decide))

private theorem mmaA_beq_A : (mmaA.val == mmaA.val) = true := by rfl
private theorem mmaB_beq_B : (mmaB.val == mmaB.val) = true := by rfl
private theorem mmaC_beq_C : (mmaC.val == mmaC.val) = true := by rfl
private theorem mmaA_beq_B : (mmaA.val == mmaB.val) = false := by rfl
private theorem mmaA_beq_C : (mmaA.val == mmaC.val) = false := by rfl
private theorem mmaB_beq_A : (mmaB.val == mmaA.val) = false := by rfl
private theorem mmaB_beq_C : (mmaB.val == mmaC.val) = false := by rfl
private theorem mmaC_beq_A : (mmaC.val == mmaA.val) = false := by rfl
private theorem mmaC_beq_B : (mmaC.val == mmaB.val) = false := by rfl

private def mmaWitnessState : CellState where
  values := [(mmaA, .tile [[1]]), (mmaB, .tile [[1]]), (mmaC, .tile [[0]])]
  bytes := []
  handles := [mmaA, mmaB, mmaC]

private theorem mmaWitness_lauf (kern : MmaKernel)
    (ha : kern.a = mmaA) (hb : kern.b = mmaB) (hc : kern.c = mmaC) :
    (cellFormatEvaluate kern.baum mmaWitnessState).isSome = true := by
  simp only [MmaKernel.baum, ha, hb, hc, cellFormatEvaluate, cellEvalWith,
    baumFormat, cellValue, cellHandleValid, mmaWitnessState,
    List.any_cons, List.any_nil, List.find?_cons, List.find?_nil, Option.map_some,
    if_true, if_false, Bool.true_and, Bool.and_true, Option.isSome_some,
    Bool.true_or, Bool.false_or, Bool.or_true, Bool.or_false,
    mmaA_beq_A, mmaB_beq_B, mmaC_beq_C,
    mmaA_beq_B, mmaA_beq_C, mmaB_beq_A, mmaB_beq_C, mmaC_beq_A, mmaC_beq_B]

theorem mmaF16Erfuellbar : MmaF16ErfuellbarAussage :=
  ⟨⟨.f16, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.rdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.rdna .f16).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaBf16Erfuellbar : MmaBf16ErfuellbarAussage :=
  ⟨⟨.bf16, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.rdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.rdna .bf16).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaF8Erfuellbar : MmaF8ErfuellbarAussage :=
  ⟨⟨.f8, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.cdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.cdna .f8).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaI8Erfuellbar : MmaI8ErfuellbarAussage :=
  ⟨⟨.i8, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.rdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.rdna .i8).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaTf32Erfuellbar : MmaTf32ErfuellbarAussage :=
  ⟨⟨.tf32, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.cdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.cdna .tf32).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaF8e5m2Erfuellbar : MmaF8e5m2ErfuellbarAussage :=
  ⟨⟨.f8e5m2, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.cdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.cdna .f8e5m2).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaF4Erfuellbar : MmaF4ErfuellbarAussage :=
  ⟨⟨.f4, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.cdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.cdna .f4).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

theorem mmaI4Erfuellbar : MmaI4ErfuellbarAussage :=
  ⟨⟨.i4, 1, 1, 1, mmaA, mmaB, mmaC, mmaA, mmaB, MmaReihe.rdna⟩,
    mmaWitnessState, rfl, (MmaReihe.pruefe_stimmt MmaReihe.rdna .i4).mp rfl,
    mmaWitness_lauf _ rfl rfl rfl⟩

/-- A single-format row over a documented family is well formed. -/
private theorem einFormat_gut (fam : MmaFamilie) (hdoc : fam.dokumentiert = true)
    (x : MmaFormat) : ({ familie := fam, formate := [x] } : MmaReihe).gut := by
  refine ⟨hdoc, ?_, ?_⟩
  · simp only [List.nodup_cons, List.nodup_nil, List.not_mem_nil,
      not_false_eq_true, and_true]
  · intro h
    cases h

private theorem nichtGetragen {reihe : MmaReihe} {f : MmaFormat}
    (h : reihe.pruefe f = false) : ¬ reihe.traegt f := by
  intro ht
  have hT := (MmaReihe.pruefe_stimmt _ _).mpr ht
  rw [hT] at h
  exact Bool.noConfusion h

/-- Every format is refused by a well-formed row: the counter-row carries
    another format. Omission excludes no hardware property. -/
theorem mmaF16GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .f16 :=
  ⟨⟨.rdna, [.bf16]⟩, einFormat_gut .rdna rfl _,
    nichtGetragen rfl⟩

theorem mmaBf16GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .bf16 :=
  ⟨⟨.rdna, [.f16]⟩, einFormat_gut .rdna rfl _,
    nichtGetragen rfl⟩

theorem mmaF8GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .f8 :=
  ⟨MmaReihe.rdna, MmaReihe.rdna_gut,
    nichtGetragen rfl⟩

theorem mmaI8GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .i8 :=
  ⟨⟨.rdna, [.f16]⟩, einFormat_gut .rdna rfl _,
    nichtGetragen rfl⟩

theorem mmaTf32GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .tf32 :=
  ⟨MmaReihe.rdna, MmaReihe.rdna_gut,
    nichtGetragen rfl⟩

theorem mmaF8e5m2GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .f8e5m2 :=
  ⟨MmaReihe.rdna, MmaReihe.rdna_gut,
    nichtGetragen rfl⟩

theorem mmaF4GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .f4 :=
  ⟨MmaReihe.xe, MmaReihe.xe_gut,
    nichtGetragen rfl⟩

theorem mmaI4GegenZeile : ∃ reihe : MmaReihe, reihe.gut ∧ ¬ reihe.traegt .i4 :=
  ⟨MmaReihe.cdna, MmaReihe.cdna_gut,
    nichtGetragen rfl⟩

/-- Encoding anchors: the checked bit patterns of every format. -/
private theorem diag_cast : ((127 : Nat) : Rat) = (127 : Rat) := by decide

private theorem diag_npow : (2 : Rat) ^ (5 : Nat) = 32 := by decide

private theorem diag_zpow : (2 : Rat) ^ ((15 : Int) - 15) = 1 := by decide

private theorem diag_mul : (1 + 1023 / 1024 : Rat) * 32768 = 65504 := by decide

private theorem diag_mul_omega : (2047 / 1024 : Rat) * 32768 = 65504 := by omega

private theorem diag_trivial : (1 / 512 : Rat) = 1 / 512 := by decide

theorem mmaF16_kodiert_eins : dekodiere .f16 0x3C00 = .endlich 1 := by decide

theorem mmaF16_kodiert_null : dekodiere .f16 0x0000 = .endlich 0 := by decide

theorem mmaF16_kodiert_max : dekodiere .f16 0x7BFF = .endlich 65504 := by decide

theorem mmaF16_kodiert_nan : dekodiere .f16 0x7E00 = .nan := by decide

theorem mmaF16_kodiert_inf : dekodiere .f16 0x7C00 = .posInf := by decide

theorem mmaBf16_kodiert_eins : dekodiere .bf16 0x3F80 = .endlich 1 := by decide

theorem mmaBf16_kodiert_inf : dekodiere .bf16 0x7F80 = .posInf := by decide

theorem mmaBf16_kodiert_nan : dekodiere .bf16 0x7FC0 = .nan := by decide

theorem mmaF8_kodiert_eins : dekodiere .f8 0x38 = .endlich 1 := by decide

theorem mmaF8_kodiert_max : dekodiere .f8 0x7E = .endlich 448 := by decide

theorem mmaF8_kodiert_nan : dekodiere .f8 0x7F = .nan := by decide

theorem mmaF8_kodiert_minSubnormal : dekodiere .f8 0x01 = .endlich (1 / 512) := by decide

theorem mmaI8_kodiert_max : dekodiere .i8 127 = .endlich 127 := by decide

theorem mmaI8_kodiert_min : dekodiere .i8 128 = .endlich (-128) := by decide

theorem mmaI8_kodiert_minusEins : dekodiere .i8 255 = .endlich (-1) := by decide

theorem mmaTf32_kodiert_eins : dekodiere .tf32 0x1FC00 = .endlich 1 := by decide

theorem mmaF8e5m2_kodiert_eins : dekodiere .f8e5m2 0x3C = .endlich 1 := by decide

theorem mmaF8e5m2_kodiert_max : dekodiere .f8e5m2 0x7B = .endlich 57344 := by decide

theorem mmaF8e5m2_kodiert_inf : dekodiere .f8e5m2 0x7C = .posInf := by decide

theorem mmaF8e5m2_kodiert_nan : dekodiere .f8e5m2 0x7D = .nan := by decide

theorem mmaF4_kodiert_eins : dekodiere .f4 0x2 = .endlich 1 := by decide

theorem mmaF4_kodiert_max : dekodiere .f4 0x7 = .endlich 6 := by decide

theorem mmaF4_kodiert_halb : dekodiere .f4 0x1 = .endlich (1 / 2) := by decide

theorem mmaF4_kodiert_null : dekodiere .f4 0x0 = .endlich 0 := by decide

theorem mmaI4_kodiert_max : dekodiere .i4 7 = .endlich 7 := by decide

theorem mmaI4_kodiert_min : dekodiere .i4 8 = .endlich (-8) := by decide

theorem mmaI4_kodiert_minusEins : dekodiere .i4 15 = .endlich (-1) := by decide

/-- Rounding anchors: identity on zero and one, ties to even, saturation. -/
theorem mmaF16_rundet_eins : rundeFin .f16 1 = 1 := by decide

theorem mmaF16_rundet_null : rundeFin .f16 0 = 0 := by decide

theorem mmaF16_saettigt : rundeFin .f16 (kennMax .f16 + 1) = kennMax .f16 := by decide

theorem mmaBf16_rundet_eins : rundeFin .bf16 1 = 1 := by decide

theorem mmaBf16_rundet_null : rundeFin .bf16 0 = 0 := by decide

theorem mmaBf16_saettigt : rundeFin .bf16 (kennMax .bf16 + 1) = kennMax .bf16 := by decide

theorem mmaF8_rundet_eins : rundeFin .f8 1 = 1 := by decide

theorem mmaF8_rundet_null : rundeFin .f8 0 = 0 := by decide

theorem mmaF8_saettigt : rundeFin .f8 (kennMax .f8 + 1) = kennMax .f8 := by decide

theorem mmaI8_rundet_eins : rundeFin .i8 1 = 1 := by decide

theorem mmaI8_rundet_null : rundeFin .i8 0 = 0 := by decide

theorem mmaI8_saettigt : rundeFin .i8 (kennMax .i8 + 1) = kennMax .i8 := by decide

theorem mmaI8_rundet_halb_gerade : rundeFin .i8 (5 / 2) = 2 := by decide

theorem mmaI8_rundet_halb_negativ : rundeFin .i8 (-5 / 2) = -2 := by decide

theorem mmaTf32_rundet_eins : rundeFin .tf32 1 = 1 := by decide

theorem mmaTf32_rundet_null : rundeFin .tf32 0 = 0 := by decide

theorem mmaTf32_saettigt : rundeFin .tf32 (kennMax .tf32 + 1) = kennMax .tf32 := by decide

theorem mmaF8e5m2_rundet_eins : rundeFin .f8e5m2 1 = 1 := by decide

theorem mmaF8e5m2_rundet_null : rundeFin .f8e5m2 0 = 0 := by decide

theorem mmaF8e5m2_saettigt : rundeFin .f8e5m2 (kennMax .f8e5m2 + 1) = kennMax .f8e5m2 := by decide

theorem mmaF4_rundet_eins : rundeFin .f4 1 = 1 := by decide

theorem mmaF4_rundet_null : rundeFin .f4 0 = 0 := by decide

theorem mmaF4_rundet_halb_gerade : rundeFin .f4 (3 / 4) = 1 := by decide

theorem mmaF4_saettigt : rundeFin .f4 (kennMax .f4 + 1) = kennMax .f4 := by decide

theorem mmaI4_rundet_eins : rundeFin .i4 1 = 1 := by decide

theorem mmaI4_rundet_null : rundeFin .i4 0 = 0 := by decide

theorem mmaI4_saettigt : rundeFin .i4 (kennMax .i4 + 1) = kennMax .i4 := by decide

/-- Accumulator anchors: the floating-point formats accumulate in `f32`,
    the integer formats wrap into `i32`. -/
theorem mmaF16_akkumuliert_eins : akkFin .f16 1 = 1 := by decide

theorem mmaBf16_akkumuliert_eins : akkFin .bf16 1 = 1 := by decide

theorem mmaF8_akkumuliert_eins : akkFin .f8 1 = 1 := by decide

theorem mmaTf32_akkumuliert_eins : akkFin .tf32 1 = 1 := by decide

theorem mmaF8e5m2_akkumuliert_eins : akkFin .f8e5m2 1 = 1 := by decide

theorem mmaF4_akkumuliert_eins : akkFin .f4 1 = 1 := by decide

theorem mmaI8_akkumuliert_eins : akkFin .i8 1 = 1 := by decide

theorem mmaI8_akkumuliert_wickelt : akkFin .i8 (2 ^ 31 : Rat) = (-(2 ^ 31) : Rat) := by decide

theorem mmaI4_akkumuliert_eins : akkFin .i4 1 = 1 := by decide

theorem mmaI4_akkumuliert_wickelt : akkFin .i4 (2 ^ 31 : Rat) = (-(2 ^ 31) : Rat) := by decide

end Gabbro.Core.Ast.LowLevel
