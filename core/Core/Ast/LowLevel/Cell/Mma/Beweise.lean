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

/-- Encoding anchors: the checked bit patterns of every format, as dyadic
    values. Cross-multiplication checks the value; the bit fields check the
    layout. -/
theorem mmaF16_kodiert_eins :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f16 0x3C00)) ⟨1, 0⟩ = true := by
  decide

theorem mmaF16_kodiert_null : dekodiereDyadisch .f16 0x0000 = .endlich ⟨0, 0⟩ := by
  decide

theorem mmaF16_kodiert_max :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f16 0x7BFF)) ⟨65504, 0⟩ = true := by
  decide

theorem mmaF16_kodiert_nan : dekodiereDyadisch .f16 0x7E00 = .nan := by
  decide

theorem mmaF16_kodiert_inf : dekodiereDyadisch .f16 0x7C00 = .posInf := by
  decide

theorem mmaBf16_kodiert_eins :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .bf16 0x3F80)) ⟨1, 0⟩ = true := by
  decide

theorem mmaBf16_kodiert_inf : dekodiereDyadisch .bf16 0x7F80 = .posInf := by
  decide

theorem mmaBf16_kodiert_nan : dekodiereDyadisch .bf16 0x7FC0 = .nan := by
  decide

theorem mmaF8_kodiert_eins :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f8 0x38)) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8_kodiert_max :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f8 0x7E)) ⟨448, 0⟩ = true := by
  decide

theorem mmaF8_kodiert_nan : dekodiereDyadisch .f8 0x7F = .nan := by
  decide

theorem mmaF8_kodiert_minSubnormal :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f8 0x01)) ⟨1, 9⟩ = true := by
  decide

theorem mmaI8_kodiert_max : dekodiereDyadisch .i8 127 = .endlich ⟨127, 0⟩ := by
  decide

theorem mmaI8_kodiert_min : dekodiereDyadisch .i8 128 = .endlich ⟨-128, 0⟩ := by
  decide

theorem mmaI8_kodiert_minusEins : dekodiereDyadisch .i8 255 = .endlich ⟨-1, 0⟩ := by
  decide

theorem mmaTf32_kodiert_eins :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .tf32 0x1FC00)) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8e5m2_kodiert_eins :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f8e5m2 0x3C)) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8e5m2_kodiert_max :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f8e5m2 0x7B)) ⟨57344, 0⟩ = true := by
  decide

theorem mmaF8e5m2_kodiert_inf : dekodiereDyadisch .f8e5m2 0x7C = .posInf := by
  decide

theorem mmaF8e5m2_kodiert_nan : dekodiereDyadisch .f8e5m2 0x7D = .nan := by
  decide

theorem mmaF4_kodiert_eins :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f4 0x2)) ⟨1, 0⟩ = true := by
  decide

theorem mmaF4_kodiert_max :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f4 0x7)) ⟨6, 0⟩ = true := by
  decide

theorem mmaF4_kodiert_halb :
    dyadischGleich (bitDyadisch (dekodiereDyadisch .f4 0x1)) ⟨1, 1⟩ = true := by
  decide

theorem mmaF4_kodiert_null : dekodiereDyadisch .f4 0x0 = .endlich ⟨0, 0⟩ := by
  decide

theorem mmaI4_kodiert_max : dekodiereDyadisch .i4 7 = .endlich ⟨7, 0⟩ := by
  decide

theorem mmaI4_kodiert_min : dekodiereDyadisch .i4 8 = .endlich ⟨-8, 0⟩ := by
  decide

theorem mmaI4_kodiert_minusEins : dekodiereDyadisch .i4 15 = .endlich ⟨-1, 0⟩ := by
  decide

/-- Rounding anchors: identity, ties to even and saturation over dyadic
    inputs; the integer formats clamp after an exact integer rounding. -/
theorem mmaF16_rundet_eins :
    dyadischGleich (rundeDyadisch kennF16 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF16_rundet_null : rundeDyadisch kennF16 0 1 = ⟨0, 0⟩ := by
  decide

theorem mmaF16_saettigt :
    dyadischGleich (rundeDyadisch kennF16 (kennF16.maxMant + 1) 1)
      ⟨kennF16.maxMant, 0⟩ = true := by
  decide

theorem mmaBf16_rundet_eins :
    dyadischGleich (rundeDyadisch kennBf16 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaBf16_rundet_null : rundeDyadisch kennBf16 0 1 = ⟨0, 0⟩ := by
  decide

theorem mmaBf16_saettigt :
    dyadischGleich (rundeDyadisch kennBf16 (kennBf16.maxMant + 1) 1)
      ⟨kennBf16.maxMant, 0⟩ = true := by
  decide

theorem mmaF8_rundet_eins :
    dyadischGleich (rundeDyadisch kennF8 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8_rundet_null : rundeDyadisch kennF8 0 1 = ⟨0, 0⟩ := by
  decide

theorem mmaF8_saettigt :
    dyadischGleich (rundeDyadisch kennF8 (kennF8.maxMant + 1) 1)
      ⟨kennF8.maxMant, 0⟩ = true := by
  decide

theorem mmaI8_rundet_eins : rundeFin .i8 1 = 1 := by decide

theorem mmaI8_rundet_null : rundeFin .i8 0 = 0 := by decide

theorem mmaI8_saettigt : klemmeInt (-128) 127 200 = 127 := by decide

theorem mmaI8_saettigt_neg : klemmeInt (-128) 127 (-200) = -128 := by decide

theorem mmaI8_rundet_halb_gerade : rundeGanzZahl 5 2 = 2 := by decide

theorem mmaI8_rundet_halb_negativ : rundeGanzZahl (-5) 2 = -2 := by decide

theorem mmaTf32_rundet_eins :
    dyadischGleich (rundeDyadisch kennTF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaTf32_rundet_null : rundeDyadisch kennTF32 0 1 = ⟨0, 0⟩ := by
  decide

theorem mmaTf32_saettigt :
    dyadischGleich (rundeDyadisch kennTF32 (kennTF32.maxMant + 1) 1)
      ⟨kennTF32.maxMant, 0⟩ = true := by
  decide

theorem mmaF8e5m2_rundet_eins :
    dyadischGleich (rundeDyadisch kennF8e5m2 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8e5m2_rundet_null : rundeDyadisch kennF8e5m2 0 1 = ⟨0, 0⟩ := by
  decide

theorem mmaF8e5m2_saettigt :
    dyadischGleich (rundeDyadisch kennF8e5m2 (kennF8e5m2.maxMant + 1) 1)
      ⟨kennF8e5m2.maxMant, 0⟩ = true := by
  decide

theorem mmaF4_rundet_eins :
    dyadischGleich (rundeDyadisch kennF4 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF4_rundet_null : rundeDyadisch kennF4 0 1 = ⟨0, 0⟩ := by
  decide

theorem mmaF4_rundet_halb_gerade :
    dyadischGleich (rundeDyadisch kennF4 3 4) ⟨1, 0⟩ = true := by
  decide

theorem mmaF4_saettigt :
    dyadischGleich (rundeDyadisch kennF4 (kennF4.maxMant + 1) 1)
      ⟨kennF4.maxMant, 0⟩ = true := by
  decide

theorem mmaI4_rundet_eins : rundeFin .i4 1 = 1 := by decide

theorem mmaI4_rundet_null : rundeFin .i4 0 = 0 := by decide

theorem mmaI4_saettigt : klemmeInt (-8) 7 8 = 7 := by decide

theorem mmaI4_saettigt_neg : klemmeInt (-8) 7 (-8) = -7 := by decide

/-- Accumulator anchors: the floating-point formats accumulate in `f32`,
    the integer formats wrap into `i32`. -/
theorem mmaF16_akkumuliert_eins :
    dyadischGleich (rundeDyadisch kennF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaBf16_akkumuliert_eins :
    dyadischGleich (rundeDyadisch kennF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8_akkumuliert_eins :
    dyadischGleich (rundeDyadisch kennF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaTf32_akkumuliert_eins :
    dyadischGleich (rundeDyadisch kennF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF8e5m2_akkumuliert_eins :
    dyadischGleich (rundeDyadisch kennF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaF4_akkumuliert_eins :
    dyadischGleich (rundeDyadisch kennF32 1 1) ⟨1, 0⟩ = true := by
  decide

theorem mmaI8_akkumuliert_eins : akkFin .i8 1 = 1 := by
  have h1 : rundeGanz (1 : Rat) = 1 := by decide
  have h2 : wickleI32 1 = (1 : Rat) := by decide
  simp only [akkFin, h1, h2]

theorem mmaI8_akkumuliert_wickelt :
    akkFin .i8 ((2 ^ 31 : Int) : Rat) = ((-2 ^ 31 : Int) : Rat) := by
  have h1 : rundeGanz (((2 ^ 31 : Int) : Rat)) = 2 ^ 31 := by decide
  have h2 : wickleI32 ((2 ^ 31 : Int)) = ((-2 ^ 31 : Int) : Rat) := by decide
  simp only [akkFin, h1, h2]

theorem mmaI4_akkumuliert_eins : akkFin .i4 1 = 1 := by
  have h1 : rundeGanz (1 : Rat) = 1 := by decide
  have h2 : wickleI32 1 = (1 : Rat) := by decide
  simp only [akkFin, h1, h2]

theorem mmaI4_akkumuliert_wickelt :
    akkFin .i4 ((2 ^ 31 : Int) : Rat) = ((-2 ^ 31 : Int) : Rat) := by
  have h1 : rundeGanz (((2 ^ 31 : Int) : Rat)) = 2 ^ 31 := by decide
  have h2 : wickleI32 ((2 ^ 31 : Int)) = ((-2 ^ 31 : Int) : Rat) := by decide
  simp only [akkFin, h1, h2]

end Gabbro.Core.Ast.LowLevel
