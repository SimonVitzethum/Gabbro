module

public import Stage0.Senke.Bild.Ruf.Idle.BodyOperands
public import Stage0.Senke.Bild.Ruf.Idle.FloatConversion

@[expose] public section

namespace Gabbro.Stage0.Senke

open Gabbro.Grammatik Runner.IR

variable {D : Deklaration} {V : Vertrag D}

/-- The same body lowering is valid after extending the model with
    idle thread slots. Every branch retains the installed code and scratch bound. -/
theorem lowEnd_withIdle (passes : Nat) (A : D.Fn → Nat) (L : Lay D) (frame : FrameLayout)
    (ens : List II × Nat) {l : Bool} {Γ : Ctx} {Λ : List (Res D)} (e : Endblock D V l Γ Λ) :
    ∀ (pr : List Nat) (ex : Int × Int) (reserved : Nat) (sc : List D.Lock),
      lowEnd passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruEnd e) reserved sc =
        lowEnd passes A L frame ens pr ex e reserved sc := by
  apply Endblock.rec
    (motive_1 := fun _ _ _ _ s => ∀ pr ex reserved sc,
      lowS passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruS s) reserved sc =
        lowS passes A L frame ens pr ex s reserved sc)
    (motive_2 := fun _ _ _ _ b => ∀ pr ex reserved sc,
      lowB passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruB b) reserved sc =
        lowB passes A L frame ens pr ex b reserved sc)
    (motive_3 := fun _ _ _ body => ∀ pr ex reserved sc,
      lowEnd passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruEnd body) reserved sc =
        lowEnd passes A L frame ens pr ex body reserved sc)
    (motive_4 := fun _ _ _ _ _ arms =>
      (∀ pr ex tag reserved sc,
        lowTags passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruArms arms) tag reserved sc =
          lowTags passes A L frame ens pr ex arms tag reserved sc) ∧
      (∀ pr ex span tag reserved sc,
        lowSumTags passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruArms arms) span tag reserved sc =
          lowSumTags passes A L frame ens pr ex arms span tag reserved sc))
    (motive_5 := fun _ _ _ _ _ arms => ∀ pr ex tag reserved sc,
      lowGrund passes (fun (f : D.mitRuhe.Fn) => f.elim 0 A) L.withIdle frame.withIdle ens pr ex (ruGArms arms) tag reserved sc =
        lowGrund passes A L frame ens pr ex arms tag reserved sc)
  case assignSlot | assignThru | assignThruOwn | assignSlotRef =>
    intros
    simp only [ruS, lowS]
    apply slotWrite_withIdle
  case locks =>
    intros
    rename_i _ _ _ lock _ _ ih pr _ reserved sc
    have bodyCode := ih pr (16 * 17, 16 * 34) reserved (lock :: sc)
    simp only [ruS, lowS, vertragR, frei_withIdle, locksCodeT_withIdle, lockAddress_withIdle]
    erw [bodyCode]
  case traverse =>
    intros
    rename_i context _ _ _ invariant _ ih pr _ reserved sc
    have invCode := lowE_withIdle L reserved true invariant (frei context reserved + 1)
    have bodyCode := ih (frei context reserved :: pr) (48, 0) reserved sc
    simp only [ruS, lowS, frei_withIdle]
    erw [invCode, bodyCode]
  case publish =>
    intros
    have address (global : D.Glob) : L.withIdle.ga global = L.ga global := rfl
    have fits (global : D.Glob) : aggregateFits (D.mitRuhe.gtyp global) = aggregateFits (D.gtyp global) :=
      aggregateFits_tyR _
    simp only [ruS, lowS, address, fits, frei_withIdle, lowE_withIdle]
  case ite =>
    intros
    rename_i context _ _ _ condition _ _ thenIH elseIH pr ex reserved sc
    have conditionCode := lowE_withIdle L reserved true condition (frei context reserved)
    have elseCode := elseIH pr ex reserved sc
    simp only [ruS, lowS, frei_withIdle]
    erw [conditionCode, elseCode]
    simp only [thenIH]
  case ite =>
    intros
    rename_i context _ _ condition _ _ thenIH elseIH pr ex reserved sc
    have conditionCode := lowE_withIdle L reserved true condition (frei context reserved)
    have elseCode := elseIH pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle]
    erw [conditionCode, elseCode]
    simp only [thenIH]
  case onOption =>
    intros
    rename_i context _ _ _ _ option _ _ present absent pr ex reserved sc
    have test := lowE_withIdle L reserved true option (frei context reserved)
    have fallback := absent pr ex reserved sc
    simp only [ruS, lowS, frei_withIdle]
    split
    · erw [test, fallback]
      congr 1
      funext sampled
      congr 1
      funext branch
      erw [present pr (exPlus ex (branch.1.length + 1)) reserved sc]
    · rfl
  case nil =>
    intros
    simp only [ruB, lowB, frei_withIdle]
  case nil =>
    intros
    constructor <;> intros
    · simp only [ruArms, lowTags, frei_withIdle]
    · rename_i _ context _ _ _ span _ reserved _
      change some ([], frei (context.map tyR) reserved + span + 2) = some ([], frei context reserved + span + 2)
      rw [frei_withIdle]
  case narrowRequired =>
    intros
    rename_i context _ _ _ _ _ value _ _ _ ih pr ex reserved sc
    have valueCode := lowE_withIdle L reserved true value (frei context reserved)
    have body := ih pr ex reserved sc
    simp only [ruB, lowB, frei_withIdle]
    erw [valueCode, body]
  case narrowRequired =>
    intros
    rename_i context _ _ _ _ value _ _ _ ih pr ex reserved sc
    have valueCode := lowE_withIdle L reserved true value (frei context reserved)
    have body := ih pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle]
    erw [valueCode, body]
  case bindCallInd =>
    intros
    rename_i _ _ _ _ _ _ pointer args _ _ _ _ ih pr ex reserved sc
    have call := lowInd_withIdle L pointer args reserved
    have body := ih pr ex reserved sc
    simp only [ruB, lowB, frei_withIdle, sigNrM]
    erw [lowB_resources, call, body]
    first | rfl | erw [receiveC_withIdle, receiveTop_withIdle]
  case bindCallInd =>
    intros
    rename_i _ _ _ _ _ pointer args _ _ _ _ ih pr ex reserved sc
    have call := lowInd_withIdle L pointer args reserved
    have body := ih pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle, sigNrM]
    erw [lowEnd_resources, call, body]
    first | rfl | erw [receiveC_withIdle, receiveTop_withIdle]
  case narrow =>
    intros
    rename_i context _ _ _ _ _ value _ _ _ _ errorIH restIH pr ex reserved sc
    have valueCode := lowE_withIdle L reserved true value (frei context reserved)
    have restCode := restIH pr ex reserved sc
    simp only [ruB, lowB, frei_withIdle]
    erw [valueCode, restCode]
    simp only [errorIH]
  case narrow =>
    intros
    rename_i context _ _ _ _ value _ _ _ _ errorIH restIH pr ex reserved sc
    have valueCode := lowE_withIdle L reserved true value (frei context reserved)
    have restCode := restIH pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle]
    erw [valueCode, restCode]
    simp only [errorIH]
  case cons =>
    intros
    simp only [ruB, lowB, *]
  case cons =>
    intros
    simp only [ruEnd, lowEnd, *]
  case cons =>
    intro l context payload holdings retained cases body tail bodyIH tailIH
    cases payload <;> constructor <;> intros <;>
      simp only [ruArms, lowTags, lowSumTags, frei_withIdle, tagPayloadC_withIdle,
        sumSpanPayloadC_withIdle, tailIH.1, tailIH.2]
    all_goals
      split
      · try erw [tailIH.1]
        try erw [tailIH.2]
        congr 1
        funext remaining
        erw [bodyIH]
      · rfl
  case floatOf =>
    intros
    rename_i context _ _ _ _ _ value lo hi _ ih pr ex reserved sc
    have reader := funext (fun dest => computedFloatOfE_withIdle L value dest reserved)
    have restCode := funext (fun _ : Unit => ih pr ex reserved sc)
    simp only [ruB, lowB, frei_withIdle]
    apply integerLiteralBranch_withIdle
    · intro n
      exact congrArg (floatLiteralL (frei context reserved) (n, 1) lo hi) restCode
    · exact congr (congrArg (nativeFloatBindL (frei context reserved) lo hi) reader) restCode
  case floatOf =>
    intros
    rename_i context _ _ _ _ value lo hi _ ih pr ex reserved sc
    have reader := funext (fun dest => computedFloatOfE_withIdle L value dest reserved)
    have restCode := funext (fun _ : Unit => ih pr ex reserved sc)
    simp only [ruEnd, lowEnd, frei_withIdle]
    apply integerLiteralBranch_withIdle
    · intro n
      exact congrArg (floatLiteralL (frei context reserved) (n, 1) lo hi) restCode
    · exact congr (congrArg (nativeFloatBindL (frei context reserved) lo hi) reader) restCode
  case floatNarrow =>
    intros
    rename_i context _ _ _ _ _ value _ _ _ _ errorIH restIH pr ex reserved sc
    have reader := funext (lowFloatWithIdle L reserved value)
    have sampled := lowFloatWithIdle L reserved value (frei context reserved)
    have bodyCode := restIH pr ex reserved sc
    simp only [ruB, lowB, frei_withIdle]
    split
    · erw [reader, sampled, bodyCode]
      simp only [errorIH]
    · exact errorIH pr ex reserved sc
  case floatNarrow =>
    intros
    rename_i context _ _ _ _ value _ _ _ _ errorIH restIH pr ex reserved sc
    have reader := funext (lowFloatWithIdle L reserved value)
    have sampled := lowFloatWithIdle L reserved value (frei context reserved)
    have bodyCode := restIH pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle]
    split
    · erw [reader, sampled, bodyCode]
      simp only [errorIH]
    · exact errorIH pr ex reserved sc
  case bindCallElse =>
    intros
    rename_i context _ _ _ _ function args _ _ _ _ _ errorIH restIH pr ex reserved sc
    have argsCode := lowA_withIdle L reserved args (frei context reserved + FB)
    have errorCode := errorIH pr ex reserved sc
    simp only [ruB, lowB, frei_withIdle, signatur_some, callC_withIdle, elseTop_withIdle, elseC_withIdle]
    erw [lowEnd_resources, argsCode, errorCode]
    congr 1
    funext encoded
    congr 1
    funext failed
    erw [lowB_resources, restIH pr (exPlus ex (failed.1.length + 1)) reserved sc]
    congr 1
    funext succeeded
    erw [elseC_withIdle (D := D)]
  case bindCallElse =>
    intros
    rename_i context _ _ _ function args _ _ _ _ _ errorIH restIH pr ex reserved sc
    have argsCode := lowA_withIdle L reserved args (frei context reserved + FB)
    have errorCode := errorIH pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle, signatur_some, callC_withIdle, elseTop_withIdle, elseC_withIdle]
    erw [lowEnd_resources, argsCode, errorCode]
    congr 1
    funext encoded
    congr 1
    funext failed
    erw [lowEnd_resources, restIH pr (exPlus ex (failed.1.length + 1)) reserved sc]
    congr 1
    funext succeeded
    erw [elseC_withIdle (D := D)]
  case bindCallIndElse =>
    intros
    rename_i _ _ _ _ _ _ pointer args _ _ _ _ _ errorIH restIH pr ex reserved sc
    have call := lowIndElse_withIdle L pointer args reserved
    have errorCode := errorIH pr ex reserved sc
    simp only [ruB, lowB, frei_withIdle, sigNrM, elseTopInd_withIdle, elseC_withIdle]
    erw [lowEnd_resources, call, errorCode]
    congr 1
    funext encoded
    congr 1
    funext failed
    erw [lowB_resources, restIH pr (exPlus ex (failed.1.length + 1)) reserved sc]
    congr 1
    funext succeeded
    erw [elseC_withIdle (D := D)]
  case bindCallIndElse =>
    intros
    rename_i _ _ _ _ _ pointer args _ _ _ _ _ errorIH restIH pr ex reserved sc
    have call := lowIndElse_withIdle L pointer args reserved
    have errorCode := errorIH pr ex reserved sc
    simp only [ruEnd, lowEnd, frei_withIdle, sigNrM, elseTopInd_withIdle, elseC_withIdle]
    erw [lowEnd_resources, call, errorCode]
    congr 1
    funext encoded
    congr 1
    funext failed
    erw [lowEnd_resources, restIH pr (exPlus ex (failed.1.length + 1)) reserved sc]
    congr 1
    funext succeeded
    erw [elseC_withIdle (D := D)]
  case axiomCallElse =>
    intros
    rename_i context _ _ result routine args declared _ _ _ reasons _ ih pr ex reserved sc
    have errorCode := ih pr ex reserved sc
    have mapped : D.mitRuhe.aerg routine = result.map tyR := congrArg (Option.map tyR) declared
    simp only [ruS]
    erw [lowS_resources]
    simp only [lowS, gate_withIdle, declared, mapped, frei_withIdle]
    cases gate : L.tor routine
    · cases result <;> rfl
    · cases result with
      | none =>
        have call := torC_withIdle L routine args (frei context reserved) reserved
        simp only [Option.map_none, reasons, true_and, and_true]
        split
        · erw [call, lowEnd_resources, errorCode]
        · rfl
      | some ty =>
        have call := fallibleForeignC_withIdle L routine args ty (frei context reserved) 1 reserved
        simp only [Option.map_some]
        erw [lowEnd_resources, errorCode]
        congr 1
        funext failed
        erw [call]
  case bindAxiomOptElse =>
    intros
    rename_i context _ _ _ result routine args declared _ _ _ reasons _ _ errorIH restIH pr ex reserved sc
    have errorCode := errorIH pr ex reserved sc
    cases result with
    | none =>
      have mapped : D.mitRuhe.aerg routine = none := congrArg (Option.map tyR) declared
      have call := torC_withIdle L routine args (frei context reserved) reserved
      simp only [ruB, lowB, frei_withIdle, gate_withIdle, declared, mapped, Option.map_none]
      cases gate : L.tor routine
      · rfl
      · simp only [gate, reasons, and_true, true_and]
        split
        · erw [lowEnd_resources, call, errorCode]
          congr 1
          funext returned
          congr 1
          funext failed
          erw [lowB_resources, restIH pr (exPlus ex (failed.1.length + 1)) reserved sc]
        · rfl
    | some ty =>
      simp only [ruB, lowB, frei_withIdle]
      erw [lowEnd_resources, errorCode]
      congr 1
      funext failed
      erw [lowB_resources, restIH pr (exPlus ex (failed.1.length + 1)) reserved sc]
      congr 1
      funext succeeded
      erw [fallibleForeignC_withIdle (D := D)]
  case bindAxiomOptElse =>
    intros
    rename_i context _ _ result routine args declared _ _ _ reasons _ _ errorIH restIH pr ex reserved sc
    have errorCode := errorIH pr ex reserved sc
    cases result with
    | none =>
      have mapped : D.mitRuhe.aerg routine = none := congrArg (Option.map tyR) declared
      have call := torC_withIdle L routine args (frei context reserved) reserved
      simp only [ruEnd, lowEnd, frei_withIdle, gate_withIdle, declared, mapped, Option.map_none]
      cases gate : L.tor routine
      · rfl
      · simp only [gate, reasons, and_true, true_and]
        split
        · erw [lowEnd_resources, call, errorCode]
          congr 1
          funext returned
          congr 1
          funext failed
          erw [lowEnd_resources, restIH pr (exPlus ex failed.1.length) reserved sc]
        · rfl
    | some ty =>
      simp only [ruEnd, lowEnd, frei_withIdle]
      erw [lowEnd_resources, errorCode]
      congr 1
      funext failed
      erw [lowEnd_resources, restIH pr (exPlus ex failed.1.length) reserved sc]
      congr 1
      funext succeeded
      erw [fallibleForeignC_withIdle (D := D)]
  case bindAxiomOpt =>
    intros
    rename_i context _ _ _ result routine args _ _ _ _ _ ih pr ex reserved sc
    cases result with
    | none =>
      have call := torC0_withIdle L routine args (frei context reserved) reserved
      simp only [ruB, lowB, frei_withIdle]
      erw [lowB_resources, call, ih pr ex reserved sc]
    | some ty =>
      have call := plainForeignC_withIdle L routine args ty (frei context reserved) reserved
      simp only [ruB, lowB, frei_withIdle]
      erw [lowB_resources, call, ih pr ex reserved sc]
  case bindAxiomOpt =>
    intros
    rename_i context _ _ result routine args _ _ _ _ _ ih pr ex reserved sc
    cases result with
    | none =>
      have call := torC0_withIdle L routine args (frei context reserved) reserved
      simp only [ruEnd, lowEnd, frei_withIdle]
      erw [lowEnd_resources, call, ih pr ex reserved sc]
    | some ty =>
      have call := plainForeignC_withIdle L routine args ty (frei context reserved) reserved
      simp only [ruEnd, lowEnd, frei_withIdle]
      erw [lowEnd_resources, call, ih pr ex reserved sc]
  case callIndElse =>
    intros
    rename_i context _ index _ _ pointer args _ _ _ _ errorIH pr ex reserved sc
    have call := lowIndElse_withIdle L pointer args reserved
    have errorCode := errorIH pr ex reserved sc
    have params : contextWords (sigR (D.sigNr index)).params = contextWords (D.sigNr index).params :=
      contextWords_mapNumbers (· + 1) id _
    have result : returnWords (sigR (D.sigNr index)).erg (sigR (D.sigNr index)).gruende =
        returnWords (D.sigNr index).erg (D.sigNr index).gruende :=
      returnWords_mapNumbers (· + 1) id _ _
    simp only [ruS]
    erw [lowS_resources]
    simp only [lowS, sigNrM, frei_withIdle, params, result]
    erw [lowEnd_resources, call, errorCode]
    congr 1
    funext encoded
    congr 1
    funext failed
    erw [elseC_withIdle (D := D)]
  case consumeTraverse =>
    intros
    rename_i _ _ table member edge invariant bound measure body ih pr ex reserved sc
    simp only [ruS, lowS]
    erw [counterDepthB_ru body]
    exact Consuming.lower_withIdle L frame table member edge invariant bound measure reserved
      (counterDepthB body) pr _ _ (fun kept targets => ih kept targets reserved sc)
  all_goals
    intros
    try (apply And.intro <;> intros)
    try cases ‹_ ∧ _›
    try cases ‹Option Ty›
    try simp only [ruS, ruB, ruEnd, ruArms, ruGArms, lowS, lowB, lowEnd, lowTags, lowSumTags, lowGrund,
      lowS_resources, lowB_resources, lowEnd_resources, frei_withIdle, vslot_varR, Ty.mapCases,
      tagPayloadC_withIdle, sumSpanPayloadC_withIdle,
      lowE_withIdle, lowA_withIdle, lowErg_withIdle, lowInd_withIdle, lowIndElse_withIdle,
      retC_withIdle, retTop_withIdle, retWhyC_withIdle, retScopedC_withIdle, retWhyScopedC_withIdle,
      FrameLayout.internalResult_withIdle, callC_withIdle, callTop_withIdle, elseTop_withIdle,
      receiveC_withIdle, receiveTop_withIdle, elseC_withIdle, elseTopInd_withIdle,
      slotStoreC_withIdle, globalStoreC_withIdle, plainForeignC_withIdle, fallibleForeignC_withIdle,
      torC_withIdle, torC0_withIdle, counterDepthB_ru, aggregateFits_tyR, valueWords_mapNumbers, *]
    try simp only
      [lowE_withIdle, lowA_withIdle, lowErg_withIdle, lowInd_withIdle, lowIndElse_withIdle,
      lowRetScoped, lowRetWhyScoped, retScopedC_withIdle, retWhyScopedC_withIdle, retTop_withIdle,
      signatur_some, sigNrM, receiveC_withIdle, receiveTop_withIdle, elseC_withIdle,
      elseTop_withIdle, elseTopInd_withIdle, callC_withIdle, slotC_withIdle,
      slotA_withIdle, putBytesL_withIdle, putBytesWideL_withIdle,
      locksCodeT_withIdle, lockAddress_withIdle, gate_withIdle, sumFits_mapNumbers, sumWords_withIdle,
      Ty.mapCases_length, vertragR, Option.map_none, Option.map_some,
      lowS_resources, lowB_resources, lowEnd_resources, frei_withIdle, *]
    try erw [lowS_resources, lowS]
    try repeat' first
      | erw [lowE_withIdle]
      | erw [lowA_withIdle]
      | erw [lowErg_withIdle]
      | erw [lowInd_withIdle]
      | erw [lowIndElse_withIdle]
      | erw [lowB_resources]
      | erw [lowEnd_resources]
      | erw [receiveC_withIdle]
      | erw [receiveTop_withIdle]
    try simp only [callC_withIdle, putBytesL_withIdle, putBytesWideL_withIdle,
      lowS_resources, lowB_resources, lowEnd_resources,
      receiveC_withIdle, receiveTop_withIdle, elseC_withIdle, sigNrM, frei_withIdle, *]
    try simp only [lowFloatWithIdle, frei_withIdle, lowB_resources,
      lowEnd_resources, counterDepthB_ru, FrameLayout.internalResult_withIdle, *]
    iterate 3
      all_goals first
        | rfl
        | apply_assumption
        | apply lowE_withIdle
        | funext _
        | congr 1
        | skip

/-- The exact function body installed in the image is also the lowering
    of the corresponding checked GX body. -/
theorem lowFunctionBody_withIdle (passes : Nat) (P : Programm D) (A : D.Fn → Nat)
    (L : Lay D) (f : D.Fn) (post : List II × Nat) :
    lowEnd (reserved := (functionFrame P.mitRuhe (some f)).bodyReserved)
      passes (fun (g : D.mitRuhe.Fn) => g.elim 0 A) L.withIdle (functionFrame P.mitRuhe (some f))
      post [] (0, 0) (P.mitRuhe.rumpf (some f)) =
    lowEnd (reserved := (functionFrame P f).bodyReserved)
      passes A L (functionFrame P f) post [] (0, 0) (P.rumpf f) := by
  have sizes := functionFrame_offsets_withIdle P L f
  have same : functionFrame P.mitRuhe (some f) = (functionFrame P f).withIdle :=
    functionFrame_withIdle P L f
  rw [sizes.2.2.2.2.2.2, same]
  exact (lowEnd_resources passes (fun g : D.mitRuhe.Fn => g.elim 0 A) L.withIdle
    (functionFrame P f).withIdle post [] (0, 0) (anfang_map (D.signatur f))
    (ruEnd (P.rumpf f)) (functionFrame P f).bodyReserved []).trans
      (lowEnd_withIdle passes A L (functionFrame P f) post (P.rumpf f) [] (0, 0) _ [])

/-- The checked GX declaration yields the exact production function
    instructions and footprint, including prologue and return protocol. -/
theorem lowFun_withIdle (passes : Nat) (P : Programm D) (A : D.Fn → Nat)
    (L : Lay D) (f : D.Fn) :
    lowFun passes P.mitRuhe (fun g => g.elim 0 A) L.withIdle (some f) = lowFun passes P A L f := by
  obtain ⟨params, _, original, result, _, status, lexical⟩ := functionFrame_offsets_withIdle P L f
  have capture := (postSnapshots_withIdle P L f FB).2
  have returnTop : retTop (functionFrame P.mitRuhe (some f)) = retTop (functionFrame P f) := by
    simp only [retTop, status]
  have body (post : List II × Nat) := lowFunctionBody_withIdle passes P A L f post
  simp only [lowFun, body, result, status, lowRequires_withIdle, lowPost_withIdle,
    FrameLayout.snapshotBase, capture, original,
    FrameLayout.bodyParams, FrameLayout.ensParams, params, returnTop]
  simp only [lexical]

end Gabbro.Stage0.Senke
