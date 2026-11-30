/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/SourceFactsSound.lean
  Subject:   CONDITIONAL SOUNDNESS OF THE SOURCE NUMERIC ROWS (S9). The pinned
             `SourceNumericFactsSoundAussage` is not claimed outright: it is derived
             from three OPEN run obligations, each named and equipped with its own
             satisfiability lemma. (1) `SourceNumericSlotLayoutAussage`: the emitted
             scope describes the live frame at every reached slot head. (2)
             `SourceNumericDecodedPresenceAussage`: the span decoder finds its
             operands at every reached numeric head. (3)
             `SourceNumericOperandPresenceAussage`: the typed carrier values are in
             the frame at every such head (consumed by `numericDirectExecution_of`).
             Transporting these obligations across calls, returns and loop back
             edges is the remaining M9 duty; none is proved here from the checker.
             No definition or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.SourceLayout
public import Core.Ast.Aggregate.InternalState.Beweise.SourceFactsTransfer
public import Core.Ziel.Korrektheit.Waechter.WaechterRahmenAlle
public import Core.Ziel.Korrektheit.Waechter.WaechterVorwaerts
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

private theorem keinFremd_of_forward {code : List Befehl}
    (forward : code.all vorwaertsBefehl = true) : code.all keinFremdzugriff = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have hbvor : vorwaertsBefehl b = true := List.all_eq_true.mp forward b hb
  cases b <;>
    simp only [keinFremdzugriff, vorwaertsBefehl, prefixRein, istSteuerung,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, Bool.false_and,
      Bool.true_and, Bool.and_true] at hbvor ⊢
  all_goals first | contradiction | exact hbvor

private theorem checkedFactShape (tree : Ast.Unit) (pc : Nat) (b : Befehl)
    (relevant : match b with
      | .liesArray .. | .textIndex .. | .substring .. => True
      | _ => False)
    (hget : (fragment .unit tree).code[pc]? = some b)
    {row : List NumericFact}
    (rowAt : sourceNumericFacts tree pc = some row)
    (rowChecked : row.all NumericFact.check = true) :
    ∃ code fact, row = [fact] ∧ fact.check = true ∧
      guardedNumericFact code b = some fact ∧
      ((code = (fragment .unit tree).code) ∨
       (code = (fragment .unit tree).code.take pc ∧
        (fragment .unit tree).code.all vorwaertsBefehl = true)) := by
  let p := fragment .unit tree
  let forward := p.code.all vorwaertsBefehl
  let whole := guardedNumericFact p.code b
  let pref := guardedNumericFact (p.code.take pc) b
  have hsrc : sourceNumericFacts tree pc =
      (if forward && !whole.any NumericFact.check then pref.or whole else whole).map
        (fun f => [f]) := by
    unfold sourceNumericFacts
    cases b <;>
      simp only [List.getElem?_toArray, hget, Option.bind_eq_bind, Option.bind_some,
        Option.map_eq_bind, Function.comp_apply, pure, Option.pure_def,
        p, forward, whole, pref]
    all_goals first | rfl | (split <;> rfl) | cases relevant
  have rowAt' :
      (if forward && !whole.any NumericFact.check then pref.or whole else whole).map
          (fun f => [f]) = some row := by
    rw [← hsrc]
    exact rowAt
  have hExists : ∃ fact,
      (if forward && !whole.any NumericFact.check then pref.or whole else whole) = some fact ∧
        [fact] = row := by
    rw [Option.map_eq_some_iff] at rowAt'
    rcases rowAt' with ⟨fact, hres, hrowRev⟩
    exact ⟨fact, hres, hrowRev⟩
  obtain ⟨fact, hres, hrowRev⟩ := hExists
  have hrow : row = [fact] := hrowRev.symm
  have hfactCheck : fact.check = true := by
    rw [hrow] at rowChecked
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using rowChecked
  cases hcond : (forward && !whole.any NumericFact.check) with
  | false =>
      have hwhole : whole = some fact := by simpa [hcond] using hres
      refine ⟨p.code, fact, hrow, hfactCheck, ?_, Or.inl rfl⟩
      simpa using hwhole
  | true =>
      have hor : pref.or whole = some fact := by simpa [hcond] using hres
      cases hpref : pref with
      | none =>
          have hwhole : whole = some fact := by simpa [hpref] using hor
          refine ⟨p.code, fact, hrow, hfactCheck, ?_, Or.inl rfl⟩
          simpa using hwhole
      | some pf =>
          have heq : pf = fact := by simpa [hpref] using hor
          have hforward : p.code.all vorwaertsBefehl = true := by
            change forward = true
            have hb : forward && !whole.any NumericFact.check = true := hcond
            cases hfwd : forward with
            | false =>
                simp only [hfwd, Bool.false_and, Bool.false_eq_true] at hb
            | true => rfl
          refine ⟨p.code.take pc, fact, hrow, hfactCheck, ?_, Or.inr ⟨rfl, hforward⟩⟩
          simpa [pref, heq] using hpref

private theorem arrayGuardedDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base count : Nat)
    (fact : NumericFact)
    (element : Ty .value)
    (hfact : guardedNumericFact code (.liesArray base element count) = some fact)
    (g : Ganzzahl) (hz : frame.zahl (base + 1) = some g) :
    fact.Describes (Span.index g.zahl.wert count) := by
  unfold guardedNumericFact at hfact
  cases hlook : umgebungInt code (base + 1) with
  | none => simp only [guardedNumericFact, hlook, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none, pure, Option.pure_def,
      reduceCtorEq] at hfact
  | some pair =>
      obtain ⟨lo, hi⟩ := pair
      simp only [hlook, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
        Option.some.injEq] at hfact
      subst fact
      exact arrayFactDescribes code frame hf base count lo hi hlook g hz

private theorem textIndexGuardedDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base capacity : Nat)
    (fact : NumericFact)
    (hfact : guardedNumericFact code (.textIndex base capacity) = some fact)
    (d : Dynamisch) (hd : frame.temp base = some d)
    (g : Ganzzahl) (hz : frame.zahl (base + 1) = some g)
    (text : TextValue capacity) (htext : wertAls (.text capacity) d = some text) :
    fact.Describes (Span.index g.zahl.wert text.bytes.size) := by
  unfold guardedNumericFact at hfact
  cases hT : umgebungText code base with
  | none => simp only [guardedNumericFact, hT, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none, pure, Option.pure_def,
      reduceCtorEq] at hfact
  | some pairT =>
      obtain ⟨minLength, maxLength⟩ := pairT
      cases hI : umgebungInt code (base + 1) with
      | none => simp only [guardedNumericFact, hT, hI, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none, pure, Option.pure_def,
      reduceCtorEq] at hfact
      | some pairI =>
          obtain ⟨lo, hi⟩ := pairI
          simp only [hT, hI, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
            Option.some.injEq] at hfact
          subst fact
          exact textIndexFactDescribes code frame hf base capacity minLength maxLength lo hi
            hT hI d hd g hz text htext

private theorem substringGuardedDescribes (code : List Befehl) (frame : Rahmen)
    (hf : RahmenErfuellt code frame) (base capacity : Nat)
    (fact : NumericFact)
    (hfact : guardedNumericFact code (.substring base capacity) = some fact)
    (d : Dynamisch) (hd : frame.temp base = some d)
    (first last : Ganzzahl)
    (hzFirst : frame.zahl (base + 1) = some first)
    (hzLast : frame.zahl (base + 2) = some last)
    (text : TextValue capacity) (htext : wertAls (.text capacity) d = some text) :
    fact.Describes ⟨first.zahl.wert, last.zahl.wert, text.bytes.size⟩ := by
  unfold guardedNumericFact at hfact
  cases hT : umgebungText code base with
  | none => simp only [guardedNumericFact, hT, Option.bind_eq_bind,
      Option.bind_some, Option.bind_none, pure, Option.pure_def,
      reduceCtorEq] at hfact
  | some pairT =>
      obtain ⟨minLength, maxLength⟩ := pairT
      cases hF : umgebungInt code (base + 1) with
      | none => simp only [guardedNumericFact, hT, hF, Option.bind_eq_bind,
        Option.bind_some, Option.bind_none, pure, Option.pure_def,
      reduceCtorEq] at hfact
      | some pairF =>
          obtain ⟨loFirst, hiFirst⟩ := pairF
          cases hL : umgebungInt code (base + 2) with
          | none => simp only [guardedNumericFact, hT, hF, hL, Option.bind_eq_bind,
          Option.bind_some, Option.bind_none, pure, Option.pure_def,
      reduceCtorEq] at hfact
          | some pairL =>
              obtain ⟨loLast, hiLast⟩ := pairL
              simp only [hT, hF, hL, Option.bind_eq_bind, Option.bind_some, pure, Option.pure_def,
              Option.some.injEq] at hfact
              subst fact
              exact substringFactDescribes code frame hf base capacity minLength maxLength
                loFirst hiFirst loLast hiLast hT hF hL d hd first last hzFirst hzLast text htext

private theorem tempOfTextBind {capacity : Nat} {frame : Rahmen} {base : Nat}
    {text : TextValue capacity}
    (h : (frame.temp base).bind (wertAls (.text capacity)) = some text) :
    ∃ d, frame.temp base = some d ∧ wertAls (.text capacity) d = some text := by
  cases htemp : frame.temp base with
  | none => simp only [htemp, Option.bind_none, reduceCtorEq] at h
  | some d =>
      have h' : wertAls (.text capacity) d = some text := by
        rw [htemp] at h
        simpa using h
      exact ⟨d, rfl, h'⟩

private theorem prefixRahmen (p : Fragment) (platform : Plattform)
    (run : Maschine.I.Lauf (p.einheit platform)) (valid : Maschine.I.Laeufe (p.einheit platform) run)
    (t : Nat) (c : Kontext) {b : Befehl}
    (head : kopf p.code (run.zeit.zustand t) c = some b)
    (forward : p.code.all vorwaertsBefehl = true) :
    RahmenErfuellt (p.code.take ((run.zeit.zustand t).lokal c).pc)
      ((run.zeit.zustand t).lokal c) := by
  have vr : VorwaertsRahmen p.code ((run.zeit.zustand t).lokal c) :=
    vorwaertsRahmen_lauf p platform forward (keinFremd_of_forward forward) run valid t c
  exact vr.2 _ (kopf_aktiv head) le_rfl

/-- Every operand that the span decoder reads at a reached numeric head is
    present. Open run obligation, the decoded counterpart of
    `SourceNumericOperandPresenceAussage`. -/
def SourceNumericDecodedPresenceAussage : Prop :=
  ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
    let p := fragment .unit tree
    ∀ platform (run : I.Lauf (p.einheit platform)), I.Laeufe (p.einheit platform) run →
      ∀ (cut : I.Schnitt (p.einheit platform) run) (c : Kontext) (b : Befehl),
        let s := run.zeit.zustand cut.val
        kopf p.code s c = some b → requiresNumericFacts b = true →
        ∃ operands, NumericOperands (s.lokal c) b = some operands

theorem sourceNumericDecodedPresence_erfuellbar :
    ∃ (tree : Ast.Unit) (platform : Plattform) (run : I.Lauf ((fragment .unit tree).einheit platform))
      (cut : I.Schnitt ((fragment .unit tree).einheit platform) run) (c : Kontext),
      let p := fragment .unit tree
      let s := run.zeit.zustand cut.val
      checkSourceNumericFacts tree = true ∧ I.Laeufe (p.einheit platform) run ∧
      kopf p.code s c = some (.lesen 0 0) ∧ requiresNumericFacts (.lesen 0 0) = true ∧
      ∃ operands, NumericOperands (s.lokal c) (.lesen 0 0) = some operands := by
  obtain ⟨tree, platform, run, cut, c, _, checked, valid, head, slot, rfl, scope, emitted, length⟩ :=
    sourceNumericSlotLayout_erfuellbar
  obtain ⟨_, operands, _, decoded, _⟩ :=
    sourceSlotRow_describes tree _ _ scope (kopf_code head) slot emitted length
  exact ⟨tree, platform, run, cut, c, checked, valid, head, rfl, operands, decoded⟩

/-- The pinned statement is derived, not assumed and not proved outright: its
    premises are the two run invariants named below, with the typed-carrier
    obligation `SourceNumericOperandPresenceAussage` carried by
    `numericDirectExecution_of`. All three are OPEN run obligations with their own
    satisfiability lemmas; transporting them across calls and loops is a further
    duty. This theorem records the dependency, it does not discharge it. -/
theorem sourceNumericFactsSound_of_layout_and_decoded
    (layout : SourceNumericSlotLayoutAussage)
    (decodedAtHead : SourceNumericDecodedPresenceAussage) :
    SourceNumericFactsSoundAussage := by
  intro tree checked p platform run valid cut c b s head required
  by_cases slot : numericSlotInstruction b = true
  · exact sourceNumericSlotRows layout tree checked platform run valid cut c b head slot
  · have rows : checkNumericFragment p (sourceNumericFacts tree) = true :=
      (Bool.and_eq_true_iff.mp checked).2
    obtain ⟨row, rowAt, rowChecked⟩ := rowAtCheckedHead rows head required
    have hfWhole : RahmenErfuellt p.code (s.lokal c) :=
      rahmenErfuelltAlle p platform run valid cut.val c
    have hget : p.code[(s.lokal c).pc]? = some b := kopf_code head
    obtain ⟨decodedOperands, decodedEq⟩ := decodedAtHead tree checked platform run valid cut c b head required
    cases b with
    | lesen dst index => simp only [numericSlotInstruction] at slot; contradiction
    | zuweisen src index typ => simp only [numericSlotInstruction] at slot; contradiction
    | setzeRecordFeld src index name labels types field =>
        simp only [numericSlotInstruction] at slot; contradiction
    | blockEnde count => simp only [numericSlotInstruction] at slot; contradiction
    | liesArray base element count =>
        cases hzahl : (s.lokal c).zahl (base + 1) with
        | none =>
            simp only [NumericOperands, numericOperandDecoder, Rahmen.ganz, hzahl,
              Option.map_none, Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
              reduceCtorEq, s] at decodedEq
        | some g =>
            have hganz : (s.lokal c).ganz (base + 1) = some g.zahl.wert := by
              simp only [Rahmen.ganz, hzahl, Option.map_some]
            refine ⟨row, [Span.index g.zahl.wert count], rowAt, ?_, ?_⟩
            · simp only [NumericOperands, numericOperandDecoder, hganz,
                Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure]
            · obtain ⟨code, fact, hrow, hfactCheck, hfactInv, hcode⟩ :=
                checkedFactShape tree (s.lokal c).pc (.liesArray base element count) trivial hget rowAt rowChecked
              have hf : RahmenErfuellt code (s.lokal c) := by
                rcases hcode with hcode | hcode
                · rw [hcode]
                  exact hfWhole
                · obtain ⟨hcode, forward⟩ := hcode
                  rw [hcode]
                  exact prefixRahmen p platform run valid cut.val c head forward
              rw [hrow]
              exact List.Forall₂.cons
                (arrayGuardedDescribes code (s.lokal c) hf base count fact element hfactInv g hzahl)
                List.Forall₂.nil
    | textIndex base capacity =>
        cases htext : (s.lokal c).temp base |>.bind (wertAls (.text capacity)) with
        | none =>
            simp only [NumericOperands, numericOperandDecoder, htext,
              Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
              reduceCtorEq, s] at decodedEq
        | some text =>
            cases hzahl : (s.lokal c).zahl (base + 1) with
            | none =>
                simp only [NumericOperands, numericOperandDecoder, htext, Rahmen.ganz, hzahl,
                  Option.map_none, Option.bind_some, Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
              reduceCtorEq, s] at decodedEq
            | some g =>
                have hganz : (s.lokal c).ganz (base + 1) = some g.zahl.wert := by
                  simp only [Rahmen.ganz, hzahl, Option.map_some]
                refine ⟨row, [Span.index g.zahl.wert text.bytes.size], rowAt, ?_, ?_⟩
                · simp only [NumericOperands, numericOperandDecoder, htext, hganz,
                    Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure]
                · obtain ⟨code, fact, hrow, hfactCheck, hfactInv, hcode⟩ :=
                    checkedFactShape tree (s.lokal c).pc (.textIndex base capacity) trivial hget rowAt rowChecked
                  have hf : RahmenErfuellt code (s.lokal c) := by
                    rcases hcode with hcode | hcode
                    · rw [hcode]
                      exact hfWhole
                    · obtain ⟨hcode, forward⟩ := hcode
                      rw [hcode]
                      exact prefixRahmen p platform run valid cut.val c head forward
                  obtain ⟨d, hd, htext'⟩ := tempOfTextBind htext
                  rw [hrow]
                  exact List.Forall₂.cons
                    (textIndexGuardedDescribes code (s.lokal c) hf base capacity fact hfactInv
                      d hd g hzahl text htext')
                    List.Forall₂.nil
    | substring base capacity =>
        cases htext : (s.lokal c).temp base |>.bind (wertAls (.text capacity)) with
        | none =>
            simp only [NumericOperands, numericOperandDecoder, htext,
              Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
              reduceCtorEq, s] at decodedEq
        | some text =>
            cases hfirst : (s.lokal c).zahl (base + 1) with
            | none =>
                simp only [NumericOperands, numericOperandDecoder, htext, Rahmen.ganz, hfirst,
                  Option.map_none, Option.bind_some, Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
              reduceCtorEq, s] at decodedEq
            | some first =>
                cases hlast : (s.lokal c).zahl (base + 2) with
                | none =>
                    have hgFirst : (s.lokal c).ganz (base + 1) = some first.zahl.wert := by
                      simp only [Rahmen.ganz, hfirst, Option.map_some]
                    simp only [NumericOperands, numericOperandDecoder, htext, Rahmen.ganz, hfirst,
                      hlast, Option.map_none, Option.map_some, Option.bind_some,
                      Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
                      reduceCtorEq, s] at decodedEq
                | some last =>
                    have hgFirst : (s.lokal c).ganz (base + 1) = some first.zahl.wert := by
                      simp only [Rahmen.ganz, hfirst, Option.map_some]
                    have hgLast : (s.lokal c).ganz (base + 2) = some last.zahl.wert := by
                      simp only [Rahmen.ganz, hlast, Option.map_some]
                    refine ⟨row, [⟨first.zahl.wert, last.zahl.wert, text.bytes.size⟩], rowAt, ?_, ?_⟩
                    · simp only [NumericOperands, numericOperandDecoder, htext, hgFirst, hgLast,
                        Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure]
                    · obtain ⟨code, fact, hrow, hfactCheck, hfactInv, hcode⟩ :=
                        checkedFactShape tree (s.lokal c).pc (.substring base capacity) trivial hget rowAt rowChecked
                      have hf : RahmenErfuellt code (s.lokal c) := by
                        rcases hcode with hcode | hcode
                        · rw [hcode]
                          exact hfWhole
                        · obtain ⟨hcode, forward⟩ := hcode
                          rw [hcode]
                          exact prefixRahmen p platform run valid cut.val c head forward
                      obtain ⟨d, hd, htext'⟩ := tempOfTextBind htext
                      rw [hrow]
                      exact List.Forall₂.cons
                        (substringGuardedDescribes code (s.lokal c) hf base capacity fact hfactInv
                          d hd first last hfirst hlast text htext')
                        List.Forall₂.nil
    | textLength base capacity =>
        cases htext : (s.lokal c).temp base |>.bind (wertAls (.text capacity)) with
        | none =>
            simp only [NumericOperands, numericOperandDecoder, htext,
              Option.bind_eq_bind, Option.bind_none, pure, Option.pure_def,
              reduceCtorEq, s] at decodedEq
        | some text =>
            refine ⟨row, [Span.length text.bytes.size capacity], rowAt, ?_, ?_⟩
            · simp only [NumericOperands, numericOperandDecoder, htext,
                Option.bind_eq_bind, Option.bind_some, Option.pure_def, pure]
            · have hrow : row =
                  [.span ⟨Interval.point 0, ⟨0, (capacity : Int)⟩, Interval.point (capacity : Int)⟩] := by
                unfold sourceNumericFacts at rowAt
                have hrow' :
                    [.span ⟨Interval.point 0, ⟨0, (capacity : Int)⟩,
                      Interval.point (capacity : Int)⟩] = row := by
                  simpa only [List.getElem?_toArray, hget, Option.bind_eq_bind,
                    Option.bind_some, pure, Option.pure_def, Option.some.injEq, p] using rowAt
                exact hrow'.symm
              rw [hrow]
              exact List.Forall₂.cons (textLengthFactDescribes capacity text) List.Forall₂.nil
    | _ =>
        simp only [requiresNumericFacts, numericOperandDecoder, Option.isSome_none] at required
        cases required

end Gabbro.Core.Ast.InternalState
