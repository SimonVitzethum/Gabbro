/-
  File:      core/Core/Ast/Semantik/XKind/Meaning.lean
  Subject:   THE MEANING OF THE EXTENDED PREDICATES (decidable, over memory).

  `XPraedikat.haelt` is the denotation of an extended predicate over a memory
  content function and an environment; `XPraedikat.werteAus` is the Boolean
  evaluation and `werteAus_richtig` ties them. Bound cells are read through an
  updated content function (`Function.update` with the domain value), so no
  substitution function is needed and every form stays first-order. Domains are
  finite lists from the environment, reachability is fuel-bounded, calls are
  named uninterpreted functions: everything is decidable. `XPraedikat.gilt`
  elaborates a predicate into a denotation over a unit state, mirroring
  `Praedikat.gilt`.
-/
module

public import Core.Ast.Semantik.XKind.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- Bounded reachability: `a` reaches `b` in at most `n` link steps. -/
def erreichtSchritte (kanten : Int → Option Int) : Nat → Int → Int → Bool
  | 0, a, b => decide (a = b)
  | n + 1, a, b =>
      decide (a = b) ||
        match kanten a with
        | some c => erreichtSchritte kanten n c b
        | none => false

/-- The meaning of bounded reachability. -/
def erreichtGilt (kanten : Int → Option Int) : Nat → Int → Int → Prop
  | 0, a, b => a = b
  | n + 1, a, b => a = b ∨ ∃ c, kanten a = some c ∧ erreichtGilt kanten n c b

/-- Bounded evaluation agrees with the bounded meaning. -/
theorem erreichtSchritte_richtig (kanten : Int → Option Int) (n : Nat) (a b : Int) :
    erreichtSchritte kanten n a b = true ↔ erreichtGilt kanten n a b := by
  induction n generalizing a with
  | zero =>
    simp only [erreichtSchritte, erreichtGilt, decide_eq_true_eq]
  | succ n ih =>
    simp only [erreichtSchritte, erreichtGilt, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      cases hlink : kanten a with
      | none =>
        simp only [hlink, Bool.false_eq_true, or_false] at h
        exact Or.inl h
      | some c =>
        simp only [hlink] at h
        cases h with
        | inl heq => exact Or.inl heq
        | inr hs => exact Or.inr ⟨c, hlink, (ih c).mp hs⟩
    · intro h
      cases h with
      | inl heq => exact Or.inl heq
      | inr h =>
        obtain ⟨c, hlink, hr⟩ := h
        simp only [hlink]
        exact Or.inr ((ih c).mpr hr)

/-- The domain cells satisfying the body, evaluated under the bound update. -/
def erfuellte (rumpf : XPraedikat) (gebunden : Zelle) (inhalt : Zelle → Int)
    (e : XUmgebung) (zellen : List Zelle) : List Zelle :=
  zellen.filter fun w =>
    rumpf.werteAus (Function.update inhalt gebunden (inhalt w)) e

/-- The values selected by a fold: the value expression over the domain cells
    satisfying the filter, each read under the bound update. -/
def auswahlWerte (filter : XPraedikat) (wert : Ausdruck) (gebunden : Zelle)
    (inhalt : Zelle → Int) (e : XUmgebung) (zellen : List Zelle) : List Int :=
  (zellen.filter fun w =>
    filter.werteAus (Function.update inhalt gebunden (inhalt w)) e).map
    fun w => wert.wert (Function.update inhalt gebunden (inhalt w))

/-- The sum of the selection; an empty selection yields the empty value when
    given, else `0`. -/
def summeMitLeer (werte : List Int) (leer : Option Ausdruck)
    (inhalt : Zelle → Int) : Int :=
  match werte, leer with
  | [], some d => d.wert inhalt
  | _, _ => werte.foldl (· + ·) 0

/-- The minimum of the selection; an empty selection yields the empty value
    when given, else nothing. -/
def kleinsterMitLeer (werte : List Int) (leer : Option Ausdruck)
    (inhalt : Zelle → Int) : Option Int :=
  match werte.foldl (fun acc v => some (match acc with | none => v | some m => min m v)) none,
    leer with
  | some m, _ => some m
  | none, some d => some (d.wert inhalt)
  | none, none => none

/-- The maximum of the selection, with the same empty-selection rule. -/
def groessterMitLeer (werte : List Int) (leer : Option Ausdruck)
    (inhalt : Zelle → Int) : Option Int :=
  match werte.foldl (fun acc v => some (match acc with | none => v | some m => max m v)) none,
    leer with
  | some m, _ => some m
  | none, some d => some (d.wert inhalt)
  | none, none => none

/-- The meaning of an extended predicate over a memory content function. -/
def XPraedikat.haelt : XPraedikat → (Zelle → Int) → XUmgebung → Prop
  | .atom q, f, _ => q.haelt f
  | .alle bereich gebunden rumpf, f, e =>
      ∀ w ∈ e.zellen bereich,
        rumpf.haelt (Function.update f gebunden (f w)) e
  | .existiert bereich gebunden rumpf, f, e =>
      ∃ w ∈ e.zellen bereich,
        rumpf.haelt (Function.update f gebunden (f w)) e
  | .zaehlt bereich gebunden rumpf erwartet, f, e =>
      ((erfuellte rumpf gebunden f e (e.zellen bereich)).length : Int) =
        erwartet.wert f
  | .enthaelt element bereich gebunden, f, e =>
      ∃ w ∈ e.zellen bereich,
        element.wert (Function.update f gebunden (f w)) = f w
  | .erreicht von bis feld schranke, f, e =>
      erreichtGilt (e.kanten feld) schranke (von.wert f) (bis.wert f)
  | .folgt a b, f, e => a.haelt f e → b.haelt f e
  | .ruft ort argumente, f, e =>
      e.ruf ort (argumente.map fun a => a.wert f) = true
  | .markiert _ wert, f, e => wert.haelt f e
  | .erzeugt spezifikation nutzlast, f, e =>
      e.erzeugt spezifikation (nutzlast.wert f) = true
  | .setztEin aufrufender schreibweisen argumente, f, e =>
      e.einsatz aufrufender schreibweisen (argumente.map fun a => a.wert f) =
        true
  | .faltetAdd bereich gebunden filter wert leer erwartet, f, e =>
      summeMitLeer (auswahlWerte filter wert gebunden f e (e.zellen bereich))
        leer f = erwartet.wert f
  | .faltetMin bereich gebunden filter wert leer erwartet, f, e =>
      kleinsterMitLeer (auswahlWerte filter wert gebunden f e (e.zellen bereich))
        leer f = some (erwartet.wert f)
  | .faltetMax bereich gebunden filter wert leer erwartet, f, e =>
      groessterMitLeer (auswahlWerte filter wert gebunden f e (e.zellen bereich))
        leer f = some (erwartet.wert f)
  | .faltetUnd bereich gebunden filter wert, f, e =>
      ∀ w ∈ e.zellen bereich,
        filter.haelt (Function.update f gebunden (f w)) e →
          wert.haelt (Function.update f gebunden (f w)) e
  | .faltetOder bereich gebunden filter wert, f, e =>
      ∃ w ∈ e.zellen bereich,
        filter.haelt (Function.update f gebunden (f w)) e ∧
          wert.haelt (Function.update f gebunden (f w)) e

/-- Decidable evaluation of an extended predicate. -/
def XPraedikat.werteAus : XPraedikat → (Zelle → Int) → XUmgebung → Bool
  | .atom q, f, _ => q.werteAus f
  | .alle bereich gebunden rumpf, f, e =>
      (e.zellen bereich).all fun w =>
        rumpf.werteAus (Function.update f gebunden (f w)) e
  | .existiert bereich gebunden rumpf, f, e =>
      (e.zellen bereich).any fun w =>
        rumpf.werteAus (Function.update f gebunden (f w)) e
  | .zaehlt bereich gebunden rumpf erwartet, f, e =>
      decide (((erfuellte rumpf gebunden f e (e.zellen bereich)).length : Int) =
        erwartet.wert f)
  | .enthaelt element bereich gebunden, f, e =>
      (e.zellen bereich).any fun w =>
        decide (element.wert (Function.update f gebunden (f w)) = f w)
  | .erreicht von bis feld schranke, f, e =>
      erreichtSchritte (e.kanten feld) schranke (von.wert f) (bis.wert f)
  | .folgt a b, f, e => (!a.werteAus f e) || b.werteAus f e
  | .ruft ort argumente, f, e =>
      e.ruf ort (argumente.map fun a => a.wert f)
  | .markiert _ wert, f, e => wert.werteAus f e
  | .erzeugt spezifikation nutzlast, f, e =>
      e.erzeugt spezifikation (nutzlast.wert f)
  | .setztEin aufrufender schreibweisen argumente, f, e =>
      e.einsatz aufrufender schreibweisen (argumente.map fun a => a.wert f)
  | .faltetAdd bereich gebunden filter wert leer erwartet, f, e =>
      decide (summeMitLeer
        (auswahlWerte filter wert gebunden f e (e.zellen bereich)) leer f =
        erwartet.wert f)
  | .faltetMin bereich gebunden filter wert leer erwartet, f, e =>
      decide (kleinsterMitLeer
        (auswahlWerte filter wert gebunden f e (e.zellen bereich)) leer f =
        some (erwartet.wert f))
  | .faltetMax bereich gebunden filter wert leer erwartet, f, e =>
      decide (groessterMitLeer
        (auswahlWerte filter wert gebunden f e (e.zellen bereich)) leer f =
        some (erwartet.wert f))
  | .faltetUnd bereich gebunden filter wert, f, e =>
      (e.zellen bereich).all fun w =>
        (!filter.werteAus (Function.update f gebunden (f w)) e) ||
          wert.werteAus (Function.update f gebunden (f w)) e
  | .faltetOder bereich gebunden filter wert, f, e =>
      (e.zellen bereich).any fun w =>
        filter.werteAus (Function.update f gebunden (f w)) e &&
          wert.werteAus (Function.update f gebunden (f w)) e

/-- Two Booleans agreeing on truth are equal. -/
theorem bool_gleich_von_gleich_wahr (a b : Bool) (h : a = true ↔ b = true) :
    a = b := by
  cases a with
  | true =>
    cases b with
    | true => rfl
    | false => simp_all
  | false =>
    cases b with
    | true => simp_all
    | false => rfl

/-- The selected values read through the meaning instead of the evaluation:
    the filter agrees, so the value lists agree. -/
theorem auswahlWerte_haelt (filter : XPraedikat) (wert : Ausdruck)
    (gebunden : Zelle) (f : Zelle → Int) (e : XUmgebung) (zellen : List Zelle)
    (hfilter : ∀ w ∈ zellen,
      filter.werteAus (Function.update f gebunden (f w)) e = true ↔
        filter.haelt (Function.update f gebunden (f w)) e) :
    auswahlWerte filter wert gebunden f e zellen =
      (zellen.filter fun w =>
        decide (filter.haelt (Function.update f gebunden (f w)) e)).map
        fun w => wert.wert (Function.update f gebunden (f w)) := by
  unfold auswahlWerte
  have hcongr : ∀ w ∈ zellen,
      (filter.werteAus (Function.update f gebunden (f w)) e) =
        decide (filter.haelt (Function.update f gebunden (f w)) e) := by
    intro w hmem
    exact bool_gleich_von_gleich_wahr _ _ ((hfilter w hmem).trans decide_eq_true_eq.symm)
  rw [List.filter_congr hcongr]

/-- Evaluation agrees with the meaning. -/
theorem XPraedikat.werteAus_richtig (q : XPraedikat) :
    ∀ (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ↔ q.haelt f e := by
  induction q with
  | atom q =>
    intro f _
    exact Praedikat.werteAus_richtig q f
  | alle bereich gebunden rumpf ih =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt, List.all_eq_true]
    constructor
    · intro h w hmem
      exact (ih _ _).mp (h w hmem)
    · intro h w hmem
      exact (ih _ _).mpr (h w hmem)
  | existiert bereich gebunden rumpf ih =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt, List.any_eq_true]
    constructor
    · intro h
      obtain ⟨w, hmem, hw⟩ := h
      exact ⟨w, hmem, (ih _ _).mp hw⟩
    · intro h
      obtain ⟨w, hmem, hw⟩ := h
      exact ⟨w, hmem, (ih _ _).mpr hw⟩
  | zaehlt bereich gebunden rumpf erwartet ih =>
    intro f e
    have hfilter : erfuellte rumpf gebunden f e (e.zellen bereich) =
        (e.zellen bereich).filter fun w =>
          decide (rumpf.haelt (Function.update f gebunden (f w)) e) := by
      unfold erfuellte
      exact List.filter_congr fun w _ =>
        bool_gleich_von_gleich_wahr _ _ (((ih _ _).trans decide_eq_true_eq.symm))
    simp only [XPraedikat.werteAus, XPraedikat.haelt, decide_eq_true_eq, hfilter]
  | enthaelt element bereich gebunden =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt, List.any_eq_true, decide_eq_true_eq]
  | erreicht von bis feld schranke =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt]
    exact erreichtSchritte_richtig _ _ _ _
  | folgt a b iha ihb =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt]
    constructor
    · intro h ha
      have haw : a.werteAus f e = true := (iha f e).mpr ha
      simp only [haw, Bool.not_true, Bool.false_or] at h
      exact (ihb f e).mp h
    · intro h
      cases hb : a.werteAus f e with
      | true =>
        have ha : a.haelt f e := (iha f e).mp hb
        have hbb : b.werteAus f e = true := (ihb f e).mpr (h ha)
        simp only [hb, Bool.not_true, Bool.false_or, hbb]
      | false =>
        simp only [hb, Bool.not_false, Bool.true_or]
  | ruft ort argumente =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt]
  | markiert markierung wert ih =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt]
    exact ih f e
  | erzeugt spezifikation nutzlast =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt]
  | setztEin aufrufender schreibweisen argumente =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt]
  | faltetAdd bereich gebunden filter wert leer erwartet ih =>
    intro f e
    have hfilter := auswahlWerte_haelt filter wert gebunden f e
      (e.zellen bereich) (fun w _ => ih _ _)
    simp only [XPraedikat.werteAus, XPraedikat.haelt, decide_eq_true_eq, hfilter]
  | faltetMin bereich gebunden filter wert leer erwartet ih =>
    intro f e
    have hfilter := auswahlWerte_haelt filter wert gebunden f e
      (e.zellen bereich) (fun w _ => ih _ _)
    simp only [XPraedikat.werteAus, XPraedikat.haelt, decide_eq_true_eq, hfilter]
  | faltetMax bereich gebunden filter wert leer erwartet ih =>
    intro f e
    have hfilter := auswahlWerte_haelt filter wert gebunden f e
      (e.zellen bereich) (fun w _ => ih _ _)
    simp only [XPraedikat.werteAus, XPraedikat.haelt, decide_eq_true_eq, hfilter]
  | faltetUnd bereich gebunden filter wert ihf ihv =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt, List.all_eq_true]
    constructor
    · intro h w hmem hfil
      have hfiw : filter.werteAus (Function.update f gebunden (f w)) e = true :=
        (ihf _ _).mpr hfil
      have hw := h w hmem
      simp only [hfiw, Bool.not_true, Bool.false_or] at hw
      exact (ihv _ _).mp hw
    · intro h w hmem
      cases hf : filter.werteAus (Function.update f gebunden (f w)) e with
      | true =>
        have hfi : filter.haelt (Function.update f gebunden (f w)) e :=
          (ihf _ _).mp hf
        have hwt : wert.werteAus (Function.update f gebunden (f w)) e = true :=
          (ihv _ _).mpr (h w hmem hfi)
        simp only [hf, Bool.not_true, Bool.false_or, hwt]
      | false =>
        simp only [hf, Bool.not_false, Bool.true_or]
  | faltetOder bereich gebunden filter wert ihf ihv =>
    intro f e
    simp only [XPraedikat.werteAus, XPraedikat.haelt, List.any_eq_true]
    constructor
    · intro h
      obtain ⟨w, hmem, hw⟩ := h
      simp only [Bool.and_eq_true] at hw
      obtain ⟨hfil, hval⟩ := hw
      exact ⟨w, hmem, (ihf _ _).mp hfil, (ihv _ _).mp hval⟩
    · intro h
      obtain ⟨w, hmem, hfil, hval⟩ := h
      exact ⟨w, hmem, by
        simp only [Bool.and_eq_true]
        exact ⟨(ihf _ _).mpr hfil, (ihv _ _).mpr hval⟩⟩

/-- The denotation over a unit state: the predicate holds of the unit's memory
    content, mirroring `Praedikat.gilt`. -/
def XPraedikat.gilt (q : XPraedikat) (s : Zustand) (e : XUmgebung) : Prop :=
  q.haelt s.initial e

end Gabbro.Core.Ast.Semantik
