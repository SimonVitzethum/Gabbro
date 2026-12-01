/-
  File:      core/Core/Ast/Semantik/XKind/Proofs.lean
  Subject:   THE DUTIES OF THE EXTENDED PREDICATES (elaboration and checking).

  Two of the fifteen constructors are sugar with a proved elaboration:
  `folgt` over embedded atoms is `oder` over `nicht` (`FolgtElaboriertAussage`),
  and `enthaelt` is `existiert` with an equality body
  (`EnthaeltElaboriertAussage`). The checker decides the loader premise
  (`pruefeStartX`) and the preservation premise per command
  (`pruefeBefehlErhaltX`, instantiated with the written footprint, exactly as
  `Praedikat.pruefeBefehlErhalt` is instantiated with
  `Befehl.schreibtMoeglich`); both agree with the meaning. Every constructor
  carries its joint-satisfiability lemma (`…ErfuellbarAussage`): a closed
  instance whose evaluation is `true` and whose meaning holds, so no form is
  vacuous and no premise bundle is contradictory. The string literal and the
  ordered array literal need no predicate constructor: they are the existing
  values `Expr.textLiteral` and `Expr.arrayValue` with complete registry
  entries (`textLiteralEntry`, `arrayValueEntry`); only the surface wrapper
  `SExpr.ext` is still open and belongs to the expression slice.
-/
module

public import Core.Ast.Semantik.XKind.Stabil

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- Implication over embedded atoms is disjunction over negation. -/
theorem FolgtElaboriertAussage (a b : Praedikat) :
    ∀ (f : Zelle → Int) (e : XUmgebung),
      (XPraedikat.folgt (XPraedikat.atom a) (XPraedikat.atom b)).haelt f e ↔
        (Praedikat.oder (Praedikat.nicht a) b).haelt f := by
  intro f e
  show (a.haelt f e → b.haelt f e) ↔ (Praedikat.oder (Praedikat.nicht a) b).haelt f
  simp only [Praedikat.haelt]
  constructor
  · intro h
    by_cases ha : a.haelt f
    · exact Or.inr (h ha)
    · exact Or.inl ha
  · intro h ha
    cases h with
    | inl hna => exact (hna ha).elim
    | inr hb => exact hb

/-- Membership is existence with an equality body. -/
theorem EnthaeltElaboriertAussage (element : Ausdruck) (bereich : XBereich)
    (gebunden : Zelle) :
    ∀ (f : Zelle → Int) (e : XUmgebung),
      (XPraedikat.enthaelt element bereich gebunden).haelt f e ↔
        (XPraedikat.existiert bereich gebunden
          (XPraedikat.atom
            (Praedikat.vgl Vergleich.eq element (Ausdruck.zelle gebunden)))).haelt
          f e := by
  intro f e
  have hupd : ∀ w : Zelle, Function.update f gebunden (f w) gebunden = f w :=
    fun w => Function.update_self _ _ _
  show (∃ w ∈ e.zellen bereich,
      element.wert (Function.update f gebunden (f w)) = f w) ↔
    ∃ w ∈ e.zellen bereich,
      element.wert (Function.update f gebunden (f w)) =
        Function.update f gebunden (f w) gebunden
  constructor
  · intro h
    obtain ⟨w, hmem, hw⟩ := h
    exact ⟨w, hmem, by rw [hupd w]; exact hw⟩
  · intro h
    obtain ⟨w, hmem, hw⟩ := h
    exact ⟨w, hmem, by rw [hupd w] at hw; exact hw⟩

/-- The checker decides the loader premise on a memory content. -/
def pruefeStartX (inhalt : Zelle → Int) (e : XUmgebung)
    (qs : List XPraedikat) : Bool :=
  qs.all fun q => q.werteAus inhalt e

/-- The loader check agrees with the meaning. -/
theorem pruefeStartX_richtig (inhalt : Zelle → Int) (e : XUmgebung)
    (qs : List XPraedikat) :
    pruefeStartX inhalt e qs = true ↔ ∀ q ∈ qs, q.haelt inhalt e := by
  simp only [pruefeStartX, List.all_eq_true, XPraedikat.werteAus_richtig]

/-- The checker decides preservation per command: accept iff the written cells
    (instantiated with the command footprint, as `Praedikat.pruefeBefehlErhalt`
    is instantiated with `Befehl.schreibtMoeglich`) hit no observed cell of any
    declared predicate. -/
def pruefeBefehlErhaltX (qs : List XPraedikat) (e : XUmgebung)
    (schreibt : Zelle → Bool) : Bool :=
  qs.all fun q =>
    (q.beobachtet e).all fun z => decide (schreibt z = false)

/-- An accepted command writes no cell observed by the checked predicates. -/
theorem pruefeBefehlErhaltX_richtig (qs : List XPraedikat) (e : XUmgebung)
    (schreibt : Zelle → Bool) (q : XPraedikat) (hmem : q ∈ qs)
    (ok : pruefeBefehlErhaltX qs e schreibt = true) (z : Zelle)
    (hm : z ∈ q.beobachtet e) : schreibt z = false := by
  simp only [pruefeBefehlErhaltX, List.all_eq_true] at ok
  have hdec := ok q hmem z hm
  exact decide_eq_true_eq.mp hdec

/-- The shared singleton domain of the satisfiability witnesses. -/
def witnessUmgebung : XUmgebung :=
  { XUmgebung.leer with zellen := fun
    | .plaetze "T" => [Zelle.region 0 0]
    | _ => [] }

/-- Inventory key `surface.XKind.all`: jointly satisfiable. -/
theorem AlleErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.alle (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0))),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.any`: jointly satisfiable. -/
theorem ExistiertErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.existiert (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0))),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.count`: jointly satisfiable. -/
theorem ZaehltErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.zaehlt (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq
      (Ausdruck.zelle (.region 0 0)) (Ausdruck.konst 0)))
    (Ausdruck.konst 1),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.mem`: jointly satisfiable. -/
theorem EnthaeltErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.enthaelt (Ausdruck.konst 0) (.plaetze "T") (.region 0 0),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.reach`: jointly satisfiable (reflexive step). -/
theorem ErreichtErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.erreicht (Ausdruck.konst 5) (Ausdruck.konst 5) "f" 0,
    fun _ => 0, XUmgebung.leer, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.imp`: jointly satisfiable. -/
theorem FolgtErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.folgt
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 1)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0))),
    fun _ => 0, XUmgebung.leer, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.call`: jointly satisfiable. -/
theorem RuftErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.ruft "p" [Ausdruck.konst 1], fun _ => 0,
    { XUmgebung.leer with ruf := fun
      | "p", [1] => true
      | _, _ => false },
    rfl, (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.label`: jointly satisfiable. -/
theorem MarkiertErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.markiert "x"
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0))),
    fun _ => 0, XUmgebung.leer, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.dyn`: jointly satisfiable. -/
theorem ErzeugtErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.erzeugt "s" (Ausdruck.konst 2), fun _ => 0,
    { XUmgebung.leer with erzeugt := fun
      | "s", 2 => true
      | _, _ => false },
    rfl, (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.instantiate`: jointly satisfiable. -/
theorem SetztEinErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.setztEin "c" ["u8"] [Ausdruck.konst 3], fun _ => 0,
    { XUmgebung.leer with einsatz := fun
      | "c", ["u8"], [3] => true
      | _, _, _ => false },
    rfl, (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.foldAdd`: jointly satisfiable. -/
theorem FaltetAddErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.faltetAdd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 2),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.foldMin`: jointly satisfiable. -/
theorem FaltetMinErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.faltetMin (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 2),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.foldMax`: jointly satisfiable. -/
theorem FaltetMaxErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.faltetMax (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (Ausdruck.konst 2) none (Ausdruck.konst 2),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.foldAnd`: jointly satisfiable. -/
theorem FaltetUndErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.faltetUnd (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0))),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

/-- Inventory key `surface.XKind.foldOr`: jointly satisfiable. -/
theorem FaltetOderErfuellbarAussage :
    ∃ (q : XPraedikat) (f : Zelle → Int) (e : XUmgebung),
      q.werteAus f e = true ∧ q.haelt f e := by
  exact ⟨XPraedikat.faltetOder (.plaetze "T") (.region 0 0)
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0)))
    (XPraedikat.atom (Praedikat.vgl Vergleich.eq (Ausdruck.konst 0) (Ausdruck.konst 0))),
    fun _ => 0, witnessUmgebung, rfl,
    (XPraedikat.werteAus_richtig _ _ _).mp rfl⟩

end Gabbro.Core.Ast.Semantik
