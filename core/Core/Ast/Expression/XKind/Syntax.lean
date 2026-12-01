/-
  File:      core/Core/Ast/Expression/XKind/Syntax.lean
  Subject:   THE EXTENDED PREDICATE LANGUAGE (surface XKind forms as model syntax).

  The inventory keys `surface.XKind.*` (`Core/Ast/Inventory/Offen.lean`, 17 entries)
  are the extended predicate forms of the frozen frontend
  (`grammatik/Grammatik/Parser/Expr/Ausdruck/Teil1.lean`, `XKind`): quantifiers,
  counting, membership, reachability, implication, calls, folds and array literals.
  Two of them need no predicate constructor of their own: the string literal
  (`XKind.text`) is the existing value `Expr.textLiteral` and the ordered array
  literal (`XKind.array`) is the existing value `Expr.arrayValue`, both with
  complete registry entries; only the surface wrapper `SExpr.ext` is still open
  (slice w1-forms-expr) and is not rebuilt here. The remaining fifteen forms are
  the constructors of `XPraedikat` below, in the order of `offenEntwurf`, each
  with its English spelling from SYNTAX.md section 5 and the frozen layout.

  Domains name tables (`slots of T`, `elems of T`, `descendants of T`,
  `ancestors of T`, `queue T`, `fields of F`, `threads`, `mappings of R`) without
  any table substrate: `XBereich` carries only the written names. The checker
  instantiates an `XUmgebung` from the table plans; that instantiation is owned
  by the table-substrate slice (w1-forms-substrat) and the declaration slices
  (tables, spec functions, generics), never by this module. Every form is
  decidable relative to an environment: finite explicit extents, fuel-bounded
  reachability, and named uninterpreted functions for calls, producers and
  instantiations (the clause language of PERFECT-MODEL section 2.1 admits
  equality with uninterpreted functions).
-/
module

public import Core.Ast.Semantik.Runtime.Praedikat

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

/-- The eight quantifier domains of SYNTAX.md section 5, as written surface names.
    `plaetze T` is `slots of T`, `elemente T` is `elems of T`, `nachkommen T` is
    `descendants of T`, `vorfahren T` is `ancestors of T`, `warteschlange T` is
    `queue T`, `felder F` is `fields of F`, `faeden` is `threads`,
    `abbildungen R` is `mappings of R`. The extent of each name is supplied by
    the environment; binding the names to table plans is the table-substrate
    slice and is not done here. -/
inductive XBereich where
  | plaetze (tabelle : String)
  | elemente (tabelle : String)
  | nachkommen (tabelle : String)
  | vorfahren (tabelle : String)
  | warteschlange (tabelle : String)
  | felder (pfad : String)
  | faeden
  | abbildungen (wurzel : String)
  deriving DecidableEq, Repr

/-- The instantiation data of the extended predicates. `zellen` gives the finite
    extent of each domain name (the checker reads it from the table plans);
    `kanten` gives the link map of each link-field name (index to index, from
    the field declarations); `ruf`, `erzeugt` and `einsatz` interpret the named
    specification predicates, producers and explicit instantiations (from the
    declared specifications). -/
structure XUmgebung where
  zellen : XBereich → List Zelle
  kanten : String → Int → Option Int
  ruf : String → List Int → Bool
  erzeugt : String → Int → Bool
  einsatz : String → List String → List Int → Bool

/-- The empty environment: every domain is empty, every link is absent, every
    named function answers `false`. It is the witness environment of the
    satisfiability lemmas whose forms need no environment content. -/
def XUmgebung.leer : XUmgebung :=
  ⟨fun _ => [], fun _ _ => none, fun _ _ => false, fun _ _ => false,
    fun _ _ _ => false⟩

/-- The extended invariant predicates: the fifteen open `surface.XKind.*` forms
    that need a predicate constructor (`text` and `array` are carried by the
    existing values `Expr.textLiteral` and `Expr.arrayValue` and are not
    rebuilt). `atom` embeds the existing decidable language. A bound cell is a
    plain cell: the meaning reads the domain through the environment and
    evaluates the body with the bound cell updated to each domain value, so no
    substitution function is needed. -/
inductive XPraedikat where
  /-- The existing decidable predicate over cells and integer constants. -/
  | atom (q : Praedikat)
  /-- Inventory key `surface.XKind.all`. `forall x in D : p`: universal
      quantification over the named domain. -/
  | alle (bereich : XBereich) (gebunden : Zelle) (rumpf : XPraedikat)
  /-- Inventory key `surface.XKind.any`. `exists x in D : p`: existential
      quantification over the named domain. -/
  | existiert (bereich : XBereich) (gebunden : Zelle) (rumpf : XPraedikat)
  /-- Inventory key `surface.XKind.count`. `count x in D : p` equals the written
      expected value: the number of domain elements satisfying the body. The
      bare number-valued use is the expression slice (`SExpr.ext`); only the
      predicate use is carried here. -/
  | zaehlt (bereich : XBereich) (gebunden : Zelle) (rumpf : XPraedikat)
      (erwartet : Ausdruck)
  /-- Inventory key `surface.XKind.mem`. `e in D`: membership in a finite
      domain, sugar for `exists k in D : k == e`. -/
  | enthaelt (element : Ausdruck) (bereich : XBereich) (gebunden : Zelle)
  /-- Inventory key `surface.XKind.reach`. `a reaches b via f`: reachability
      through the named link field in at most `schranke` steps. The surface
      elaborates `schranke` to the table count (SYNTAX.md section 5:
      more steps than slots repeat one); that count comes from the table plan. -/
  | erreicht (von bis : Ausdruck) (feld : String) (schranke : Nat)
  /-- Inventory key `surface.XKind.imp`. `a => b`: implication, sugar for
      `!a || b`. -/
  | folgt (a b : XPraedikat)
  /-- Inventory key `surface.XKind.call`. A call through a place, followed by
      its argument expressions, read as the named specification predicate over
      the argument values. Binding the name to a declared specification is the
      specification-declaration slice and is not done here. -/
  | ruft (ort : String) (argumente : List Ausdruck)
  /-- Inventory key `surface.XKind.label`. One labelled call argument:
      `names = [label]`, `subs = [value]`. Standalone it carries the value. -/
  | markiert (markierung : String) (wert : XPraedikat)
  /-- Inventory key `surface.XKind.dyn`. Producer: `names = [spec]`,
      `subs = [payload]`, read as the named producer over the payload value. -/
  | erzeugt (spezifikation : String) (nutzlast : Ausdruck)
  /-- Inventory key `surface.XKind.instantiate`. Explicit instantiation:
      `names = callee :: argument spellings`, `subs = call arguments`, read as
      the named instantiation over spellings and argument values. -/
  | setztEin (aufrufender : String) (schreibweisen : List String)
      (argumente : List Ausdruck)
  /-- Inventory key `surface.XKind.foldAdd`. The sum of the value expression
      over the domain elements satisfying the filter equals the written
      expected value; an empty selection yields the empty value when given,
      else `0`. Several written domain operands elaborate to nested folds. -/
  | faltetAdd (bereich : XBereich) (gebunden : Zelle) (filter : XPraedikat)
      (wert : Ausdruck) (leer : Option Ausdruck) (erwartet : Ausdruck)
  /-- Inventory key `surface.XKind.foldMin`. The minimum with the same shape;
      an empty selection without an empty value makes the predicate `false`. -/
  | faltetMin (bereich : XBereich) (gebunden : Zelle) (filter : XPraedikat)
      (wert : Ausdruck) (leer : Option Ausdruck) (erwartet : Ausdruck)
  /-- Inventory key `surface.XKind.foldMax`. The maximum with the same shape. -/
  | faltetMax (bereich : XBereich) (gebunden : Zelle) (filter : XPraedikat)
      (wert : Ausdruck) (leer : Option Ausdruck) (erwartet : Ausdruck)
  /-- Inventory key `surface.XKind.foldAnd`. The filtered conjunction over the
      named domain: every selected element satisfies the value predicate. -/
  | faltetUnd (bereich : XBereich) (gebunden : Zelle) (filter wert : XPraedikat)
  /-- Inventory key `surface.XKind.foldOr`. The filtered disjunction over the
      named domain: some selected element satisfies the value predicate. -/
  | faltetOder (bereich : XBereich) (gebunden : Zelle) (filter wert : XPraedikat)
  deriving DecidableEq, Repr

/-- The bound cell removed from an observed list. -/
def ohneGebunden (gebunden : Zelle) (zellen : List Zelle) : List Zelle :=
  zellen.filter fun u => decide (u ≠ gebunden)

/-- The cells a predicate observes: only writes to these cells can break it.
    Domain extents come from the environment, so the extent cells are observed
    wherever the meaning reads domain values through memory. -/
def XPraedikat.beobachtet : XPraedikat → XUmgebung → List Zelle
  | .atom q, _ => q.beobachtet
  | .alle bereich gebunden rumpf, e =>
      e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e)
  | .existiert bereich gebunden rumpf, e =>
      e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e)
  | .zaehlt bereich gebunden rumpf erwartet, e =>
      e.zellen bereich ++ ohneGebunden gebunden (rumpf.beobachtet e) ++
        erwartet.zellen
  | .enthaelt element bereich _, e => element.zellen ++ e.zellen bereich
  | .erreicht von bis _ _, _ => von.zellen ++ bis.zellen
  | .folgt a b, e => a.beobachtet e ++ b.beobachtet e
  | .ruft _ argumente, _ => (argumente.map Ausdruck.zellen).flatten
  | .markiert _ wert, e => wert.beobachtet e
  | .erzeugt _ nutzlast, _ => nutzlast.zellen
  | .setztEin _ _ argumente, _ => (argumente.map Ausdruck.zellen).flatten
  | .faltetAdd bereich gebunden filter wert leer erwartet, e =>
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen
  | .faltetMin bereich gebunden filter wert leer erwartet, e =>
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen
  | .faltetMax bereich gebunden filter wert leer erwartet, e =>
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        wert.zellen ++ (leer.toList.map Ausdruck.zellen).flatten ++ erwartet.zellen
  | .faltetUnd bereich gebunden filter wert, e =>
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        ohneGebunden gebunden (wert.beobachtet e)
  | .faltetOder bereich gebunden filter wert, e =>
      e.zellen bereich ++ ohneGebunden gebunden (filter.beobachtet e) ++
        ohneGebunden gebunden (wert.beobachtet e)

/-- The surface head word of each constructor, in English. -/
def XPraedikat.bezeichner : XPraedikat → String
  | .atom _ => "atom"
  | .alle _ _ _ => "forall"
  | .existiert _ _ _ => "exists"
  | .zaehlt _ _ _ _ => "count"
  | .enthaelt _ _ _ => "in"
  | .erreicht _ _ _ _ => "reaches"
  | .folgt _ _ => "=>"
  | .ruft _ _ => "call"
  | .markiert _ _ => "label"
  | .erzeugt _ _ => "dyn"
  | .setztEin _ _ _ => "instantiate"
  | .faltetAdd _ _ _ _ _ _ => "foldAdd"
  | .faltetMin _ _ _ _ _ _ => "foldMin"
  | .faltetMax _ _ _ _ _ _ => "foldMax"
  | .faltetUnd _ _ _ _ => "foldAnd"
  | .faltetOder _ _ _ _ => "foldOr"

/-- The spelling of a domain in English surface syntax. -/
def XBereich.druck : XBereich → String
  | .plaetze tabelle => "slots of " ++ tabelle
  | .elemente tabelle => "elems of " ++ tabelle
  | .nachkommen tabelle => "descendants of " ++ tabelle
  | .vorfahren tabelle => "ancestors of " ++ tabelle
  | .warteschlange tabelle => "queue " ++ tabelle
  | .felder pfad => "fields of " ++ pfad
  | .faeden => "threads"
  | .abbildungen wurzel => "mappings of " ++ wurzel

/-- A cell rendered for printing. -/
def zeigeZelle : Zelle → String
  | .region slot offset => "r" ++ toString slot ++ "[" ++ toString offset ++ "]"
  | .sperre l => "lock" ++ toString l
  | .aussen => "outside"

/-- The English surface spelling of a predicate (SYNTAX.md section 5). -/
def XPraedikat.druck : XPraedikat → String
  | .atom _ => "atom"
  | .alle bereich gebunden rumpf =>
      "forall " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck ++ " : " ++
        rumpf.druck
  | .existiert bereich gebunden rumpf =>
      "exists " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck ++ " : " ++
        rumpf.druck
  | .zaehlt bereich gebunden rumpf _ =>
      "count " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck ++ " : " ++
        rumpf.druck
  | .enthaelt _ bereich _ => "in " ++ bereich.druck
  | .erreicht _ _ feld _ => "reaches via " ++ feld
  | .folgt a b => a.druck ++ " => " ++ b.druck
  | .ruft ort _ => "call " ++ ort
  | .markiert markierung wert => markierung ++ ": " ++ wert.druck
  | .erzeugt spezifikation _ => "dyn " ++ spezifikation
  | .setztEin aufrufender _ _ => "instantiate " ++ aufrufender
  | .faltetAdd bereich gebunden _ _ _ _ =>
      "foldAdd " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck
  | .faltetMin bereich gebunden _ _ _ _ =>
      "foldMin " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck
  | .faltetMax bereich gebunden _ _ _ _ =>
      "foldMax " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck
  | .faltetUnd bereich gebunden _ _ =>
      "foldAnd " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck
  | .faltetOder bereich gebunden _ _ =>
      "foldOr " ++ zeigeZelle gebunden ++ " in " ++ bereich.druck

end Gabbro.Core.Ast.Semantik
