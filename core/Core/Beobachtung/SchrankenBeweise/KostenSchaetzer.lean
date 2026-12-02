/- The finite cost line bounds a context's own ticks per invocation and per
   crash-free entry segment. The estimate uses the pinned instruction costs.
   Each table layer evaluates every function with the preceding layer as its
   call oracle. A successful prologue consumes one activation of the named
   function, bounded by its decreases interval. The base layer charges the
   prologue of the final attempted, rejected re-entry. -/
module

public import Core.Beobachtung.SchrankenBeweise.SchrankenSpielraum
public import Core.Beobachtung.SchrankenBeweise.BindungOffen
public import Core.Beobachtung.SchrankenBeweise.Kosten.AsyncSchleife
public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Semantik.Runtime.Klasse.Kosten
public import Core.Ast.Declaration.Types

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- Per-function costs. A caller-supplied table may be checked against the
    estimator's table. Only estimates computed from the program are used. -/
abbrev KostenTabelle := List (Identifier × Nat)

def KostenTabelle.lookup (tab : KostenTabelle) (name : Identifier) : Option Nat :=
  (tab.find? (fun p => p.1.val == name.val)).map Prod.snd

def befehlKosten (b : Befehl) : Nat := b.klasse.kostenZeile.kosten

/-- The cost of an elaborated fragment under the pinned class rows. -/
def fragmentKosten (p : Fragment) : Nat :=
  p.code.foldl (fun acc b => acc + befehlKosten b) 0

/-- The static trip bound of a `whileBounded` loop: the upper endpoint of the
    static bound expression, which the bound value never exceeds. -/
def boundSchranke {scope : Scope} {lo hi : Int} (bound : Expr scope (.int lo hi)) : Nat :=
  (SchleifenGrenze.whileBounded bound).paesse

/-- The static trip bound of a `forRange` loop: the static span between the
    lowest possible start and the highest possible end, clamped at zero. -/
def forSchranke {scope : Scope} {low lowHi highLo high : Int}
    (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high)) : Nat :=
  (SchleifenGrenze.forRange lo hi).paesse

mutual

/-- The structural core of the estimator: the cost bound of one invocation of a
    statement, with calls resolved by the oracle. The oracle takes the callee
    name and the call-site cost (arguments and the call instruction) and returns
    the whole call cost. Loops multiply the body estimator by the static trip
    bound; `forever` has no bound and is refused. -/
def schaetzeStmt
    (oracle : Identifier → Nat → Option Nat) :
    Stmt result before after → Option Nat
  | .whileBounded condition bound _ _ _ body => do
    let b ← schaetzeBracedBlock oracle body
    let kl := Wirkungsklasse.lokal.kostenZeile.kosten
    let econd := fragmentKosten (expr 0 condition)
    let ebound := fragmentKosten (expr 0 bound)
    let trips := boundSchranke bound
    some (ebound + kl + (trips + 1) * (econd + kl) + trips * (b + kl))
  | .forRange _ _ lo hi _ _ body => do
    let b ← schaetzeBracedBlock oracle body
    let kl := Wirkungsklasse.lokal.kostenZeile.kosten
    let elo := fragmentKosten (expr 0 lo)
    let ehi := fragmentKosten (expr 1 hi)
    let trips := forSchranke lo hi
    some (elo + ehi + kl + (trips + 1) * kl + trips * (b + kl) + kl)
  | .ite condition yes no => do
    let y ← schaetzeBracedBlock oracle yes
    let n ← schaetzeBracedBlock oracle no
    let kl := Wirkungsklasse.lokal.kostenZeile.kosten
    some (fragmentKosten (expr 0 condition) + kl + y + kl + n)
  | .variantMatch value arms => do
    let a ← schaetzeArme oracle arms
    let kl := Wirkungsklasse.lokal.kostenZeile.kosten
    some (fragmentKosten (expr 0 value) + kl + a)
  | .directCall call =>
    oracle call.name (fragmentKosten (callCode call none))
  | .bindDirect _ _ written _ call =>
    oracle call.name (fragmentKosten (callCode call (some written.type)))
  | .forever _ _ => none
  | s => some (fragmentKosten (stmt s))

def schaetzeBlock
    (oracle : Identifier → Nat → Option Nat) :
    Block result before after → Option Nat
  | .done => some 0
  | .step first rest => do
    let a ← schaetzeStmt oracle first
    let b ← schaetzeBlock oracle rest
    some (a + b)

def schaetzeBracedBlock
    (oracle : Identifier → Nat → Option Nat) :
    BracedBlock result before → Option Nat
  | .braces body => do
    let b ← schaetzeBlock oracle body
    some (b + Wirkungsklasse.lokal.kostenZeile.kosten)

def schaetzeArme
    (oracle : Identifier → Nat → Option Nat) :
    VariantArms result scope allowWildcard labels payloads → Option Nat
  | .done => some 0
  | .nullary _ _ body rest => do
    let a ← schaetzeBracedBlock oracle body
    let b ← schaetzeArme oracle rest
    some (a + befehlKosten (.springe 1) + b)
  | .payload _ _ _ body rest => do
    let a ← schaetzeBracedBlock oracle body
    let b ← schaetzeArme oracle rest
    some (a + befehlKosten (.blockEnde 1) + befehlKosten (.springe 1) + b)
  | .wildcard body _ _ => schaetzeBracedBlock oracle body

end

/-- The function body and its optional measure, indexed by the same scope. -/
structure FunktionsKern where
  koerper : Σ scope : Scope, Σ result : Option (Ty .value), BracedBlock result scope
  mass : Option (Measure koerper.1)

def FunktionsKern.massIntervall (kern : FunktionsKern) : Option (Int × Int) :=
  kern.mass.map (fun m => (m.lo, m.hi))

def FunktionsKern.prologKosten (kern : FunktionsKern) : Nat :=
  fragmentKosten (measurePrologue kern.mass)

/-- The `decreases` span of a measure: values stay inside the interval, so a
    strictly decreasing chain can make at most this many decreases. -/
def massSpanne (intervall : Int × Int) : Nat :=
  (intervall.2 - intervall.1).toNat

/-- Function lookup by name over the unit body. -/
def findeKern : UnitBody before after → Identifier → Option FunktionsKern
  | .done, _ => none
  | .step (.function name _ _ _ _ decreases body _ _ _ _) next, want =>
    if name.val == want.val then
      some ⟨⟨_, _, body⟩, decreases⟩
    else findeKern next want
  | .step _ next, want => findeKern next want

/-- The names of all functions declared by a unit body. -/
def alleFunktionen : UnitBody before after → List Identifier
  | .done => []
  | .step (.function name _ _ _ _ _ _ _ _ _ _) next => name :: alleFunktionen next
  | .step _ next => alleFunktionen next

/-- Every synchronous source definition contributes its name to the elaborated header table. -/
theorem alleFunktionen_sublist (body : UnitBody before after) :
    List.Sublist ((alleFunktionen body).map Subtype.val) (unitBody body).funktionsnamen := by
  induction body with
  | done => exact List.Sublist.slnil
  | step first rest ih =>
    rw [unitBody, Fragment.funktionsnamen_anhaengen]
    cases first <;> simp only [alleFunktionen]
    case function name ordinary parameters result valid decreases body distinct returns effects vertrag =>
      let code := functionCode result decreases body
      let header := Fragment.einzel (functionInstruction _ name parameters result decreases.isSome code
        (declaredEffects effects))
      change List.Sublist (name.val :: (alleFunktionen rest).map (fun fn => fn.val))
        ((header.anhaengen code).funktionsnamen ++ (unitBody rest).funktionsnamen)
      have names : (header.anhaengen code).funktionsnamen = name.val :: code.funktionsnamen :=
        Fragment.funktionsnamen_anhaengen header code
      rw [names]
      exact List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _))
    all_goals exact ih.trans (List.sublist_append_right _ _)

/-- The local rule provides the uniqueness needed by the source measure lookup. -/
theorem akzeptiert_alleFunktionen_nodup (P : Plattform) (u : UnitMitSchranken)
    (accepted : Akzeptiert (einheitMitSchranken P u)) :
    ((alleFunktionen u.baum.2).map Subtype.val).Nodup := by
  have names : (programm u.baum).funktionsnamen.Nodup := akzeptiert_funktionsnamen accepted
  rw [programm, Fragment.funktionsnamen_anhaengen, Fragment.funktionsnamen_anhaengen] at names
  exact List.Nodup.sublist ((alleFunktionen_sublist u.baum.2).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))) names

/-- Definitions are retained in source order, as in the top-level program.
    The finite line refuses duplicate names before using this table. -/
def funktionsKerne : UnitBody before after → List (Identifier × FunktionsKern)
  | .done => []
  | .step (.function name _ _ _ _ decreases body _ _ _ _) next =>
    (name, ⟨⟨_, _, body⟩, decreases⟩) :: funktionsKerne next
  | .step _ next => funktionsKerne next

/-- Maximum number of simultaneously entered activations that can execute
    their bodies. An unmeasured function refuses re-entry. A measured
    function can enter at each value of its interval at most once along the
    active call stack. -/
def FunktionsKern.aktivierungen (kern : FunktionsKern) : Nat :=
  (kern.massIntervall.map massSpanne).getD 0 + 1

/-- Compute the per-function table for one more activation. All call sites
    consult the previous computed layer, including calls in branches and
    repeated calls in the same body. -/
def schaetzeAufrufebene (kerne : List (Identifier × FunktionsKern))
    (inner : KostenTabelle) : Option KostenTabelle :=
  kerne.mapM fun (name, kern) => do
    let body ← schaetzeBracedBlock (fun callee site => (inner.lookup callee).map (site + ·))
      kern.koerper.2.2
    pure (name, kern.prologKosten + body + befehlKosten .rueckVoid)

/-- Compute successive depth bounds. Equal costs at consecutive layers are a
    fixed point because every layer retains the same names in the same order. -/
def schaetzeEbenen (kerne : List (Identifier × FunktionsKern)) :
    Nat → KostenTabelle → Option KostenTabelle
  | 0, inner => some inner
  | n + 1, inner => do
    let outer ← schaetzeAufrufebene kerne inner
    if outer.map Prod.snd == inner.map Prod.snd then some outer
    else schaetzeEbenen kerne n outer

/-- Derive the table from the program. At depth zero only the prologue of an
    attempted entry can run. The recursion limit counts body activations. -/
def berechneKostenTabelle (u : Ast.Unit) : Option KostenTabelle :=
  if unitHasAsyncLoop u.2 then none else
    do
      let kerne := funktionsKerne u.2
      if (kerne.map (fun entry => entry.1.val)).Nodup then
        let depth := kerne.foldl (fun acc (_, kern) => acc + kern.aktivierungen) 0
        let prolog := kerne.map (fun (name, kern) => (name, kern.prologKosten))
        schaetzeEbenen kerne depth prolog
      else none

/-- A function declaration executes its header and skips its body. Other
    declarations execute their elaborated fragments. -/
def schaetzeDekl : Decl before after → Nat
  | .function _ _ _ _ _ _ _ _ _ _ _ => Wirkungsklasse.lokal.kostenZeile.kosten
  | d => fragmentKosten (decl d)

def summeDeklarationen : UnitBody before after → Nat
  | .done => 0
  | .step first rest => schaetzeDekl first + summeDeklarationen rest

/-- Cost of the loader code, including entry dispatch, the whole main
    invocation and the final instruction after it returns. -/
def schaetzeEintritt (tab : KostenTabelle) (u : Ast.Unit) : Option Nat := do
  let main ← tab.lookup mainName
  pure (summeDeklarationen u.2 + befehlKosten (.starte mainName) + main + befehlKosten .ende)

/-- A mismatching confirming read consumes a tick without advancing the
    instruction pointer. It has no source-level retry bound. -/
def endlicherBefehl : Befehl → Bool
  | .zugriff (.erwarte ..) => false
  | _ => true

/-- Rows and table entries supplied at the statement interface are checked
    against the pinned costs and the computed table. They cannot lower or
    raise the estimator's result. The empty proposed table supplies no claims. -/
def schaetzeEinheit (z : Wirkungsklasse → KlassenKostenzeile) (tab : KostenTabelle)
    (u : Ast.Unit) : Option Nat := do
  if (programm u).code.all (fun b => endlicherBefehl b && ((z b.klasse).kosten == befehlKosten b)) then
    let derived ← berechneKostenTabelle u
    if tab.all (fun (name, cost) => derived.lookup name == some cost) then
      let entry ← schaetzeEintritt derived u
      pure (max entry (derived.foldl (fun acc (_, cost) => max acc cost) 0))
    else none
  else none

theorem schaetzeEinheit_gepruefteBefehle {z : Wirkungsklasse → KlassenKostenzeile}
    {tab : KostenTabelle} {u : Ast.Unit} {E : Nat} (estimate : schaetzeEinheit z tab u = some E)
    {b : Befehl} (present : b ∈ (programm u).code) :
    endlicherBefehl b = true ∧ (z b.klasse).kosten = befehlKosten b := by
  unfold schaetzeEinheit at estimate
  split at estimate
  · rename_i prueft
    have valid := Bool.and_eq_true_iff.mp (List.all_eq_true.mp prueft b present)
    exact ⟨valid.1, beq_iff_eq.mp valid.2⟩
  · cases estimate

/-- A successful estimate is unchanged when the caller supplies only the
    pinned rows and makes no claims about the table. -/
theorem schaetzeEinheit_ohneVorgaben {z : Wirkungsklasse → KlassenKostenzeile}
    {tab : KostenTabelle} {u : Ast.Unit} {E : Nat} (estimate : schaetzeEinheit z tab u = some E) :
    schaetzeEinheit Wirkungsklasse.kostenZeile [] u = some E := by
  have canonical : (programm u).code.all (fun b =>
      endlicherBefehl b && (b.klasse.kostenZeile.kosten == befehlKosten b)) = true := by
    apply List.all_eq_true.mpr
    intro b present
    have checks := (schaetzeEinheit_gepruefteBefehle estimate present).1
    simp only [checks, befehlKosten, beq_self_eq_true, Bool.and_self]
  unfold schaetzeEinheit at estimate ⊢
  split at estimate
  · rw [if_pos canonical]
    cases derived : berechneKostenTabelle u with
    | none =>
      rw [derived] at estimate
      cases estimate
    | some table =>
      simp only [derived, Option.bind_eq_bind, Option.bind_some, List.all_nil, if_true] at estimate ⊢
      split at estimate
      · exact estimate
      · cases estimate
  · cases estimate

/-- The decidable checker line for finite cost bounds: the open declaration
    passes exactly as the slack line says; a finite ceiling passes exactly when
    no hold entry is declared and the estimator is defined and below it. Finite
    hold entries stay refused: ownership can span invocations, so no
    per-invocation estimator covers them. -/
def pruefeSchrankenEndlich (u : UnitMitSchranken) (tab : KostenTabelle)
    (z : Wirkungsklasse → KlassenKostenzeile) : Bool :=
  match u.deklaration.kosten with
  | none => pruefeSchrankenSpielraum u.deklaration z
  | some K =>
    u.deklaration.halten.isEmpty &&
      match schaetzeEinheit z tab u.baum with
      | none => false
      | some E => decide (E ≤ K)

/-- **Acceptance with the finite checker line** (`EndlichAkzeptiertAussage`):
    the perfect checker on the elaborated unit and the decidable endliche line.
    The open case is the slack line, so the line only adds refusals where no
    finite bound holds. -/
def EndlichAkzeptiertAussage (P : Katalog.Plattform) (u : UnitMitSchranken)
    (tab : KostenTabelle) (z : Wirkungsklasse → KlassenKostenzeile) : Prop :=
  Akzeptiert (einheitMitSchranken P u) ∧
    pruefeSchrankenEndlich u tab z = true

/-- The new line projects back to the perfect checker. -/
theorem endlichAkzeptiert_projektion (P : Katalog.Plattform) (u : UnitMitSchranken)
    (tab : KostenTabelle) (z : Wirkungsklasse → KlassenKostenzeile) :
    EndlichAkzeptiertAussage P u tab z → Akzeptiert (einheitMitSchranken P u) := by
  intro h
  exact h.1

/-- **The old acceptance stays accepted** (the existing line is a special
    case): whatever passes the slack line passes the endliche line with the
    same guarantees, since the open case is unchanged. -/
theorem endlichAkzeptiert_verstaerkt (P : Katalog.Plattform) (u : UnitMitSchranken)
    (tab : KostenTabelle) (z : Wirkungsklasse → KlassenKostenzeile)
    (h : GebundenAkzeptiertAussage P u) :
    EndlichAkzeptiertAussage P u tab z := by
  obtain ⟨akk, ok⟩ := h
  have h1 : u.deklaration.kosten.isNone = true := (Bool.and_eq_true_iff.mp ok).1
  have h2 : u.deklaration.halten.isEmpty = true := (Bool.and_eq_true_iff.mp ok).2
  cases hk : u.deklaration.kosten with
  | none =>
    refine ⟨akk, ?_⟩
    have hhalten : u.deklaration.halten = [] := by
      cases hh : u.deklaration.halten with
      | nil => rfl
      | cons x xs =>
        rw [hh, List.isEmpty_cons] at h2
        cases h2
    simp only [pruefeSchrankenEndlich, hk, hhalten, pruefeSchrankenSpielraum,
      Option.isNone_none, List.isEmpty_nil, Bool.true_and]
  | some n =>
    rw [hk, Option.isNone_some] at h1
    cases h1

/-- The empty source tree, for the satisfiability witnesses below. -/
private def leerBaum : Ast.Unit := ⟨[], UnitBody.done⟩

/-- Joint satisfiability: the empty declaration passes the endliche line on the
    open leg, and every KH duty of the bound unit closes through the open
    lemmas. No run is constructed. -/
theorem schrankenEndlich_erfuellbar :
    ∃ (P : Katalog.Plattform) (u : UnitMitSchranken) (tab : KostenTabelle)
      (z : Wirkungsklasse → KlassenKostenzeile),
      pruefeSchrankenEndlich u tab z = true ∧
      (∀ f : Befehl, KHRegelPflicht (einheitMitSchranken P u) f) ∧
        KHProtokollPflicht (einheitMitSchranken P u) := by
  refine ⟨Katalog.Plattform.x86_64, ⟨leerBaum, Schrankendeklaration.leer⟩, [],
    Wirkungsklasse.kostenZeile, rfl, ?_, ?_⟩
  · intro f
    exact bindungKHOffen _ _ f rfl rfl
  · exact bindungKHProtokollOffen _ _ rfl rfl

/-- A main that loops forever: the estimator has no bound for it. -/
def endlosBaum : Ast.Unit :=
  ⟨_, UnitBody.step
    (Decl.function mainName mainName_direct [] none
      (by intro t mem; cases mem) none
      (BracedBlock.braces
        (Block.step (Stmt.forever none (BracedBlock.braces Block.done)) Block.done))
      List.nodup_nil (by intro h; cases h) none)
    UnitBody.done⟩

/-- A main with one bounded loop of at most zero passes over a finite ceiling
    that is too tight: five ticks against a ceiling of three. -/
def engerBaum : Ast.Unit :=
  ⟨_, UnitBody.step
    (Decl.function mainName mainName_direct [] none
      (by intro t mem; cases mem) none
      (BracedBlock.braces
        (Block.step
          (Stmt.whileBounded Expr.trueLit (Expr.lit 0) trivial (Int.le_refl 0) mainName
            (BracedBlock.braces Block.done))
          Block.done))
      List.nodup_nil (by intro h; cases h) none)
    UnitBody.done⟩

def engeDeklaration : Schrankendeklaration :=
  ⟨some 3, none, none, [], [], []⟩

/-- Sharpness: an endless loop has no estimator value, and a bounded loop over
    a too-tight finite ceiling is refused by the endliche line. -/
theorem schrankenEndlich_nichtTrivial :
    (∃ (tab : KostenTabelle) (z : Wirkungsklasse → KlassenKostenzeile),
      schaetzeEinheit z tab endlosBaum = none) ∧
    ∃ (u : UnitMitSchranken) (tab : KostenTabelle)
      (z : Wirkungsklasse → KlassenKostenzeile),
      pruefeSchrankenEndlich u tab z = false := by
  refine ⟨⟨[], Wirkungsklasse.kostenZeile, rfl⟩,
    ⟨⟨engerBaum, engeDeklaration⟩, [], Wirkungsklasse.kostenZeile, rfl⟩⟩

end Gabbro.Core.Beobachtung
