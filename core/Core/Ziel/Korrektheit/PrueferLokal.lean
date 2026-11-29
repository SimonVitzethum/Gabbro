module

public import Core.Ziel.Korrektheit.PrueferKlauseln
public import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
public import Core.Ast.Declaration.FutureOwnershipSource
public import Core.Beobachtung.Fluss.Beschriftung.Beweise.QuellSprung
public import Core.Ast.Declaration.UnitCalls

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core Ast.Semantik

/-- The frame-only effect classes. Guarded operations may belong to these classes:
    their guards are checked independently of locality. -/
def lokalPruefeBefehl (b : Befehl) : Bool :=
  match b.klasse with
  | .lokal | .ruf | .maskiere | .prioritaet | .sendeUnterbrechung | .leiteLeitung => true
  | _ => false

/-- The executable class test agrees with the model's frame-only predicate. -/
theorem lokalPruefeBefehl_iff (b : Befehl) : lokalPruefeBefehl b = true ↔ b.Privat := by
  unfold lokalPruefeBefehl Befehl.Privat
  cases b.klasse <;> simp only [reduceCtorEq, eq_self, true_or, or_true, false_or, or_false,
    Bool.false_eq_true]

/-- Decide whether the instruction list is in the frame-only fragment. -/
def lokalPruefeCode (code : List Befehl) : Bool :=
  code.all lokalPruefeBefehl

theorem lokalPruefeCode_iff (p : Fragment) :
    lokalPruefeCode p.code = true ↔ ∀ b ∈ p.code, b.Privat := by
  simp only [lokalPruefeCode, List.all_eq_true, lokalPruefeBefehl_iff]

theorem lokalAbstrakt (p : Fragment) (platform : Katalog.Plattform)
    (checked : lokalPruefeCode p.code = true)
    (namen : p.funktionsnamen.Nodup)
    (offen : p.hatGeheimeLokale = false := by rfl) : Annahme.Lokal (p.einheit platform) :=
  p.lokal_rahmen platform ((lokalPruefeCode_iff p).mp checked) offen namen

def lokalPruefeFragment (p : Fragment) : Bool :=
  if p.hatGeheimeLokale then p.pruefeFluss p.quellFlusszeilen else lokalPruefeCode p.code

private theorem quellFluss_privat (p : Fragment) (checked : p.pruefeFluss p.quellFlusszeilen = true) :
    ∀ b ∈ p.code, b.Privat := by
  have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
  intro b member
  obtain ⟨pc, instruction⟩ := List.mem_iff_getElem?.mp member
  exact (flow pc b instruction).privat

theorem lokalPruefeFragment_aus_fluss (p : Fragment)
    (checked : p.pruefeFluss p.quellFlusszeilen = true) : lokalPruefeFragment p = true := by
  unfold lokalPruefeFragment
  split
  · exact checked
  · exact (lokalPruefeCode_iff p).mpr (quellFluss_privat p checked)

theorem lokalPruefeFragment_korrekt (p : Fragment) (platform : Katalog.Plattform)
    (checked : lokalPruefeFragment p = true) (namen : p.funktionsnamen.Nodup) :
    Annahme.Lokal (p.einheit platform) := by
  unfold lokalPruefeFragment at checked
  split at checked
  · exact p.lokal_rahmen_aus_fluss platform (quellFluss_privat p checked)
      (p.pruefeQuellFluss_lokal platform checked) namen
  · rename_i publicLocals
    exact lokalAbstrakt p platform checked namen (Bool.eq_false_iff.mpr publicLocals)

def QuellPrueferFlussErfuellbarAussage : Prop :=
  ∃ (scope : Ast.Scope) (tree : Ast.Statement none scope),
    let p := fragment (.statement scope none) tree
    lokalPruefeFragment p = true ∧
    Beobachtung.oeffentlich (p.quellBeschriftung.lokal 1 0) = false ∧
    ∃ left right : Rahmen, left.pc = 1 ∧ right.pc = 1 ∧
      left.lokale ≠ right.lokale ∧ left.sicht p.quellBeschriftung = right.sicht p.quellBeschriftung

theorem quellPrueferFluss_erfuellbar : QuellPrueferFlussErfuellbarAussage := by
  obtain ⟨scope, tree, _, flow, secret, frames⟩ := quellSprungEtikett_erfuellbar
  exact ⟨scope, tree, lokalPruefeFragment_aus_fluss _ flow, secret, frames⟩

/-- Resolve source calls against the whole unit before checking the
    local instruction rules and source ownership paths. -/
def lokalPruefeQuelle (t : Ast.Unit) : Bool :=
  let p := fragment .unit t
  p.pruefeFunktionsnamen && (t.2.checkCalls && (lokalPruefeFragment p && t.2.checkFutureOwnership))

theorem lokalPruefeQuelle_eq_of_calls (t : Ast.Unit) (calls : t.2.checkCalls = true)
    (namen : (fragment .unit t).pruefeFunktionsnamen = true := by rfl) :
    lokalPruefeQuelle t = lokalPruefeFragment (fragment .unit t) := by
  simp only [lokalPruefeQuelle, namen, calls, t.2.checkFutureOwnership_current, Bool.true_and, Bool.and_true]

/-- The combined checker uses the frame-only fragment for locality, the clause
    checker for invariants and the interval analysis for guards. -/
def prueferKombiniert : Pruefer where
  pruefeLokal := fun _ t => lokalPruefeQuelle t
  pruefeKlauseln := prueferKlauselnDecidierbar.pruefeKlauseln
  pruefeWaechter := prueferWaechterDecidierbar.pruefeWaechter
  fragmentLokal := fun _ t => lokalPruefeQuelle t
  fragmentKlauseln := prueferKlauselnDecidierbar.fragmentKlauseln
  fragmentWaechter := prueferWaechterDecidierbar.fragmentWaechter

theorem prueferKombiniert_lokalKorrekt : PrueferLokalKorrektAussage prueferKombiniert := by
  intro P t checked
  change lokalPruefeQuelle t = true at checked
  simp only [lokalPruefeQuelle, Bool.and_eq_true] at checked
  exact lokalPruefeFragment_korrekt (fragment .unit t) P checked.2.2.1
    (((fragment .unit t).pruefeFunktionsnamen_iff).mp checked.1)

theorem prueferKombiniert_lokalVollstaendig :
    PrueferLokalVollstaendigAussage prueferKombiniert :=
  fun _ _ member _ => member

/-- A duplicate is outside the combined fragment and also violates the model's local rule. -/
theorem prueferKombiniert_doppelteFunktionsnamen (P : Katalog.Plattform) (t : Ast.Unit)
    (doppelt : ¬ (fragment .unit t).funktionsnamen.Nodup) :
    prueferKombiniert.fragmentLokal P t = false ∧ ¬ Annahme.Akzeptiert (einheitVon P t) := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro member
    change lokalPruefeQuelle t = true at member
    exact doppelt ((Fragment.pruefeFunktionsnamen_iff _).mp (Bool.and_eq_true_iff.mp member).1)
  · intro accepted
    exact doppelt (Annahme.akzeptiert_funktionsnamen accepted)

/-- Duplicate declarations are expressible even when there are no calls to check. -/
theorem doppelteFunktionsnamen_erfuellbar :
    ∃ t : Ast.Unit, Ast.Parse (category := .unit) (Ast.print (category := .unit) t) t ∧
      t.2.checkCalls = true ∧ ¬ (fragment .unit t).funktionsnamen.Nodup := by
  let main : Ast.Decl [] [] := .function mainName mainName_direct [] none
    (fun _ h => (List.not_mem_nil h).elim) none (.braces .done)
    List.nodup_nil (fun h => Bool.noConfusion h) none
  let t : Ast.Unit := ⟨[], .step main (.step main .done)⟩
  refine ⟨t, Ast.parse_print (category := .unit) t, rfl, ?_⟩
  intro names
  change [mainName.val, mainName.val].Nodup at names
  exact (List.nodup_cons.mp names).1 List.mem_cons_self

open Ast.FutureOwnership

def SourceFutureOwnershipAussage : Prop :=
  ∀ P t, prueferKombiniert.pruefeLokal P t = true →
    ∀ flow ∈ t.2.futureFlows, ∀ events continues, Path flow events continues →
      Trace ∅ events ∅ ∧ ∀ slot, Paired (eventsAt slot events)

theorem sourceFutureOwnership : SourceFutureOwnershipAussage := by
  intro P t checked flow member events continues path
  change lokalPruefeQuelle t = true at checked
  simp only [lokalPruefeQuelle, Bool.and_eq_true] at checked
  have owners : t.2.checkFutureOwnership = true := checked.2.2.2
  exact futureOwnershipSound flow (List.all_eq_true.mp owners flow member) events continues path

end Gabbro.Core.Ziel.Korrektheit
