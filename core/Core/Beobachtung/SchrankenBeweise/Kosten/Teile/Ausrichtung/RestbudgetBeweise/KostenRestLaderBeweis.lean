module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RestLaderStart
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.EintritteLeer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem kostenEintrittsPc_null (u : Ast.Unit) (c : Kontext) : kostenEintrittsPc u c = 0 := by
  unfold kostenEintrittsPc
  rw [programm_eintritte_none u c]
  by_cases entry : c = eintritt
  · rw [if_pos entry]
  · rw [if_neg entry]
    rfl

private theorem decl_code_pos {before after : Scope} (d : Decl before after) :
    0 < (decl d).code.length := by
  cases d <;>
    simp only [decl, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope_code,
      asyncFunctionFragment, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.add_zero] <;> omega

private theorem vorProfile_ersterName {cont : KostenRestZeile} {len : Nat} (hpos : 0 < len)
    {rows : List (Option KostenRestOrt)} {place : KostenRestOrt}
    (profile : some (List.map (fun row => some (⟨none, row⟩ : KostenRestOrt)) (cont.vor len)) = some rows)
    (slot : rows[0]? = some (some place)) : place.name = none := by
  cases profile
  simp only [List.getElem?_map, KostenRestZeile.vor_an _ _ _ (by omega), Option.map_some] at slot
  have eq := Option.some.inj (Option.some.inj slot)
  subst place
  rfl

private theorem vorProfile_nichtleer {cont : KostenRestZeile} {len : Nat} (hpos : 0 < len)
    {rows : List (Option KostenRestOrt)}
    (profile : some (List.map (fun row => some (⟨none, row⟩ : KostenRestOrt)) (cont.vor len)) = some rows) :
    rows ≠ [] := by
  cases profile
  intro hempty
  have hlen : (List.map (fun row => some (⟨none, row⟩ : KostenRestOrt)) (cont.vor len)).length = 0 := by
    rw [hempty]
    rfl
  simp only [List.length_map, KostenRestZeile.vor, List.length_map, List.length_range] at hlen
  omega

private theorem declRestProfil_ersterName {before after : Scope} (inner : Option KostenTabelle)
    (pc : Nat) (cont : KostenRestZeile) (d : Decl before after)
    (rows : List (Option KostenRestOrt)) (place : KostenRestOrt)
    (profile : declRestProfil inner pc cont d = some rows)
    (slot : rows[0]? = some (some place)) : place.name = none :=
  match d with
  | Decl.function name ordinary params result valid decreases body distinct returns effects => by
    change (funktionRestProfil inner (pc + 1) decreases body).bind
      (fun frows => some (some ⟨none, cont.zahle 1⟩ ::
        frows.map (Option.map (KostenRestOrt.mk (some name))))) = some rows at profile
    cases hf : funktionRestProfil inner (pc + 1) decreases body with
    | none => simp only [hf, Option.bind_eq_bind, Option.bind_none] at profile; cases profile
    | some frows =>
      simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at profile
      cases profile
      simp only [List.getElem?_cons_zero] at slot
      have eq := Option.some.inj (Option.some.inj slot)
      subst place
      rfl
  | Decl.constant name ordinary written valid value static fits => by
    apply vorProfile_ersterName (decl_code_pos (Decl.constant name ordinary written valid value static fits))
    · simpa only [declRestProfil] using profile
    · exact slot
  | Decl.record exported name fields valid distinct => by
    apply vorProfile_ersterName (decl_code_pos (Decl.record exported name fields valid distinct))
    · simpa only [declRestProfil] using profile
    · exact slot
  | Decl.tagged exported name first tail valid distinct => by
    apply vorProfile_ersterName (decl_code_pos (Decl.tagged exported name first tail valid distinct))
    · simpa only [declRestProfil] using profile
    · exact slot
  | Decl.table item => by
    apply vorProfile_ersterName (decl_code_pos (Decl.table item))
    · simpa only [declRestProfil] using profile
    · exact slot
  | Decl.effectGroup item => by
    apply vorProfile_ersterName (decl_code_pos (Decl.effectGroup item))
    · simpa only [declRestProfil] using profile
    · exact slot
  | Decl.environment name abi row secret => by
    apply vorProfile_ersterName (decl_code_pos (Decl.environment name abi row secret))
    · simpa only [declRestProfil] using profile
    · exact slot
  | Decl.asyncFunction args => by
    apply vorProfile_ersterName (decl_code_pos (Decl.asyncFunction args))
    · simpa only [declRestProfil] using profile
    · exact slot

private theorem declRestProfil_nichtleer {before after : Scope} (inner : Option KostenTabelle)
    (pc : Nat) (cont : KostenRestZeile) (d : Decl before after)
    {rows : List (Option KostenRestOrt)} (profile : declRestProfil inner pc cont d = some rows) :
    rows ≠ [] := by
  cases d with
  | function name ordinary params result valid decreases body distinct returns effects =>
    change (funktionRestProfil inner (pc + 1) decreases body).bind
      (fun frows => some (some ⟨none, cont.zahle 1⟩ ::
        frows.map (Option.map (KostenRestOrt.mk (some name))))) = some rows at profile
    cases hf : funktionRestProfil inner (pc + 1) decreases body with
    | none => simp only [hf, Option.bind_eq_bind, Option.bind_none] at profile; cases profile
    | some frows =>
      simp only [hf, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at profile
      cases profile
      intro hnil
      cases hnil
  | Decl.constant name ordinary written valid value static fits =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.constant name ordinary written valid value static fits))
    simpa only [declRestProfil] using profile
  | Decl.record exported name fields valid distinct =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.record exported name fields valid distinct))
    simpa only [declRestProfil] using profile
  | Decl.tagged exported name first tail valid distinct =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.tagged exported name first tail valid distinct))
    simpa only [declRestProfil] using profile
  | Decl.table item =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.table item))
    simpa only [declRestProfil] using profile
  | Decl.effectGroup item =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.effectGroup item))
    simpa only [declRestProfil] using profile
  | Decl.environment name abi row secret =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.environment name abi row secret))
    simpa only [declRestProfil] using profile
  | Decl.asyncFunction args =>
    apply vorProfile_nichtleer (decl_code_pos (Decl.asyncFunction args))
    simpa only [declRestProfil] using profile

theorem unitRestProfil_ersterSlot {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)} (profile : unitRestProfil u depth = some rows) :
    ∃ place, rows[0]? = some (some place) ∧ place.name = none := by
  rcases u with ⟨scope, body⟩
  obtain ⟨table, main, inner, declRows, computed, callee, blank, hdeclProfile, rowseq⟩ :=
    unitRestProfil_zerlegung profile
  subst rows
  cases body with
  | done =>
    simp only [unitBodyRestProfil] at hdeclProfile
    cases hdeclProfile
    refine ⟨⟨none, ⟨1 + main + 1, []⟩⟩, ?_, rfl⟩
    simp only [List.nil_append, List.getElem?_cons_zero]
  | step first rest =>
    let cont : KostenRestZeile := ⟨summeDeklarationen rest + (1 + main + 1), []⟩
    change (declRestProfil inner 0 cont first).bind
      (fun left => (unitBodyRestProfil inner (0 + left.length) (1 + main + 1) rest).bind
        (fun right => some (left ++ right))) = some declRows at hdeclProfile
    cases hleft : declRestProfil inner 0 cont first with
    | none => simp only [hleft, Option.bind_eq_bind, Option.bind_none] at hdeclProfile; cases hdeclProfile
    | some left =>
      have hnonempty := declRestProfil_nichtleer inner 0 cont first hleft
      cases left with
      | nil => exact (hnonempty rfl).elim
      | cons firstRow leftRest =>
        have hrightProfile : (unitBodyRestProfil inner (0 + (firstRow :: leftRest).length)
            (1 + main + 1) rest).bind (fun right => some ((firstRow :: leftRest) ++ right)) =
            some declRows := by
          simpa only [hleft, Option.bind_eq_bind, Option.bind_some] using hdeclProfile
        cases hright : unitBodyRestProfil inner (0 + (firstRow :: leftRest).length)
            (1 + main + 1) rest with
        | none => simp only [hright, Option.bind_eq_bind, Option.bind_none] at hrightProfile; cases hrightProfile
        | some rightRows =>
          simp only [hright, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hrightProfile
          cases hrightProfile
          cases firstRow with
          | none =>
            simp only [List.cons_append, List.getElem?_cons_zero]
            rintro ⟨place, h, _⟩
            cases h
          | some place =>
            have hname := declRestProfil_ersterName inner 0 cont first
              (some place :: leftRest) place hleft (rfl : (some place :: leftRest)[0]? = some (some place))
            refine ⟨place, ?_, hname⟩
            simp only [List.cons_append, List.getElem?_cons_zero]

theorem kostenRestAmOrt_null_definiert {u : Ast.Unit} {depth : Nat}
    {rows : List (Option KostenRestOrt)}
    (profile : unitRestProfil u depth = some rows) :
    ∃ v, kostenRestAmOrt u depth 0 none (fun _ => none) = some v := by
  obtain ⟨place, slot, name⟩ := unitRestProfil_ersterSlot profile
  refine ⟨place.zeile.wert (fun _ => none), ?_⟩
  unfold kostenRestAmOrt
  simp only [profile, slot, Option.bind_eq_bind, Option.bind_some, Option.join_some, id_eq]
  rw [name]
  rfl

theorem startRahmenFelder_alle {P : Plattform} {u : UnitMitSchranken} {h : Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} {a b : Nat} {s : Zustand}
    (segment : EintrittSegmentAussage P u ρ a b) (loader : a = 0)
    (run : Laeufe (einheitMitSchranken P u) h ρ) (cut : ρ.zeit.zustand a = some s)
    (c : Kontext) (pc0 : kostenEintrittsPc u.baum c = 0) :
    (s.lokal c).pc = 0 ∧ (s.lokal c).fortsetzungen = [] ∧
      (s.lokal c).funktion = none ∧ (s.lokal c).zaehler = (fun _ => none) ∧
      (s.lokal c).stopp = none ∧ (s.lokal c).rueckgabe = none := by
  subst a
  have started := ((fragment .unit u.baum).laden_start P (schrankenAusDeklaration u.deklaration)
    (run.anfang.symm.trans cut)).1
  rw [started]
  dsimp only [I.startzustand, Zustand.start, Fragment.einheit]
  rw [show (fragment .unit u.baum).eingang = (programm u.baum).eingang from rfl]
  rw [show (fragment .unit u.baum).eintritte = (programm u.baum).eintritte from rfl]
  have pcEq := kostenEintrittsPc_startdaten u.baum (ρ.start.assignment 0) P ρ.start.regions c
  rw [pcEq, pc0]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem laderTabelleLokal {u : Ast.Unit} {derived : KostenTabelle} {entry : Nat}
    (computed : kostenEbene u (kostenTiefe u) = some derived)
    (start : schaetzeEintritt derived u = some entry) :
    ∃ main, derived.lookup mainName = some main ∧
      entry = summeDeklarationen u.2 + befehlKosten (.starte mainName) + main +
        befehlKosten .ende := by
  unfold schaetzeEintritt at start
  obtain ⟨main, found, valEq⟩ := Option.bind_eq_some_iff.mp start
  refine ⟨main, found, (Option.some.inj valEq).symm⟩

theorem kostenRestLader_alle {P : Plattform} {u : UnitMitSchranken} {tab : KostenTabelle}
    {z : Wirkungsklasse → KlassenKostenzeile} {E : Nat}
    (accepted : EndlichAkzeptiertAussage P u tab z)
    (estimate : schaetzeEinheit z tab u.baum = some E)
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    {a b : Nat} {s : Zustand} (segment : EintrittSegmentAussage P u ρ a b)
    (loader : a = 0) (cut : ρ.zeit.zustand a = some s) (c : Kontext) :
    KostenRestInvariant u.baum c s E 0 := by
  obtain ⟨derived, entry, computed, start, bound⟩ := kostenEbene_ausEstimate estimate
  obtain ⟨main, found, entryEq⟩ := laderTabelleLokal computed start
  obtain ⟨rows, profile⟩ := unitRestProfil_erfolg computed found
  obtain ⟨v, definedV⟩ := kostenRestAmOrt_null_definiert (u := u.baum) profile
  obtain ⟨pc, stack, funkt, counts, stopped, returned⟩ :=
    startRahmenFelder_alle segment loader run cut c (kostenEintrittsPc_null u.baum c)
  unfold KostenRestInvariant
  rw [zustandRestbudget, rahmenRestbudget]
  rw [pc, stack, funkt, counts, stopped, returned]
  simp only [Option.isSome_none, Bool.false_or, Bool.false_eq_true, if_false,
    gespeichertesRestbudget, Option.bind_eq_bind, Option.bind_some, Option.bind_none,
    Option.join, Option.pure_def, id_eq, Nat.zero_add]
  rw [definedV]
  simp only [Option.bind_some]
  refine ⟨v, rfl, ?_⟩
  have rowBound := kostenRestAmOrt_null_le_eintritt (u := u.baum) (depth := kostenTiefe u.baum)
    (table := derived) (main := main) computed found (counts := fun _ => none) (v := v)
  rw [entryEq] at bound
  exact (rowBound definedV).trans bound

theorem kostenRestLader : KostenRestLaderAussage := by
  intro P u tab z E accepted estimate h ρ run a b s c segment loader cut
  exact kostenRestLader_alle accepted estimate run segment loader cut c

end Gabbro.Core.Beobachtung
