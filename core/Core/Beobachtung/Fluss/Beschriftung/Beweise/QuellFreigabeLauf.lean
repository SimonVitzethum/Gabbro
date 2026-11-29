module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellJournal
public import Core.Beobachtung.Fluss.Beschriftung.Beweise.QuellFreigabeTransfer
public import Core.Beobachtung.Fluss.Beschriftung.Leck
public import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik Katalog Maschine

def quellFreigabe (tree : Ast.Unit) (site : Nat) : Option ReleaseDekl :=
  ((fragment .unit tree).quellFreigabe site).map Prod.snd

private theorem validatedRow {p : Fragment} {site channel : Nat} {row : ReleaseDekl}
    (found : p.quellFreigabe site = some (channel, row)) :
    row.stelle = site ∧ row.ziel = ∅ ∧ row.pruefe = true := by
  unfold Fragment.quellFreigabe at found
  have selected := (Option.filter_eq_some_iff.mp found).1
  clear found
  cases entry : p.freigaben.find? (fun entry => entry.1 == site) with
  | none => simp only [entry, Option.map_none, Option.bind_none, reduceCtorEq] at selected
  | some pair =>
    obtain ⟨_, _, declaration⟩ := pair
    simp only [entry, Option.map_some, Option.bind_some, quellFreigabeDeklaration] at selected
    split at selected
    · rename_i valid
      cases selected
      exact ⟨rfl, valid.2, valid.1⟩
    · cases selected

theorem quellFreigabeTabelle : QuellFreigabeTabelleAussage quellFreigabe := by
  intro platform tree E meaning site
  obtain rfl := meaning.1
  let p := fragment .unit tree
  change (match (p.quellFreigabe site).map Prod.snd with
    | none => (p.einheit platform).fluss.freigabe site = none
    | some r => r.stelle = site ∧ r.ziel = ∅ ∧ r.pruefe = true ∧
        ∃ g, (p.einheit platform).fluss.freigabe site = some g ∧ r.gilt g ∧
          (p.einheit platform).etiketten.ausgabe g.kanal = r.ziel)
  cases found : p.quellFreigabe site with
  | none => simp only [found, Option.map_none, Fragment.einheit, Fragment.flussdaten, Fragment.freigabeDaten]
  | some pair =>
    obtain ⟨channel, row⟩ := pair
    obtain ⟨position, target, valid⟩ := validatedRow found
    simp only [found, Option.map_some, Fragment.einheit, Fragment.flussdaten, Fragment.freigabeDaten]
    refine ⟨position, target, valid, row.freigabe channel, rfl, ⟨rfl, ?_, rfl⟩, target.symm⟩
    rw [target]
    exact Finset.empty_subset _

theorem quellFreigabeSchritt : QuellFreigabeSchrittAussage quellFreigabe := by
  intro platform tree E meaning f c v w plan n site label raw _ _ event
  obtain rfl := meaning.1
  let p := fragment .unit tree
  change Ausgabe.freigabe site label raw ∈ ((n.lokal c).ausgaben.filter p.journalEntry).drop _ at event
  have published := List.mem_of_mem_drop event
  change Ausgabe.freigabe site label raw ∈ (n.lokal c).ausgaben.filter p.journalEntry at published
  have valid := (List.mem_filter.mp published).2
  cases found : p.quellFreigabe site with
  | none => simp only [Fragment.journalEntry, found, Option.any, Bool.false_eq_true] at valid
  | some pair =>
    obtain ⟨channel, row⟩ := pair
    simp only [Fragment.journalEntry, found, Option.any, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨projected, evaluated⟩ := Option.isSome_iff_exists.mp valid.2
    exact ⟨row, projected, by simp only [quellFreigabe, show fragment .unit tree = p from rfl,
      found, Option.map_some], valid.1, evaluated⟩

def quellFreigabeName : Identifier :=
  keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)

theorem quellFreigabeNameOrdinary : ordinaryLocal quellFreigabeName :=
  (directName_of_singleton (name := quellFreigabeName) (c := 'x') rfl).1

def quellFreigabeTyp : WrittenType := .classified true (.integer false 8 (some (0, 7)))

def quellFreigabeProjektion : ReleaseProjektion :=
  ⟨quellFreigabeName, quellFreigabeNameOrdinary, (0, 7), (0, 0), .lit 0⟩

/-- One ordinary entry function initializes a classified local and releases its written constant view. -/
def quellFreigabeEinheit : Ast.Unit :=
  let body := Block.step
    (Stmt.letMutable (result := none) (scope := []) quellFreigabeName quellFreigabeNameOrdinary
      quellFreigabeTyp
      (by
        change 1 ≤ 8 ∧ 8 ≤ 64 ∧ 0 ≤ (0 : Int) ∧ 0 ≤ (7 : Int) ∧ 7 ≤ 255
        omega)
      (.lit 7) (by
        change (0 : Int) ≤ 7 ∧ (7 : Int) ≤ 7
        omega))
    (.step (.release 0 .here ⟨trivial, trivial⟩ quellFreigabeProjektion rfl) .done)
  ⟨[], .step (.function mainName mainName_direct [] none (fun _ h => nomatch h)
    none (.braces body) List.nodup_nil (fun h => nomatch h) none) .done⟩

/-- The remaining flow obligation for the classified source unit. -/
def QuellFreigabeQuellannahmeAussage : Prop :=
  Annahme.Quelle.Akzeptiert (elaborieren .x86_64 (category := .unit) quellFreigabeEinheit)

theorem quellFreigabeCode :
    (fragment .unit quellFreigabeEinheit).code =
      [.definiere mainName [] none 0 6 false [] none, .literal 0 7, .bindeWert 0 (.int 0 7) false,
        .release 0 0 true 0 7, .blockEnde 1, .rueckVoid, .starte mainName, .ende] := rfl

/-- Compare the complete public frame across every instruction of the classified source unit. -/
def QuellFreigabeRahmenAussage : Prop :=
  Fragment.FreigabeRahmenTransfer (fragment .unit quellFreigabeEinheit)

theorem quellFreigabeRahmen_erfuellbar :
    let p := fragment .unit quellFreigabeEinheit
    ∃ (left right : Rahmen),
      left.pc = 3 ∧ right.pc = 3 ∧ p.code[3]? = some (.release 0 0 true 0 7) ∧
      left.releaseValue 0 0 7 = some 1 ∧ right.releaseValue 0 0 7 = some 7 ∧
      p.rahmenSicht p.quellBeschriftung left = p.rahmenSicht p.quellBeschriftung right ∧
      p.rahmenSicht p.quellBeschriftung ((Befehl.release 0 0 true 0 7).auswerten left) =
        p.rahmenSicht p.quellBeschriftung ((Befehl.release 0 0 true 0 7).auswerten right) := by
  let left : Rahmen := { Rahmen.start [] with
    pc := 3
    lokale := [some ⟨.int 0 7, ⟨1, by omega, by omega⟩⟩] }
  let right : Rahmen := { Rahmen.start [] with
    pc := 3
    lokale := [some ⟨.int 0 7, ⟨7, by omega, by omega⟩⟩] }
  exact ⟨left, right, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem quellFreigabeQuellannahme (transfer : QuellFreigabeRahmenAussage) :
    QuellFreigabeQuellannahmeAussage := by
  let p := fragment .unit quellFreigabeEinheit
  have frameOnly : ∀ f ∈ p.code, f.Privat := by
    intro ins member
    change ins ∈ (fragment .unit quellFreigabeEinheit).code at member
    rw [quellFreigabeCode] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h <;> subst ins
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  apply (Annahme.Quelle.akzeptiert_elaboriert_iff .x86_64 quellFreigabeEinheit).2
  refine ⟨p.lokal_rahmen_aus_fluss .x86_64 frameOnly
    (Fragment.freigabeFluss p .x86_64 frameOnly rfl rfl transfer) (List.nodup_singleton _), ?_, ?_⟩
  · intro run conforms
    change (∀ pred ∈ p.klauseln.voraus, _) ∧
      (∀ _ : I.Schnitt (p.einheit .x86_64) run, ∀ pred ∈ p.klauseln.invariant, _) ∧
      ∀ _ : I.Schnitt (p.einheit .x86_64) run, _ → ∀ pred ∈ p.klauseln.sicher, _
    have empty : p.klauseln = .leer := rfl
    rw [empty]
    exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ h => (List.not_mem_nil h).elim,
      fun _ _ _ h => (List.not_mem_nil h).elim⟩
  · apply p.waechter_ohne_bedarf
    intro ins member frame
    change ins ∈ (fragment .unit quellFreigabeEinheit).code at member
    rw [quellFreigabeCode] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with h | h | h | h | h | h | h | h <;> subst ins <;> rfl

theorem quellFreigabeErreichbarkeit (accepted : QuellFreigabeQuellannahmeAussage) :
    QuellFreigabeErreichbarkeitAussage quellFreigabe := by
  let E := elaborieren .x86_64 (category := .unit) quellFreigabeEinheit
  let start := leererStart
  let s₀ := (I.startzustand E start).2
  let header := Befehl.definiere mainName [] none 0 6 false [] none
  let launch := Befehl.starte mainName
  let literal := Befehl.literal 0 7
  let bind := Befehl.bindeWert 0 (.int 0 7) false
  let release := Befehl.release 0 0 true 0 7
  let s₁ := header.nach eintritt s₀
  let s₂ := launch.nach eintritt s₁
  let s₃ := literal.nach eintritt s₂
  let s₄ := bind.nach eintritt s₃
  have step₁ : E.system.ISchritt eintritt s₀ () [plan] s₁ := ⟨header, rfl, rfl, rfl⟩
  have step₂ : E.system.ISchritt eintritt s₁ () [plan] s₂ := ⟨launch, rfl, rfl, rfl⟩
  have step₃ : E.system.ISchritt eintritt s₂ () [plan] s₃ := ⟨literal, rfl, rfl, rfl⟩
  have step₄ : E.system.ISchritt eintritt s₃ () [plan] s₄ := ⟨bind, rfl, rfl, rfl⟩
  have reached : E.system.IErreichbar s₀ s₄ :=
    .schritt _ _ _ (.schritt _ _ _ (.schritt _ _ _ (.schritt _ _ _ .start step₁) step₂) step₃) step₄
  have meaning : ZugelassenElaboriert (category := .unit) .x86_64 quellFreigabeEinheit E := by
    refine ⟨rfl, ⟨List.nodup_nil, ?_⟩, ?_⟩
    · intro row member
      exact (List.not_mem_nil member).elim
    · rw [quellFreigabeCode]
      simp only [List.all_cons, List.all_nil, Befehl.platformAllowed, platformType,
        Option.toList_none, List.nil_append, Bool.true_and]
  let row : ReleaseDekl := ⟨3, Pegel.geheim.zuEtikett, ∅, quellFreigabeProjektion⟩
  let next := release.nach eintritt s₄
  refine ⟨.x86_64, quellFreigabeEinheit, E, meaning, accepted,
    start, s₀, release, eintritt, s₄, (), plan, next, row, row.freigabe 0, 7, 0,
    I.start_ok E rfl, reached, ⟨rfl, rfl, rfl⟩,
    rfl, rfl, rfl, ⟨rfl, Finset.empty_subset _, rfl⟩, rfl, rfl, pegel_secret_verborgen, rfl, ?_⟩
  exact List.mem_singleton_self _

theorem quellFreigabeLauf (accepted : QuellFreigabeQuellannahmeAussage) : QuellFreigabeLaufAussage :=
  quellFreigabeLauf_von_geheimerFreigabe (quellFreigabeErreichbarkeit accepted)

end Gabbro.Core.Beobachtung
