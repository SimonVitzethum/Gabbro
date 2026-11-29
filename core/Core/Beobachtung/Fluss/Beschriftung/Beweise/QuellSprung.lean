module

public import Core.Beobachtung.Fluss.Beschriftung.Beweise.Entscheidung

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Beobachtung Katalog

/-- The finite checker reads the same rows as the source unit's frame projection. -/
def Fragment.quellFlusszeilen (p : Fragment) : EndlicheBeschriftung where
  temp := fun _ => []
  lokal pc := (p.lokalePegelBei pc).map quellEtikett

theorem Fragment.quellFlusszeilen_deutung (p : Fragment) :
    p.quellFlusszeilen.deutung = p.quellBeschriftung := by
  suffices ∀ pc i, ((p.lokalePegelBei pc).map quellEtikett)[i]?.getD ∅ =
      quellEtikett ((p.lokalePegelBei pc)[i]?.getD false) by
    exact congrArg (fun lokal => ({ lokal := lokal } : Beschriftung)) (funext fun pc => funext (this pc))
  intro pc i
  rw [List.getElem?_map]
  cases (p.lokalePegelBei pc)[i]? <;> rfl


/-- The finite source check establishes local flow for the canonical elaborated unit. -/
theorem Fragment.pruefeQuellFluss_lokal (p : Fragment) (platform : Plattform)
    (checked : p.pruefeFluss p.quellFlusszeilen = true) : FlussLokal (p.einheit platform) := by
  have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
  have plain := Fragment.FlussAkzeptiert.ohneFreigabe flow
  by_cases high : p.hatGeheimeLokale = true
  · have same : p.beschriftet platform p.quellFlusszeilen.deutung = p.einheit platform := by
      rw [p.quellFlusszeilen_deutung]
      simp only [Fragment.beschriftet, Fragment.flussdaten, Fragment.einheit, high, ite_true,
        Fragment.rahmenSicht_ohneFreigabe _ _ _ plain]
    rw [← same]
    exact p.pruefeFluss_lokal platform p.quellFlusszeilen checked
  ·
    apply fragment_fluss_lokal p platform _ (Bool.eq_false_iff.mpr high)
    intro f member
    obtain ⟨pc, present⟩ := List.mem_iff_getElem?.mp member
    exact (flow pc f present).privat

/-- The finite source check requires the integer read by each output to be public. -/
theorem Fragment.emit_operand_oeffentlich (p : Fragment) {pc channel source : Nat}
    (checked : p.pruefeFluss p.quellFlusszeilen = true)
    (atPc : p.code[pc]? = some (.emit channel source)) :
    oeffentlich (p.quellBeschriftung.lokal pc source) = true := by
  have accepted := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
  have rule := accepted pc (.emit channel source) atPc
  rw [p.quellFlusszeilen_deutung] at rule
  exact rule.1

def QuellSprungEtikettAussage : Prop :=
  (∀ (left right : Fragment) pc span,
    (∀ row ∈ left.lokalePegel, row.2.1 ≤ left.code.length) →
    pc < right.code.length →
    right.lokalePegel.find? (fun (first, past, _) => first ≤ pc && pc < past) = some span →
    (left.anhaengen right).lokalePegelBei (left.code.length + pc) = span.2.2) ∧
  (∀ (p : Fragment) pc source branch distance,
    p.code[pc]? = some (.springeWenn source branch distance) →
    p.pruefeFluss p.quellFlusszeilen = true →
    oeffentlich (p.quellBeschriftung.temp pc source) = true) ∧
  (∀ (p : Fragment) pc source distance handler,
    p.code[pc]? = some (.whileTest source distance handler) →
    p.pruefeFluss p.quellFlusszeilen = true →
    oeffentlich (p.quellBeschriftung.temp pc source) = true) ∧
  (∀ (p : Fragment) pc distance handler,
    p.code[pc]? = some (.forTest distance handler) →
    p.pruefeFluss p.quellFlusszeilen = true →
    oeffentlich (p.quellBeschriftung.lokal pc 0) = true) ∧
  (∀ (p : Fragment) pc source index branch distance,
    p.code[pc]? = some (.lesen source index) →
    p.code[pc + 1]? = some (.springeWenn source branch distance) →
    p.pruefeFluss p.quellFlusszeilen = true →
    oeffentlich (p.quellBeschriftung.lokal pc index) = true) ∧
  (∀ (p : Fragment) platform, p.pruefeFluss p.quellFlusszeilen = true →
    FlussLokal (p.einheit platform))

private theorem quellSprung_versatz (left right : Fragment) (pc : Nat)
    (span : Nat × Nat × List Bool)
    (bounded : ∀ row ∈ left.lokalePegel, row.2.1 ≤ left.code.length)
    (inside : pc < right.code.length)
    (present : right.lokalePegel.find? (fun (first, past, _) => first ≤ pc && pc < past) = some span) :
    (left.anhaengen right).lokalePegelBei (left.code.length + pc) = span.2.2 := by
  have terminal : left.code.length + pc ≠ (left.anhaengen right).code.length := by
    simp only [Fragment.anhaengen, List.length_append]
    omega
  let atLeft := fun (row : Nat × Nat × List Bool) =>
    decide (row.1 ≤ left.code.length + pc) && decide (left.code.length + pc < row.2.1)
  have empty : left.lokalePegel.find? atLeft = none := by
    apply List.find?_eq_none.mpr
    intro row member
    have bound := bounded row member
    have outside : ¬ left.code.length + pc < row.2.1 := by omega
    simp only [atLeft, decide_eq_false outside, Bool.and_false, Bool.false_eq_true, not_false_eq_true]
  let shift := fun (row : Nat × Nat × List Bool) =>
    (row.1 + left.code.length, row.2.1 + left.code.length, row.2.2)
  have shifted : atLeft ∘ shift = fun (row : Nat × Nat × List Bool) =>
      decide (row.1 ≤ pc) && decide (pc < row.2.1) := by
    funext row
    have opens : row.1 + left.code.length ≤ left.code.length + pc ↔ row.1 ≤ pc := by omega
    have closes : left.code.length + pc < row.2.1 + left.code.length ↔ pc < row.2.1 := by omega
    simp only [atLeft, shift, Function.comp_apply, opens, closes]
  unfold Fragment.lokalePegelBei
  rw [if_neg terminal]
  simp only [Fragment.anhaengen, List.find?_append]
  change (match (left.lokalePegel.find? atLeft).or ((right.lokalePegel.map shift).find? atLeft) with
    | some (_, _, row) => row
    | none => left.eingang.map Binding.secret) = _
  rw [empty, Option.none_or, List.find?_map, shifted, present]
  rfl

theorem quellSprungEtikettAussage_beweis : QuellSprungEtikettAussage := by
  refine ⟨quellSprung_versatz, ?_, ?_, ?_, ?_, Fragment.pruefeQuellFluss_lokal⟩
  · intro p pc source branch distance present checked
    have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
    rw [p.quellFlusszeilen_deutung] at flow
    exact (flow pc _ present).1
  · intro p pc source distance handler present checked
    have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
    rw [p.quellFlusszeilen_deutung] at flow
    exact (flow pc _ present).1
  · intro p pc distance handler present checked
    have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
    rw [p.quellFlusszeilen_deutung] at flow
    exact (flow pc _ present).1

  · intro p pc source index branch distance read jump checked
    have flow := (endlicheFlussAussage_beweis p p.quellFlusszeilen).mp checked
    rw [p.quellFlusszeilen_deutung] at flow
    exact (flow pc (.lesen source index) read).2.2 (flow (pc + 1) _ jump).1
      (.lokal index) (List.mem_singleton_self _)


/-- A public branch test preserves an independently classified local in both arms. -/
def QuellSprungEtikettErfuellbarAussage : Prop :=
  ∃ (scope : Scope) (tree : Ast.Statement none scope),
    let p := fragment (.statement scope none) tree
    p.code[1]? = some (.springeWenn 0 false 3) ∧
      p.pruefeFluss p.quellFlusszeilen = true ∧
      oeffentlich (p.quellBeschriftung.lokal 1 0) = false ∧
      ∃ left right : Rahmen, left.pc = 1 ∧ right.pc = 1 ∧
        left.lokale ≠ right.lokale ∧ left.sicht p.quellBeschriftung = right.sicht p.quellBeschriftung

theorem quellSprungEtikett_erfuellbar : QuellSprungEtikettErfuellbarAussage := by
  let scope : Scope := [⟨mainName, .bool, false, false, true⟩]
  let tree : Ast.Statement none scope := ⟨scope, .ite .trueLit (.braces .done) (.braces .done)⟩
  let p := fragment (.statement scope none) tree
  have code : p.code = [.wahrheitswert 0 true, .springeWenn 0 false 3, .blockEnde 0,
      .springe 2, .blockEnde 0] := rfl
  have rows (pc : Nat) : p.lokalePegelBei pc = [true] := by
    have bounded : ∀ row ∈ p.lokalePegel, row.2.2 = [true] := by
      intro row member
      change row ∈ [(2, 3, [true]), (4, 5, [true]), (0, 5, [true]), (0, 5, [true])] at member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> rfl
    unfold Fragment.lokalePegelBei
    split
    · rfl
    · cases found : p.lokalePegel.find? (fun (a, b, _) => a ≤ pc && pc < b) with
      | none => rfl
      | some row => exact bounded row (List.mem_of_find?_eq_some found)
  have lokal (previous target i : Nat)
      (visible : oeffentlich (p.quellBeschriftung.lokal target i) = true) :
      oeffentlich (p.quellBeschriftung.lokal previous i) = true := by
    simpa only [Fragment.quellBeschriftung, rows] using visible
  have temp (pc slot : Nat) : oeffentlich (p.quellBeschriftung.temp pc slot) = true :=
    oeffentlich_leer
  have accepted : p.FlussAkzeptiert p.quellBeschriftung := by
    intro pc b instruction
    rw [code] at instruction
    obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp instruction
    change pc < 5 at inside
    have oneOf : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 ∨ pc = 4 := by omega
    rcases oneOf with rfl | rfl | rfl | rfl | rfl
    all_goals have eq := Option.some.inj instruction; subst b
    · exact ⟨fun _ _ _ => temp _ _, lokal _ _, fun _ _ m => (List.not_mem_nil m).elim⟩
    · exact ⟨temp _ _, fun q _ => ⟨fun _ _ => temp _ _, lokal _ q⟩⟩
    · exact ⟨fun _ _ => temp _ _, lokal _ _⟩
    · exact ⟨fun _ _ => temp _ _, lokal _ _⟩
    · exact ⟨fun _ _ => temp _ _, lokal _ _⟩
  have checked : p.pruefeFluss p.quellFlusszeilen = true := by
    apply (endlicheFlussAussage_beweis _ _).mpr
    rwa [p.quellFlusszeilen_deutung]
  refine ⟨scope, tree, rfl, checked, pegel_secret_verborgen, ?_⟩
  let left : Rahmen := { Rahmen.start [] with pc := 1, lokale := [some ⟨.bool, false⟩] }
  let right : Rahmen := { left with lokale := [some ⟨.bool, true⟩] }
  refine ⟨left, right, rfl, rfl, ?_⟩
  constructor
  · intro same
    cases same
  · rfl

end Gabbro.Core.Ast.Semantik
