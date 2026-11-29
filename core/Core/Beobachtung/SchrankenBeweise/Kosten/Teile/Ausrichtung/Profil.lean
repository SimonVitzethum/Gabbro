module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Band
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Laenge

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual

/-- Each nested statement and control-flow delimiter is aligned at the
    absolute position obtained by traversing its emitted instructions. -/
theorem stmtRestProfil_band (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : stmtRestProfil oracle pc tail tree = some rows) :
    RestProfilBand pc (stmt tree).code rows :=
  match tree with
  | .whileBounded condition bound _ _ handler body => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨bodyRows, hbody, same⟩ := kostenProfil_bind_some profile
    cases same
    let init := (expr 0 bound).code.length + 1
    let cond := (expr 0 condition).code.length
    let base := tail.zahle (cond + schleifenTestRest cond cost 0 (boundSchranke bound))
    let atTest : KostenRestZeile := ⟨1 + 0 + tail.fest,
      (pc + init + cond, cost + 1 + cond + 1) :: tail.paesse⟩
    let back := atTest.zahle (1 + cond)
    have aligned := bracedRestProfil_band oracle body _ _ bodyRows hbody
    rw [schleifenRestZeilen_laenge] at aligned
    have aligned' : RestProfilBand (pc + (init + cond + 1)) (bracedBlock body).code bodyRows :=
      aligned
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      schleifenRestZeilen]
    apply RestProfilBand.folge
    · apply RestProfilBand.folge
      · exact .folge (.folge (.vor _ _ base) (.vor _ _ atTest)) (.einzel _ _ atTest)
      · simpa only [List.length_append, List.length_singleton, init, cond] using aligned'
    · exact .einzel _ _ back
  | .forRange _ _ low high _ _ body => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨bodyRows, hbody, same⟩ := kostenProfil_bind_some profile
    cases same
    let init := (expr 0 low).code.length + (expr 1 high).code.length + 1
    let base := tail.zahle (0 + schleifenTestRest 0 cost 1 (forSchranke low high))
    let atTest : KostenRestZeile := ⟨1 + 1 + tail.fest,
      (pc + init, cost + 1 + 0 + 1) :: tail.paesse⟩
    let back := atTest.zahle 1
    have aligned := bracedRestProfil_band oracle body _ _ bodyRows hbody
    rw [schleifenRestZeilen_laenge] at aligned
    have aligned' : RestProfilBand (pc + (init + 0 + 1)) (bracedBlock body).code bodyRows :=
      aligned
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      schleifenRestZeilen, KostenRestZeile.vor, List.range_zero, List.map_nil, List.append_nil,
      ← List.append_assoc bodyRows [back] [tail.zahle 1]]
    apply RestProfilBand.folge
    · apply RestProfilBand.folge
      · apply RestProfilBand.folge
        · exact .folge (.vor _ _ base) (.einzel _ _ atTest)
        · simpa only [List.length_append, List.length_singleton, init, Nat.add_zero] using aligned'
      · exact .einzel _ _ back
    · exact .einzel _ _ (tail.zahle 1)
  | .ite condition yes no => by
    simp only [stmtRestProfil] at profile
    obtain ⟨noCost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨yesRows, yesProfile, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨noRows, noProfile, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨yesCost, _, same⟩ := kostenProfil_bind_some profile
    cases same
    have yesBand := bracedRestProfil_band oracle yes _ _ yesRows yesProfile
    have noBand := bracedRestProfil_band oracle no _ _ noRows noProfile
    rw [yesBand.laenge] at noBand
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    apply RestProfilBand.folge _ ?_
    · apply RestProfilBand.folge
      · apply RestProfilBand.folge (.vor _ _ (tail.zahle (yesCost + 1 + noCost)))
        simpa only [List.length_append, List.length_singleton] using yesBand
      · exact .einzel _ _ (tail.zahle 1)
    · simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using noBand
  | .variantMatch value arms => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨armRows, armProfile, same⟩ := kostenProfil_bind_some profile
    cases same
    have armBand := armsRestProfil_band oracle arms _ _ armRows armProfile
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    apply RestProfilBand.folge (.vor _ _ (tail.zahle cost))
    simpa only [List.length_append, List.length_singleton] using armBand
  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable ..
  | .directCall .. | .bindDirect .. | .tupleBind .. | .assignField ..
  | .letMutableValue .. | .letOption .. | .retOption .. | .letRegion .. | .forever ..
  | .access .. => by
    all_goals
      simp only [stmtRestProfil] at profile
      obtain ⟨cost, _, same⟩ := kostenProfil_bind_some profile
      cases same
      exact .vor _ _ (tail.zahle (cost - _))
termination_by structural tree

theorem blockRestProfil_band (oracle : Identifier → Nat → Option Nat)
    (tree : Block result before after) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : blockRestProfil oracle pc tail tree = some rows) :
    RestProfilBand pc (block tree).code rows :=
  match tree with
  | .done => by
    cases profile
    exact .leer pc
  | .step first rest => by
    simp only [blockRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftBand := stmtRestProfil_band oracle first _ _ left hleft
    have rightBand := blockRestProfil_band oracle rest _ _ right hright
    rw [leftBand.laenge] at rightBand
    exact .folge leftBand rightBand
termination_by structural tree

theorem bracedRestProfil_band (oracle : Identifier → Nat → Option Nat)
    (tree : BracedBlock result before) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : bracedRestProfil oracle pc tail tree = some rows) :
    RestProfilBand pc (bracedBlock tree).code rows :=
  match tree with
  | .braces body => by
    simp only [bracedRestProfil] at profile
    obtain ⟨inner, hinner, same⟩ := kostenProfil_bind_some profile
    cases same
    exact .folge (blockRestProfil_band oracle body _ _ inner hinner) (.einzel _ _ (tail.zahle 1))
termination_by structural tree

theorem armsRestProfil_band (oracle : Identifier → Nat → Option Nat)
    (tree : VariantArms result scope allowed labels payloads) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : armsRestProfil oracle pc tail tree = some rows) :
    RestProfilBand pc (variantArms tree).body.code rows :=
  match tree with
  | .done => by
    cases profile
    exact .leer pc
  | .nullary _ _ body rest => by
    simp only [armsRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftBand := bracedRestProfil_band oracle body _ _ left hleft
    have rightBand := armsRestProfil_band oracle rest _ _ right hright
    rw [leftBand.laenge] at rightBand
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel]
    apply RestProfilBand.folge (.folge leftBand (.einzel _ _ (tail.zahle 1))) ?_
    simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using rightBand
  | .payload _ _ _ body rest => by
    simp only [armsRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := kostenProfil_bind_some profile
    obtain ⟨right, hright, same⟩ := kostenProfil_bind_some profile
    cases same
    have leftBand := bracedRestProfil_band oracle body _ _ left hleft
    have rightBand := armsRestProfil_band oracle rest _ _ right hright
    rw [leftBand.laenge] at rightBand
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code, ← List.append_assoc left [tail.zahle 2] [tail.zahle 1]]
    apply RestProfilBand.folge
    · exact .folge (.folge leftBand (.einzel _ _ (tail.zahle 2))) (.einzel _ _ (tail.zahle 1))
    · simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using rightBand
  | .wildcard body _ _ => bracedRestProfil_band oracle body pc tail rows profile
termination_by structural tree

end

end Gabbro.Core.Beobachtung
