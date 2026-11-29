module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Band

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem band_vor (pc : Nat) (code : List Befehl) (tail : KostenRestZeile)
    {ticks : Nat} (length : code.length = ticks) :
    RestProfilBand pc code (tail.vor ticks) :=
  length ▸ RestProfilBand.vor pc code tail

private theorem vor_null (tail : KostenRestZeile) : tail.vor 0 = [] := rfl

mutual

/-- Each nested statement and control-flow delimiter is aligned at the
    absolute position obtained by traversing its emitted instructions.
    Only source syntax drives recursion, while addresses and tails vary. -/
theorem stmtRestProfil_band (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : stmtRestProfil oracle pc tail tree = some rows) :
    RestProfilBand pc (stmt tree).code rows :=
  match tree with
  | .whileBounded condition bound _ _ handler body => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨bodyRows, hbody, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    let init := (expr 0 bound).code.length + 1
    let cond := (expr 0 condition).code.length
    let atTest : KostenRestZeile := ⟨1 + 0 + tail.fest,
      (pc + init + cond, cost + 1 + cond + 1) :: tail.paesse⟩
    let back := atTest.zahle (1 + cond)
    have aligned := bracedRestProfil_band oracle body _ _ bodyRows hbody
    rw [schleifenRestZeilen_kopf_laenge] at aligned
    have aligned' : RestProfilBand (pc + (init + cond + 1)) (bracedBlock body).code bodyRows :=
      aligned
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      schleifenRestZeilen]
    apply RestProfilBand.folge
    · apply RestProfilBand.folge
      · apply RestProfilBand.folge
        · apply RestProfilBand.folge
          · apply band_vor
            simp only [List.length_append, List.length_singleton]
          · exact .vor _ _ atTest
        · simpa only [List.length_append, List.length_singleton, init, cond, Nat.add_assoc] using
            RestProfilBand.test (pc + init + cond)
              (whileInstruction condition (bracedBlock body) handler) rfl tail 0 cost cond
      · simpa only [List.length_append, List.length_singleton, init, cond] using aligned'
    · exact .einzel _ _ back
  | .forRange _ _ low high _ handler body => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨bodyRows, hbody, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    let init := (expr 0 low).code.length + (expr 1 high).code.length + 1
    let atTest : KostenRestZeile := ⟨1 + 1 + tail.fest,
      (pc + init, cost + 1 + 0 + 1) :: tail.paesse⟩
    let back := atTest.zahle (1 + 0)
    have aligned := bracedRestProfil_band oracle body _ _ bodyRows hbody
    rw [schleifenRestZeilen_kopf_laenge] at aligned
    have aligned' : RestProfilBand (pc + (init + 0 + 1)) (bracedBlock body).code bodyRows :=
      aligned
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel,
      schleifenRestZeilen, vor_null, List.append_nil]
    rw [List.append_assoc]
    apply RestProfilBand.folge
    · apply RestProfilBand.folge
      · apply RestProfilBand.folge
        · apply band_vor
          simp only [List.length_append, List.length_singleton]
        · simpa only [List.length_append, List.length_singleton, init] using
            RestProfilBand.test (pc + init) (forInstruction (bracedBlock body) handler)
              rfl tail 1 cost 0
      · simpa only [List.length_append, List.length_singleton, init, Nat.add_zero] using aligned'
    · exact .folge (.einzel _ _ back) (.einzel _ _ (tail.zahle 1))
  | .ite condition yes no => by
    simp only [stmtRestProfil] at profile
    obtain ⟨noCost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨yesCost, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have yesBand := bracedRestProfil_band oracle yes _ _ yesRows yesProfile
    have noBand := bracedRestProfil_band oracle no _ _ noRows noProfile
    rw [yesBand.laenge] at noBand
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    apply RestProfilBand.folge
    · apply RestProfilBand.folge
      · apply RestProfilBand.folge
        · apply band_vor
          simp only [List.length_append, List.length_singleton]
        · simpa only [List.length_append, List.length_singleton] using yesBand
      · exact .einzel _ _ (tail.zahle 1)
    · simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using noBand
  | .variantMatch value arms => by
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have armBand := armsRestProfil_band oracle arms _ _ armRows armProfile
    simp only [stmt, Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel]
    apply RestProfilBand.folge
    · apply band_vor
      simp only [List.length_append, List.length_singleton]
    · simpa only [List.length_append, List.length_singleton] using armBand
  | .letValue .. | .assignVar .. | .ret .. | .retVoid .. | .letMutable ..
  | .directCall .. | .bindDirect .. | .tupleBind .. | .assignField ..
  | .letMutableValue .. | .letOption .. | .retOption .. | .letRegion .. | .forever ..
  | .access .. | .emit .. | .release .. | .narrowElse .. => by
    all_goals
      simp only [stmtRestProfil] at profile
      obtain ⟨cost, _, same⟩ := Option.bind_eq_some_iff.mp profile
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
    obtain ⟨cost, _, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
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
    obtain ⟨inner, hinner, same⟩ := Option.bind_eq_some_iff.mp profile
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
    obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have leftBand := bracedRestProfil_band oracle body _ _ left hleft
    have rightBand := armsRestProfil_band oracle rest _ _ right hright
    rw [leftBand.laenge] at rightBand
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel]
    apply RestProfilBand.folge (.folge leftBand (.einzel _ _ (tail.zahle 1))) ?_
    simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using rightBand
  | .payload _ _ _ body rest => by
    simp only [armsRestProfil] at profile
    obtain ⟨left, hleft, profile⟩ := Option.bind_eq_some_iff.mp profile
    obtain ⟨right, hright, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have leftBand := bracedRestProfil_band oracle body _ _ left hleft
    have rightBand := armsRestProfil_band oracle rest _ _ right hright
    rw [leftBand.laenge] at rightBand
    simp only [variantArms, MatchCode.prepend, Fragment.anhaengen, Fragment.einzel,
      Fragment.mitScope_code]
    apply RestProfilBand.folge
    · rw [List.append_assoc]
      exact .folge leftBand (.folge (.einzel _ _ (tail.zahle 2)) (.einzel _ _ (tail.zahle 1)))
    · simpa only [List.length_append, List.length_singleton, Nat.add_assoc] using rightBand
  | .wildcard body _ _ => bracedRestProfil_band oracle body pc tail rows profile
termination_by structural tree

end

end Gabbro.Core.Beobachtung
