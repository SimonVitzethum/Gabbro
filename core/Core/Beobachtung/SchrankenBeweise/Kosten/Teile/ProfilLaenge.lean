module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Restzeile

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The loop head reserves one row per setup, condition and test instruction. -/
theorem schleifenRestZeilen_kopf_laenge (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    (schleifenRestZeilen tail test init condition body cleanup passes).1.length =
      init + condition + 1 := by
  simp only [schleifenRestZeilen, kostenRestZeile_vor_laenge, List.length_append,
    List.length_singleton]
  omega

mutual

theorem stmtRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (s : Stmt result before after) {rows : List KostenRestZeile}
    (h : stmtRestProfil oracle pc tail s = some rows) :
    rows.length = (stmt s).code.length := by
  cases s with
  | whileBounded condition bound static nonnegative handler body =>
    simp only [stmtRestProfil] at h
    obtain ⟨b, _, h⟩ := option_bind_some_exists h
    let head := (schleifenRestZeilen tail
      (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
      ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
      (boundSchranke bound)).1
    let back := (schleifenRestZeilen tail
      (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
      ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
      (boundSchranke bound)).2
    have h' : h.2 = some (head ++ h.1 ++ [back]) := by
      simpa only [head, back] using h.2
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists h'
    cases hrows
    obtain ⟨_, hr⟩ := bracedRestProfil_laenge oracle (pc + head.length) back body hrs
    rw [List.length_append, List.length_append, List.length_singleton, hr]
    rw [schleifenRestZeilen_kopf_laenge]
    simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
    omega
  | forRange name ordinary lo hi static overflow body =>
    simp only [stmtRestProfil] at h
    obtain ⟨b, _, h⟩ := option_bind_some_exists h
    let head := (schleifenRestZeilen tail
      (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
      ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1 (forSchranke lo hi)).1
    let back := (schleifenRestZeilen tail
      (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
      ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1 (forSchranke lo hi)).2
    have h' : h.2 = some (head ++ h.1 ++ [back, tail.zahle 1]) := by
      simpa only [head, back] using h.2
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists h'
    cases hrows
    obtain ⟨_, hr⟩ := bracedRestProfil_laenge oracle (pc + head.length) back body hrs
    rw [List.length_append, List.length_append, List.length_append, List.length_singleton, hr]
    rw [schleifenRestZeilen_kopf_laenge]
    simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
    omega
  | ite condition yes no =>
    simp only [stmtRestProfil] at h
    obtain ⟨noCost, _, h⟩ := option_bind_some_exists h
    obtain ⟨yesRows, hYesRows, h⟩ := option_bind_some_exists h
    obtain ⟨noRows, hNoRows, h⟩ := option_bind_some_exists h
    obtain ⟨yesCost, _, h⟩ := option_bind_some_exists h
    cases h
    obtain ⟨_, hyr⟩ := bracedRestProfil_laenge oracle
      (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yes hYesRows
    obtain ⟨_, hnr⟩ := bracedRestProfil_laenge oracle
      (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no hNoRows
    simp only [List.length_append, kostenRestZeile_vor_laenge, List.length_singleton, hyr, hnr]
    simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
    omega
  | variantMatch value arms =>
    simp only [stmtRestProfil] at h
    obtain ⟨armsCost, _, h⟩ := option_bind_some_exists h
    obtain ⟨rowsArms, hArms, h⟩ := option_bind_some_exists h
    cases h
    obtain ⟨_, hr⟩ := armsRestProfil_laenge oracle (pc + (expr 0 value).code.length + 1)
      tail arms hArms
    simp only [List.length_append, kostenRestZeile_vor_laenge, hr]
    simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
    omega
  | letValue .. | assignVar .. | ret .. | retVoid .. | letMutable .. | directCall ..
  | bindDirect .. | tupleBind .. | assignField .. | letMutableValue .. | letOption ..
  | retOption .. | letRegion .. | forever .. | access .. =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, h⟩ := option_bind_some_exists h
    cases h
    rw [kostenRestZeile_vor_laenge]

theorem blockRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : Block result before after) {rows : List KostenRestZeile}
    (h : blockRestProfil oracle pc tail b = some rows) :
    rows.length = (block b).code.length := by
  cases b with
  | done =>
    simp only [blockRestProfil, block, Fragment.leer, List.length_nil] at h
    cases h
    rfl
  | step first rest =>
    simp only [blockRestProfil] at h
    obtain ⟨cost, _, h⟩ := option_bind_some_exists h
    obtain ⟨left, hleft, h⟩ := option_bind_some_exists h
    obtain ⟨right, hright, h⟩ := option_bind_some_exists h
    cases h
    obtain ⟨_, hrl⟩ := stmtRestProfil_laenge oracle pc (tail.zahle cost) first hleft
    obtain ⟨_, hrr⟩ := blockRestProfil_laenge oracle (pc + left.length) tail rest hright
    simp only [block, Fragment.anhaengen, List.length_append]
    rw [List.length_append, hrl, hrr]

theorem bracedRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : BracedBlock result before) {rows : List KostenRestZeile}
    (h : bracedRestProfil oracle pc tail b = some rows) :
    rows.length = (bracedBlock b).code.length := by
  cases b with
  | braces body =>
    simp only [bracedRestProfil] at h
    obtain ⟨inside, hinside, h⟩ := option_bind_some_exists h
    cases h
    obtain ⟨_, hr⟩ := blockRestProfil_laenge oracle pc (tail.zahle 1) body hinside
    simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel, List.length_append,
      List.length_singleton]
    rw [List.length_append, List.length_singleton, hr]

theorem armsRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (arms : VariantArms result scope allow labels payloads)
    {rows : List KostenRestZeile} (h : armsRestProfil oracle pc tail arms = some rows) :
    rows.length = (variantArms arms).body.code.length := by
  cases arms with
  | done =>
    simp only [armsRestProfil, variantArms, MatchCode.body, Fragment.leer, List.length_nil] at h
    cases h
    rfl
  | nullary label valid body rest =>
    simp only [armsRestProfil] at h
    obtain ⟨rs, hrs, h⟩ := option_bind_some_exists h
    obtain ⟨tailRows, htail, h⟩ := option_bind_some_exists h
    cases h
    obtain ⟨_, hbr⟩ := bracedRestProfil_laenge oracle pc (tail.zahle 1) body hrs
    obtain ⟨_, hrr⟩ := armsRestProfil_laenge oracle (pc + rs.length + 1) tail rest htail
    simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
      Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
      List.length_singleton, Nat.zero_add]
    rw [List.length_append, List.length_append, List.length_singleton, hbr, hrr]
  | payload label binder ordinary body rest =>
    simp only [armsRestProfil] at h
    obtain ⟨rs, hrs, h⟩ := option_bind_some_exists h
    obtain ⟨tailRows, htail, h⟩ := option_bind_some_exists h
    cases h
    obtain ⟨_, hbr⟩ := bracedRestProfil_laenge oracle pc (tail.zahle 2) body hrs
    obtain ⟨_, hrr⟩ := armsRestProfil_laenge oracle (pc + rs.length + 2) tail rest htail
    simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
      Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
      List.length_singleton, Nat.zero_add]
    rw [List.length_append, List.length_append, List.length_append, List.length_singleton, hbr, hrr]
    omega
  | wildcard body nonempty shape =>
    simpa only [armsRestProfil, variantArms, MatchCode.body] using
      bracedRestProfil_laenge oracle pc tail body h

end

end Gabbro.Core.Beobachtung
