module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Restzeile

set_option maxHeartbeats 800000

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual

def profilGroesseStmt {result before after} : Stmt result before after → Nat
  | .whileBounded _ _ _ _ _ body => 1 + profilGroesseBraced body
  | .forRange _ _ _ _ _ _ body => 1 + profilGroesseBraced body
  | .ite _ yes no => 1 + profilGroesseBraced yes + profilGroesseBraced no
  | .variantMatch _ arms => 1 + profilGroesseArms arms
  | _ => 1

def profilGroesseBlock {result before after} : Block result before after → Nat
  | .done => 0
  | .step first rest => 1 + profilGroesseStmt first + profilGroesseBlock rest

def profilGroesseBraced {result before} : BracedBlock result before → Nat
  | .braces body => 1 + profilGroesseBlock body

def profilGroesseArms {result scope allow labels payloads} :
    VariantArms result scope allow labels payloads → Nat
  | .done => 0
  | .nullary _ _ body rest => 1 + profilGroesseBraced body + profilGroesseArms rest
  | .payload _ _ _ body rest => 1 + profilGroesseBraced body + profilGroesseArms rest
  | .wildcard body _ _ => 1 + profilGroesseBraced body

end

/-- The loop head reserves one row per setup, condition and test instruction. -/
theorem schleifenRestZeilen_kopf_laenge (tail : KostenRestZeile)
    (test init condition body cleanup passes : Nat) :
    (schleifenRestZeilen tail test init condition body cleanup passes).1.length =
      init + condition + 1 := by
  simp only [schleifenRestZeilen, kostenRestZeile_vor_laenge, List.length_append,
    List.length_singleton]

mutual

theorem stmtRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (s : Stmt result before after) {rows : List KostenRestZeile}
    (h : stmtRestProfil oracle pc tail s = some rows) :
    rows.length = (stmt s).code.length := by
  cases s
  case whileBounded =>
    rename_i lo hi nonnegative overflow condition bound staticBound body
    simp only [stmtRestProfil] at h
    obtain ⟨b, hb, h⟩ := option_bind_some_exists h
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    have hr := bracedRestProfil_laenge oracle
      (pc + ((schleifenRestZeilen tail
        (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
        ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
        (boundSchranke bound)).1).length)
      (schleifenRestZeilen tail
        (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
        ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
        (boundSchranke bound)).2 body hrs
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hr]
    rw [schleifenRestZeilen_kopf_laenge]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case forRange =>
    rename_i low lowHi highLo high name ordinary overflow lo hi staticBounds body
    simp only [stmtRestProfil] at h
    obtain ⟨b, hb, h⟩ := option_bind_some_exists h
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    have hr := bracedRestProfil_laenge oracle
      (pc + ((schleifenRestZeilen tail
        (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
        ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
        (forSchranke lo hi)).1).length)
      (schleifenRestZeilen tail
        (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
        ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
        (forSchranke lo hi)).2 body hrs
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hr]
    rw [schleifenRestZeilen_kopf_laenge]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case ite =>
    rename_i condition yes no
    simp only [stmtRestProfil] at h
    obtain ⟨noCost, hnoCost, h⟩ := option_bind_some_exists h
    obtain ⟨yesRows, hyesRows, h⟩ := option_bind_some_exists h
    obtain ⟨noRows, hnoRows, h⟩ := option_bind_some_exists h
    obtain ⟨yesCost, hyesCost, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    have hyr := bracedRestProfil_laenge oracle
      (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yes hyesRows
    have hnr := bracedRestProfil_laenge oracle
      (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no hnoRows
    simp only [List.length_append, kostenRestZeile_vor_laenge, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hyr, hnr]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case variantMatch =>
    rename_i matchName labels payloads value arms
    simp only [stmtRestProfil] at h
    obtain ⟨armsCost, hArmCost, h⟩ := option_bind_some_exists h
    obtain ⟨rowsArms, hRowsArms, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    have hr := armsRestProfil_laenge oracle
      (pc + (expr 0 value).code.length + 1) tail arms hRowsArms
    simp only [List.length_append, kostenRestZeile_vor_laenge]
    rw [hr]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case letValue =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case assignVar =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case ret =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case retVoid =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letMutable =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case directCall =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case bindDirect =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case tupleBind =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case assignField =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letMutableValue =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letOption =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case retOption =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letRegion =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case forever =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case access =>
    simp only [stmtRestProfil] at h
    obtain ⟨_, _, hrows⟩ := option_bind_some_exists h
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]

termination_by profilGroesseStmt s
decreasing_by
  first
  | simp only [profilGroesseStmt, profilGroesseBlock, profilGroesseBraced, profilGroesseArms]; omega
  | omega

theorem blockRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : Block result before after) {rows : List KostenRestZeile}
    (h : blockRestProfil oracle pc tail b = some rows) :
    rows.length = (block b).code.length := by
  cases b
  case done =>
    simp only [blockRestProfil, block, Fragment.leer, List.length_nil] at h
    cases h
    rfl
  case step =>
    rename_i first rest
    simp only [blockRestProfil] at h
    obtain ⟨cost, hc, h⟩ := option_bind_some_exists h
    obtain ⟨left, hleft, h⟩ := option_bind_some_exists h
    obtain ⟨right, hright, hrows⟩ := option_bind_some_exists h
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hrl := stmtRestProfil_laenge oracle pc (tail.zahle cost) first hleft
    have hrr := blockRestProfil_laenge oracle (pc + left.length) tail rest hright
    simp only [List.length_append]
    rw [hrl, hrr]
    simp only [block, Fragment.anhaengen, List.length_append]

termination_by profilGroesseBlock b
decreasing_by
  first
  | simp only [profilGroesseStmt, profilGroesseBlock, profilGroesseBraced, profilGroesseArms]; omega
  | omega

theorem bracedRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : BracedBlock result before) {rows : List KostenRestZeile}
    (h : bracedRestProfil oracle pc tail b = some rows) :
    rows.length = (bracedBlock b).code.length := by
  cases b
  case braces =>
    rename_i body
    simp only [bracedRestProfil] at h
    obtain ⟨inside, hinside, hrows⟩ := option_bind_some_exists h
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hr := blockRestProfil_laenge oracle pc (tail.zahle 1) body hinside
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hr]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]

termination_by profilGroesseBraced b
decreasing_by
  first
  | simp only [profilGroesseStmt, profilGroesseBlock, profilGroesseBraced, profilGroesseArms]; omega
  | omega

theorem armsRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (arms : VariantArms result scope allow labels payloads)
    {rows : List KostenRestZeile} (h : armsRestProfil oracle pc tail arms = some rows) :
    rows.length = (variantArms arms).body.code.length := by
  cases arms
  case done =>
    simp only [armsRestProfil, variantArms, MatchCode.body, Fragment.leer, List.length_nil] at h
    cases h
    rfl
  case nullary =>
    rename_i label valid body rest
    simp only [armsRestProfil] at h
    obtain ⟨rs, hrs, h⟩ := option_bind_some_exists h
    obtain ⟨tailRows, htail, hrows⟩ := option_bind_some_exists h
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hbr := bracedRestProfil_laenge oracle pc (tail.zahle 1) body hrs
    have hrr := armsRestProfil_laenge oracle (pc + rs.length + 1) tail rest htail
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hbr, hrr]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case payload =>
    rename_i label binder ordinary body rest
    simp only [armsRestProfil] at h
    obtain ⟨rs, hrs, h⟩ := option_bind_some_exists h
    obtain ⟨tailRows, htail, hrows⟩ := option_bind_some_exists h
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hbr := bracedRestProfil_laenge oracle pc (tail.zahle 2) body hrs
    have hrr := armsRestProfil_laenge oracle (pc + rs.length + 2) tail rest htail
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hbr, hrr]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body, MatchCode.prepend,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case wildcard =>
    rename_i body nonempty shape
    simpa only [armsRestProfil, variantArms, MatchCode.body] using
      bracedRestProfil_laenge oracle pc tail body h

termination_by profilGroesseArms arms
decreasing_by
  first
  | simp only [profilGroesseStmt, profilGroesseBlock, profilGroesseBraced, profilGroesseArms]; omega
  | omega

end

end Gabbro.Core.Beobachtung
