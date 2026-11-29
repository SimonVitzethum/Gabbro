module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Restzeile

set_option maxHeartbeats 400000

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

-- Profile rows and generated code have the same length. The statement is an
-- equality of two option maps, so it admits structural recursion on the tree.
mutual

theorem stmtRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (s : Stmt result before after) :
    (stmtRestProfil oracle pc tail s).map List.length =
      (stmtRestProfil oracle pc tail s).map (fun _ => (stmt s).code.length) := by
  cases s
  case whileBounded =>
    rename_i lo hi nonnegative overflow condition bound staticBound body
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨b, hb, hrows⟩ := option_bind_some_exists hrows
    let head := (schleifenRestZeilen tail
      (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
      ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
      (boundSchranke bound)).1
    let back := (schleifenRestZeilen tail
      (pc + ((expr 0 bound).code.length + 1) + (expr 0 condition).code.length)
      ((expr 0 bound).code.length + 1) (expr 0 condition).code.length b 0
      (boundSchranke bound)).2
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def, head, back] at hrows hrs
    have hlen := bracedRestProfil_laenge_map oracle (pc + head.length) back body
    rw [hrs] at hlen
    have hrl := Option.some.inj hlen
    have erow := Option.some.inj hrows
    subst rows
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hrl]
    rw [schleifenRestZeilen_kopf_laenge]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case forRange =>
    rename_i low lowHi highLo high name ordinary overflow lo hi staticBounds body
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨b, hb, hrows⟩ := option_bind_some_exists hrows
    let head := (schleifenRestZeilen tail
      (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
      ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
      (forSchranke lo hi)).1
    let back := (schleifenRestZeilen tail
      (pc + ((expr 0 lo).code.length + (expr 1 hi).code.length + 1))
      ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
      (forSchranke lo hi)).2
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def, head, back] at hrows hrs
    have hlen := bracedRestProfil_laenge_map oracle (pc + head.length) back body
    rw [hrs] at hlen
    have hrl := Option.some.inj hlen
    have erow := Option.some.inj hrows
    subst rows
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hrl]
    rw [schleifenRestZeilen_kopf_laenge]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case ite =>
    rename_i condition yes no
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨noCost, hnoCost, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨yesRows, hYesRows, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨noRows, hNoRows, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨yesCost, hYesCost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hylen := bracedRestProfil_laenge_map oracle
      (pc + ((expr 0 condition).code.length + 1)) (tail.zahle 1) yes
    rw [hYesRows] at hylen
    have hyr := Option.some.inj hylen
    have hnlen := bracedRestProfil_laenge_map oracle
      (pc + ((expr 0 condition).code.length + 1) + yesRows.length + 1) tail no
    rw [hNoRows] at hnlen
    have hnr := Option.some.inj hnlen
    simp only [List.length_append, kostenRestZeile_vor_laenge,
      List.length_cons, List.length_nil, Nat.add_zero]
    rw [hyr, hnr]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case variantMatch =>
    rename_i matchName labels payloads value arms
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨armsCost, hArmCost, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨rowsArms, hRowsArms, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have halen := armsRestProfil_laenge_map oracle
      (pc + ((expr 0 value).code.length + 1)) tail arms
    rw [hRowsArms] at halen
    have har := Option.some.inj halen
    simp only [List.length_append, kostenRestZeile_vor_laenge]
    rw [har]
    simp only [stmt, block, bracedBlock, variantArms, MatchCode.body,
      Fragment.mitScope, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case letValue =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case assignVar =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case ret =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case retVoid =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letMutable =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case directCall =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case bindDirect =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case tupleBind =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case assignField =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letMutableValue =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letOption =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case retOption =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case letRegion =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case forever =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  case access =>
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]

termination_by structural s

theorem blockRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : Block result before after) :
    (blockRestProfil oracle pc tail b).map List.length =
      (blockRestProfil oracle pc tail b).map (fun _ => (block b).code.length) := by
  cases b
  case done => rfl
  case step =>
    rename_i first rest
    simp only [blockRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨left, hleft, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨right, hright, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hllen := stmtRestProfil_laenge_map oracle pc (tail.zahle cost) first
    rw [hleft] at hllen
    have hrl := Option.some.inj hllen
    have hrlen := blockRestProfil_laenge_map oracle (pc + left.length) tail rest
    rw [hright] at hrlen
    have hrr := Option.some.inj hrlen
    simp only [List.length_append]
    rw [hrl, hrr]
    simp only [block, Fragment.anhaengen, List.length_append]

termination_by structural b

theorem bracedRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : BracedBlock result before) :
    (bracedRestProfil oracle pc tail b).map List.length =
      (bracedRestProfil oracle pc tail b).map (fun _ => (bracedBlock b).code.length) := by
  cases b
  case braces =>
    rename_i body
    simp only [bracedRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨inside, hinside, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hlen := blockRestProfil_laenge_map oracle pc (tail.zahle 1) body
    rw [hinside] at hlen
    have hr := Option.some.inj hlen
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hr]
    simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel, Fragment.mitScope,
      List.length_append, List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]

termination_by structural b

theorem armsRestProfil_laenge_map (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (arms : VariantArms result scope allow labels payloads) :
    (armsRestProfil oracle pc tail arms).map List.length =
      (armsRestProfil oracle pc tail arms).map (fun _ => (variantArms arms).body.code.length) := by
  cases arms
  case done => rfl
  case nullary =>
    rename_i label valid body rest
    simp only [armsRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨tailRows, htail, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hblen := bracedRestProfil_laenge_map oracle pc (tail.zahle 1) body
    rw [hrs] at hblen
    have hr := Option.some.inj hblen
    have hrstlen := armsRestProfil_laenge_map oracle (pc + rs.length + 1) tail rest
    rw [htail] at hrstlen
    have hrr := Option.some.inj hrstlen
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hr, hrr]
    simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
      Fragment.anhaengen, Fragment.mitScope, MatchCode.prepend, List.length_append,
      List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case payload =>
    rename_i label binder ordinary body rest
    simp only [armsRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨rs, hrs, hrows⟩ := option_bind_some_exists hrows
    obtain ⟨tailRows, htail, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    have hblen := bracedRestProfil_laenge_map oracle pc (tail.zahle 2) body
    rw [hrs] at hblen
    have hr := Option.some.inj hblen
    have hrstlen := armsRestProfil_laenge_map oracle (pc + rs.length + 2) tail rest
    rw [htail] at hrstlen
    have hrr := Option.some.inj hrstlen
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [hr, hrr]
    simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
      Fragment.anhaengen, Fragment.mitScope, MatchCode.prepend, List.length_append,
      List.length_cons, List.length_nil, List.length_singleton,
      Nat.add_zero, Nat.zero_add]
  case wildcard =>
    rename_i body nonempty shape
    simpa only [armsRestProfil, variantArms, MatchCode.body] using
      bracedRestProfil_laenge_map oracle pc tail body

termination_by structural arms

end

end Gabbro.Core.Beobachtung
