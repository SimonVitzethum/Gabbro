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
      (stmtRestProfil oracle pc tail s).map (fun _ => (stmt s).code.length) :=
  match s with
  | .whileBounded .. => by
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
  | .forRange .. => by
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
  | .ite .. => by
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
  | .variantMatch .. => by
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
  | .letValue .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .assignVar .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .ret .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .retVoid .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .letMutable .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .directCall .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .bindDirect .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .tupleBind .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .assignField .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .letMutableValue .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .letOption .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .retOption .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .letRegion .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .forever .. => by
    simp only [stmtRestProfil]
    apply option_map_length_eq_of_forall_some
    intro rows hrows
    obtain ⟨cost, hcost, hrows⟩ := option_bind_some_exists hrows
    simp only [Option.pure_def] at hrows
    have erow := Option.some.inj hrows
    subst rows
    rw [kostenRestZeile_vor_laenge]
  | .access .. => by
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
      (blockRestProfil oracle pc tail b).map (fun _ => (block b).code.length) :=
  match b with
  | .done => rfl
  | .step .. => by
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
      (bracedRestProfil oracle pc tail b).map (fun _ => (bracedBlock b).code.length) :=
  match b with
  | .braces .. => by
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
      (armsRestProfil oracle pc tail arms).map (fun _ => (variantArms arms).body.code.length) :=
  match arms with
  | .done => rfl
  | .nullary .. => by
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
  | .payload .. => by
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
  | .wildcard .. => by
    rename_i body nonempty shape
    simpa only [armsRestProfil, variantArms, MatchCode.body] using
      bracedRestProfil_laenge_map oracle pc tail body

termination_by structural arms

end

end Gabbro.Core.Beobachtung
