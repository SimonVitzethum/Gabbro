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
    cases hb : schaetzeBracedBlock oracle body with
    | none => cases h
    | some b =>
      simp only [hb, bind_some] at h
      cases h
      simp only [Fragment.anhaengen, Fragment.einzel, List.append_assoc, List.length_append,
        List.length_singleton]
      rw [schleifenRestZeilen_kopf_laenge]
      obtain ⟨rowsBody, hrows⟩ := bracedRestProfil_laenge oracle (pc +
        (schleifenRestZeilen tail (pc + (expr 0 bound).code.length + 1 +
          (expr 0 condition).code.length) ((expr 0 bound).code.length + 1)
          (expr 0 condition).code.length b 0 (boundSchranke bound)).1.length)
        (schleifenRestZeilen tail (pc + (expr 0 bound).code.length + 1 +
          (expr 0 condition).code.length) ((expr 0 bound).code.length + 1)
          (expr 0 condition).code.length b 0 (boundSchranke bound)).2 body
        (by simpa only using (Option.some.inj h).symm)
      rw [hrows]
      omega
  | forRange name ordinary lo hi static overflow body =>
    simp only [stmtRestProfil] at h
    cases hb : schaetzeBracedBlock oracle body with
    | none => cases h
    | some b =>
      simp only [hb, bind_some] at h
      cases h
      simp only [Fragment.anhaengen, Fragment.einzel, List.append_assoc, List.length_append,
        List.length_singleton]
      rw [schleifenRestZeilen_kopf_laenge]
      obtain ⟨rowsBody, hrows⟩ := bracedRestProfil_laenge oracle (pc +
        (schleifenRestZeilen tail (pc + (expr 0 lo).code.length + (expr 1 hi).code.length + 1)
          ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
          (forSchranke lo hi)).1.length)
        (schleifenRestZeilen tail (pc + (expr 0 lo).code.length + (expr 1 hi).code.length + 1)
          ((expr 0 lo).code.length + (expr 1 hi).code.length + 1) 0 b 1
          (forSchranke lo hi)).2 body
        (by simpa only using (Option.some.inj h).symm)
      rw [hrows]
      omega
  | ite condition yes no =>
    simp only [stmtRestProfil] at h
    cases hy : schaetzeBracedBlock oracle yes with
    | none => cases h
    | some y =>
      simp only [hy, bind_some] at h
      cases hn : schaetzeBracedBlock oracle no with
      | none => cases h
      | some n =>
        simp only [hn, bind_some] at h
        obtain ⟨yesRows, hyes⟩ := bracedRestProfil_laenge oracle (pc +
          (expr 0 condition).code.length + 1) (tail.zahle 1) yes rfl
        obtain ⟨noRows, hno⟩ := bracedRestProfil_laenge oracle (pc +
          (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no
          (by simpa only [Option.some.injEq] using (Option.some.inj h).symm)
        simp only [List.length_append, kostenRestZeile_vor_laenge, List.length_singleton] at h ⊢
        rw [hy, hno]
        simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
        omega
  | variantMatch value arms =>
    simp only [stmtRestProfil] at h
    cases ha : schaetzeArme oracle arms with
    | none => cases h
    | some a =>
      simp only [ha, bind_some] at h
      obtain ⟨rowsArms, hArms⟩ := armsRestProfil_laenge oracle (pc +
        (expr 0 value).code.length + 1) tail arms rfl
      simp only [List.length_append, kostenRestZeile_vor_laenge] at h ⊢
      rw [hArms]
      simp only [Fragment.anhaengen, Fragment.einzel, List.length_append, List.length_singleton]
      omega
  | s =>
    simp only [stmtRestProfil] at h
    cases hc : schaetzeStmt oracle s with
    | none => cases h
    | some c =>
      simp only [hc, bind_some] at h
      rw [kostenRestZeile_vor_laenge]
      exact (Option.some.inj h).symm

theorem blockRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : Block result before after) {rows : List KostenRestZeile}
    (h : blockRestProfil oracle pc tail b = some rows) :
    rows.length = (block b).code.length := by
  cases b with
  | done =>
    simp only [blockRestProfil, block, Fragment.leer, List.length_nil] at h ⊢
    exact (Option.some.inj h).symm
  | step first rest =>
    simp only [blockRestProfil] at h
    cases hc : schaetzeBlock oracle rest with
    | none => cases h
    | some c =>
      simp only [hc, bind_some] at h
      cases hl : stmtRestProfil oracle pc (tail.zahle c) first with
      | none => cases h
      | some left =>
        simp only [hl, bind_some] at h
        obtain ⟨right, hr⟩ := blockRestProfil_laenge oracle (pc + left.length) tail rest
          (by simpa only using (Option.some.inj h).symm)
        simp only [List.length_append] at h ⊢
        rw [hr]
        have hleft := stmtRestProfil_laenge oracle pc (tail.zahle c) first hl
        simp only [block, Fragment.anhaengen, List.length_append]
        omega

theorem bracedRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (b : BracedBlock result before) {rows : List KostenRestZeile}
    (h : bracedRestProfil oracle pc tail b = some rows) :
    rows.length = (bracedBlock b).code.length := by
  cases b with
  | braces body =>
    simp only [bracedRestProfil] at h
    cases hb : blockRestProfil oracle pc (tail.zahle 1) body with
    | none => cases h
    | some rows =>
      simp only [hb, bind_some] at h
      obtain ⟨_, hr⟩ := blockRestProfil_laenge oracle pc (tail.zahle 1) body hb
      simp only [List.length_append, List.length_singleton] at h ⊢
      rw [(Option.some.inj h).symm, hr]
      simp only [bracedBlock, Fragment.anhaengen, Fragment.einzel, List.length_append,
        List.length_singleton]

theorem armsRestProfil_laenge (oracle : Identifier → Nat → Option Nat) (pc : Nat)
    (tail : KostenRestZeile) (arms : VariantArms result scope allow labels payloads)
    {rows : List KostenRestZeile} (h : armsRestProfil oracle pc tail arms = some rows) :
    rows.length = (variantArms arms).body.code.length := by
  cases arms with
  | done =>
    simp only [armsRestProfil, variantArms, MatchCode.body, Fragment.leer, List.length_nil] at h ⊢
    exact (Option.some.inj h).symm
  | nullary label valid body rest =>
    simp only [armsRestProfil] at h
    cases hb : bracedRestProfil oracle pc (tail.zahle 1) body with
    | none => cases h
    | some rows =>
      simp only [hb, bind_some] at h
      obtain ⟨_, hr⟩ := bracedRestProfil_laenge oracle pc (tail.zahle 1) body hb
      obtain ⟨_, hrRest⟩ := armsRestProfil_laenge oracle (pc + rows.length + 1) tail rest
        (by simpa only using (Option.some.inj h).symm)
      simp only [List.length_append, List.length_singleton] at h ⊢
      rw [(Option.some.inj h).symm, hr, hrRest]
      simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
        Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
        List.length_singleton, Nat.zero_add]
      omega
  | payload label binder ordinary body rest =>
    simp only [armsRestProfil] at h
    cases hb : bracedRestProfil oracle pc (tail.zahle 2) body with
    | none => cases h
    | some rows =>
      simp only [hb, bind_some] at h
      obtain ⟨_, hr⟩ := bracedRestProfil_laenge oracle pc (tail.zahle 2) body hb
      obtain ⟨_, hrRest⟩ := armsRestProfil_laenge oracle (pc + rows.length + 2) tail rest
        (by simpa only using (Option.some.inj h).symm)
      simp only [List.length_append, List.length_singleton] at h ⊢
      rw [(Option.some.inj h).symm, hr, hrRest]
      simp only [variantArms, MatchCode.body, Fragment.leer, Fragment.einzel,
        Fragment.anhaengen, MatchCode.prepend, List.length_append, List.length_nil,
        List.length_singleton, Nat.zero_add]
      omega
  | wildcard body nonempty shape =>
    simp only [armsRestProfil, variantArms, MatchCode.body] at h ⊢
    exact bracedRestProfil_laenge oracle pc tail body h

end

end Gabbro.Core.Beobachtung
