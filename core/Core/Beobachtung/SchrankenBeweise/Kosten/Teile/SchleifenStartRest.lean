module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestSchritt
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartZeilen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenEinrichtung

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Ast.Semantik
open Katalog Maschine

/-- A new loop counter is fresh for the enclosing pass list. Updating it can
    therefore consume a static pass reservation without increasing an outer
    loop's contribution. -/
theorem kostenRestZeile_startSchritt (base : KostenRestZeile)
    (counts : Nat → Option Nat) (test cond body cleanup passes n : Nat)
    (fresh : ∀ p ∈ base.paesse, p.1 ≠ test) (bounded : n ≤ passes) :
    let cycle := body + 1 + cond + 1
    let entry : KostenRestZeile := ⟨1 + cleanup + base.fest + cond, (test, cycle) :: base.paesse⟩
    entry.wert (Function.update counts test (some n)) + 1 ≤
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
  let cycle := body + 1 + cond + 1
  let entry : KostenRestZeile := ⟨1 + cleanup + base.fest + cond, (test, cycle) :: base.paesse⟩
  let updated := Function.update counts test (some n)
  change entry.wert updated + 1 ≤
    (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts
  have outer :
      (base.paesse.map fun (pc, cost) => (updated pc).getD 0 * cost) =
      (base.paesse.map fun (pc, cost) => (counts pc).getD 0 * cost) := by
    apply List.map_congr_left
    intro pair member
    rcases pair with ⟨pc, cost⟩
    dsimp only [updated]
    rw [Function.update_of_ne (fresh _ member)]
  have passesPay := Nat.mul_le_mul_right cycle bounded
  have read : updated test = some n := Function.update_self test (some n) counts
  rw [kostenRestZeile_wert_zahle]
  simp only [KostenRestZeile.wert, entry, List.map_cons, List.sum_cons, read, Option.getD_some]
  rw [outer]
  unfold schleifenTestRest
  dsimp only [cycle] at *
  omega

/-- The counted setup installs only the fresh counter, preserving the
    continuation budget. The current row pays for the first active row at the
    same call depth. -/
theorem kostenRestStart_installiert {u : Ast.Unit} {r after : Rahmen} {rest depth saved : Nat}
    (active : r.Aktiv)
    (stack : gespeichertesRestbudget u r.fortsetzungen = some (depth, saved))
    (base : KostenRestZeile) (test cond body cleanup passes n : Nat)
    (fresh : ∀ p ∈ base.paesse, p.1 ≠ test) (bounded : n ≤ passes)
    (before : kostenRestAmOrt u depth r.pc r.funktion r.zaehler =
      some ((base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert r.zaehler))
    (sameStack : after.fortsetzungen = r.fortsetzungen)
    (sameName : after.funktion = r.funktion) (nextPC : after.pc = r.pc + 1)
    (counts : after.zaehler = Function.update r.zaehler test (some n))
    (atNext : ∀ z, kostenRestAmOrt u depth (r.pc + 1) r.funktion z =
      some ((⟨1 + cleanup + base.fest + cond,
        (test, body + 1 + cond + 1) :: base.paesse⟩ : KostenRestZeile).wert z))
    (budget : rahmenRestbudget u r = some rest) :
    ∃ next, rahmenRestbudget u after = some next ∧ next + 1 ≤ rest := by
  apply rahmenRestbudget_lokalerSchritt active budget
  intro _
  refine ⟨sameStack, ?_⟩
  intro d saved' current actual here
  obtain rfl : depth = d := congrArg Prod.fst (Option.some.inj (stack.symm.trans actual))
  have currentEq := Option.some.inj (before.symm.trans here)
  rw [← currentEq, nextPC, sameName, counts]
  exact ⟨_, atNext _, kostenRestZeile_startSchritt base r.zaehler test cond body cleanup passes n
    fresh bounded⟩

/-- A range whose bounds are empty skips the whole loop without changing
    any counter. The reachable continuation may use less than the reserved tail. -/
theorem kostenRestZeile_startLeer (base next : KostenRestZeile)
    (counts : Nat → Option Nat) (cond cleanup body passes : Nat)
    (samePasses : next.paesse = base.paesse) (bounded : next.fest ≤ base.fest) :
    next.wert counts + 1 ≤
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
  rw [kostenRestZeile_wert_zahle]
  simp only [KostenRestZeile.wert, samePasses]
  omega

private theorem schleifenStart_effekt {b : Befehl} (r : Rahmen)
    (art : kostenTaktart b = .schleifenStart) (running : (b.auswerten r).Aktiv) :
    let out := b.auswerten r
    out.fortsetzungen = r.fortsetzungen ∧ out.funktion = r.funktion ∧
      (∃ src distance value, b = .setzePasszahl src distance ∧ r.zahl src = some value ∧
        out.pc = r.pc + 1 ∧ out.zaehler =
          Function.update r.zaehler (r.pc + distance) (some value.zahl.wert.toNat)) ∨
    out.fortsetzungen = r.fortsetzungen ∧ out.funktion = r.funktion ∧
      ∃ lower upper index skip shadow missing,
        b = .forAnfang lower upper index skip shadow missing ∧
        ((out.pc = r.pc + skip ∧ out.zaehler = r.zaehler) ∨
          ∃ a z, r.zahl lower = some a ∧ r.zahl upper = some z ∧ a.zahl.wert < z.zahl.wert ∧
            out.pc = r.pc + 1 ∧ out.zaehler =
              Function.update r.zaehler (r.pc + 1) (some (z.zahl.wert - a.zahl.wert).toNat)) := by
  dsimp only
  rcases (kostenTaktart_schleifenStart_iff b).mp art with
    ⟨src, distance, rfl⟩ | ⟨lower, upper, index, skip, shadow, missing, rfl⟩
  · cases read : r.zahl src with
    | none =>
      simp only [Befehl.auswerten, read, Rahmen.halt, Rahmen.Aktiv, reduceCtorEq] at running
      exact running.1.elim
    | some value =>
      exact .inl ⟨by simp only [Befehl.auswerten, read],
        by simp only [Befehl.auswerten, read], src, distance, value, rfl, read,
        by simp only [Befehl.auswerten, read], by simp only [Befehl.auswerten, read]⟩
  · have haltFalse (reason : Abschluss) (closed :
        (Befehl.forAnfang lower upper index skip shadow missing).auswerten r = r.halt reason) :
        False := by
      rw [closed] at running
      cases running.1
    cases readLower : r.zahl lower with
    | none =>
      exact (haltFalse .ungueltigerWert (by
        simp only [Befehl.auswerten, Id.run, Id.run_pure, readLower]
        rfl)).elim
    | some a =>
      cases readUpper : r.zahl upper with
      | none =>
        exact (haltFalse .ungueltigerWert (by
          simp only [Befehl.auswerten, Id.run, Id.run_pure, readLower, readUpper]
          rfl)).elim
      | some z =>
        by_cases rejected : (shadow || (missing && decide (a.zahl.wert < z.zahl.wert))) = true
        ·           exact (haltFalse .ungueltigerBereich (by
            simp only [Befehl.auswerten, Id.run, Id.run_pure, readLower, readUpper, rejected, if_true]
            rfl)).elim
        by_cases empty : z.zahl.wert ≤ a.zahl.wert
        · simp only [Befehl.auswerten, Id.run, Id.run_pure, readLower, readUpper, if_neg rejected,
            if_pos empty]
          exact .inr ⟨rfl, rfl, lower, upper, index, skip, shadow, missing, rfl, .inl ⟨rfl, rfl⟩⟩
        cases converted : wertIn index a.pack with
        | none =>
          exact (haltFalse .ungueltigerWert (by
            simp only [Befehl.auswerten, Id.run, Id.run_pure,
              readLower, readUpper, if_neg rejected, if_neg empty, converted]
            rfl)).elim
        | some initial =>
          simp only [Befehl.auswerten, Id.run, Id.run_pure, readLower, readUpper, if_neg rejected,
            if_neg empty, converted]
          exact .inr ⟨rfl, rfl, lower, upper, index, skip, shadow, missing, rfl,
            .inr ⟨a, z, readLower, readUpper, lt_of_not_ge empty, rfl, rfl⟩⟩

/-- Debit a loaded setup tick once the profile identifies its setup reservation,
    the first condition or test, and the destination of an empty range. -/
theorem kostenRestSchleifenStart_imTakt
    {P : Plattform} {u : UnitMitSchranken} {ρ : Lauf (einheitMitSchranken P u)}
    {t : Nat} {c : Kontext} {s after : Zustand} {b : Befehl}
    (tick : KostenEigentakt ρ t c s after b) (art : kostenTaktart b = .schleifenStart)
    (installed : KostenEinrichtung u.baum b (s.lokal c))
    (aligned : let r := s.lokal c
      ∀ depth current,
        kostenRestAmOrt u.baum depth r.pc r.funktion r.zaehler = some current →
        ∃ (base : KostenRestZeile) (test cond body cleanup passes : Nat),
          (∀ p ∈ base.paesse, p.1 ≠ test) ∧
          (∀ n, (kostenGrenzen u.baum).zaehler test n → n ≤ passes) ∧
          (∀ src distance, b = .setzePasszahl src distance → test = r.pc + distance) ∧
          current = (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert
            r.zaehler ∧
          (∀ counts, kostenRestAmOrt u.baum depth (r.pc + 1) r.funktion counts =
            some ((⟨1 + cleanup + base.fest + cond,
              (test, body + 1 + cond + 1) :: base.paesse⟩ : KostenRestZeile).wert counts)) ∧
          ∀ lower upper index skip shadow missing,
            b = .forAnfang lower upper index skip shadow missing →
            test = r.pc + 1 ∧ ∃ exit : KostenRestZeile,
              exit.paesse = base.paesse ∧ exit.fest ≤ base.fest ∧
              kostenRestAmOrt u.baum depth (r.pc + skip) r.funktion r.zaehler =
                some (exit.wert r.zaehler)) :
    KostenRestAbnahme u.baum c s after := by
  let r := s.lokal c
  let out := b.auswerten r
  apply tick.restAbnahme_ausUebertrag (next := out)
  · rcases (kostenTaktart_schleifenStart_iff b).mp art with
      ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;> intro _ <;> rfl
  intro active rest budget
  apply rahmenRestbudget_lokalerSchritt active budget
  intro running
  have effect := schleifenStart_effekt r art running
  refine ⟨effect.elim And.left And.left, ?_⟩
  intro depth saved current stack here
  obtain ⟨base, test, cond, body, cleanup, passes, fresh, boundAtTest, whileAddress, source,
    successor, rangeAddress⟩ := aligned depth current here
  have advance (n : Nat) (bounds : (kostenGrenzen u.baum).zaehler test n)
      (sameName : out.funktion = r.funktion) (nextPC : out.pc = r.pc + 1)
      (counts : out.zaehler = Function.update r.zaehler test (some n)) :
      ∃ next, kostenRestAmOrt u.baum depth out.pc out.funktion out.zaehler = some next ∧
        next + 1 ≤ current := by
    rw [nextPC, sameName, counts, source]
    exact ⟨_, successor _, kostenRestZeile_startSchritt base r.zaehler test cond body cleanup
      passes n fresh (boundAtTest n bounds)⟩
  rcases effect with ⟨_, sameName, src, distance, value, same, read, nextPC, counts⟩ |
    ⟨_, sameName, lower, upper, index, skip, shadow, missing, same, empty | nonempty⟩
  · have address := whileAddress src distance same
    have installedBound := installed.gueltig
    rw [same] at installedBound
    exact advance _ (address.symm ▸ installedBound value read) sameName nextPC
      (address.symm ▸ counts)
  · obtain ⟨_, exit, shape, bounded, atExit⟩ := rangeAddress lower upper index skip shadow missing same
    rw [empty.1, sameName, empty.2, source]
    exact ⟨_, atExit, kostenRestZeile_startLeer base exit r.zaehler cond cleanup body passes shape bounded⟩
  · obtain ⟨a, z, readLower, readUpper, ordered, nextPC, counts⟩ := nonempty
    have address := (rangeAddress lower upper index skip shadow missing same).1
    have installedBound := installed.gueltig
    rw [same] at installedBound
    exact advance _ (address.symm ▸ (installedBound a z readLower readUpper ordered).1)
      sameName nextPC (address.symm ▸ counts)

end Gabbro.Core.Beobachtung
