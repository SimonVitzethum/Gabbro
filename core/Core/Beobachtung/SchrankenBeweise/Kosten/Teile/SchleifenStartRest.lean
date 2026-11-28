module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem kostenStartSummen_mono (l : List (Nat × Nat)) (f g : Nat → Nat)
    (h : ∀ t, f t ≤ g t) :
    (l.map fun x => f x.1 * x.2).sum ≤ (l.map fun x => g x.1 * x.2).sum := by
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; exact le_rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_right x.2 (h x.1)) ih

private theorem kostenStartZeile_wert_mono (row : KostenRestZeile)
    {counts counts' : Nat → Option Nat}
    (h : ∀ t, (counts t).getD 0 ≤ (counts' t).getD 0) :
    row.wert counts ≤ row.wert counts' := by
  unfold KostenRestZeile.wert
  exact Nat.add_le_add_left
    (kostenStartSummen_mono row.paesse
      (fun t => (counts t).getD 0) (fun t => (counts' t).getD 0) h) _

/-- Amortised step of a loop setup. The new counter is bounded by the static
    pass reservation and every enclosing counter is unchanged or smaller, so
    the row reached after the setup fits under the setup row. -/
theorem kostenRestZeile_startSchritt (base nextRow : KostenRestZeile)
    (counts counts' : Nat → Option Nat) (test cycle passes n cond cleanup body : Nat)
    (tailP : List (Nat × Nat))
    (hb : base.paesse = tailP)
    (hn : nextRow.paesse = (test, cycle) :: tailP)
    (hf : nextRow.fest = 1 + cleanup + base.fest + cond)
    (hcycle : cycle = body + 1 + cond + 1)
    (read : counts' test = some n) (hle : n ≤ passes)
    (hmono : ∀ q, (counts' q).getD 0 ≤ (counts q).getD 0) :
    nextRow.wert counts' + 1 ≤
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
  have tailLe := kostenStartSummen_mono tailP
    (fun t => (counts' t).getD 0) (fun t => (counts t).getD 0) hmono
  have mulle : n * (body + 1 + cond + 1) ≤ passes * (body + 1 + cond + 1) :=
    Nat.mul_le_mul_right _ hle
  rw [kostenStartZeile_wert_zahle]
  unfold KostenRestZeile.wert
  rw [hb, hn, hf, hcycle]
  simp only [List.map_cons, List.sum_cons, read, Option.getD_some, Nat.succ_mul]
  unfold schleifenTestRest
  omega

/-- An empty range lands on the continuation row without installing a counter.
    Its reservation is still at least two ticks. -/
theorem kostenRestZeile_startLeer (base : KostenRestZeile)
    (counts counts' : Nat → Option Nat) (cond cleanup body passes : Nat)
    (hmono : ∀ q, (counts' q).getD 0 ≤ (counts q).getD 0) :
    base.wert counts' + 1 ≤
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
  have mono := kostenStartZeile_wert_mono base hmono
  rw [kostenStartZeile_wert_zahle]
  unfold schleifenTestRest
  omega

/-- The profile supply at a loop-start tick. The installed row is the static
    loop reservation; the reached row either carries the installed counter, is
    the continuation after an empty range, or is absent at a halt. -/
def schleifenStartZeilenPflicht : Prop :=
  ∀ (P : Plattform) (u : UnitMitSchranken) (c : Kontext) (s after : Zustand)
    (b : Befehl) (t : Nat) (ρ : Lauf (einheitMitSchranken P u)),
    KostenEigentakt ρ t c s after b → kostenTaktart b = .schleifenStart →
    ∃ (saved : Nat) (base : KostenRestZeile) (cond cleanup body passes : Nat)
      (tailP : List (Nat × Nat)) (counts counts' : Nat → Option Nat),
      base.paesse = tailP ∧
      zustandRestbudget u.baum c s =
        some (saved + (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts) ∧
      ((∃ src distance, b = .setzePasszahl src distance) ∨
        (∃ low upper index skip shadow missing,
          b = .forAnfang low upper index skip shadow missing)) ∧
      ((zustandRestbudget u.baum c after = some 0) ∨
        (∃ (test n : Nat) (nextRow : KostenRestZeile),
          zustandRestbudget u.baum c after = some (saved + nextRow.wert counts') ∧
          nextRow.paesse = (test, body + 1 + cond + 1) :: tailP ∧
          nextRow.fest = 1 + cleanup + base.fest + cond ∧
          counts' test = some n ∧ n ≤ passes ∧
          (∀ q, (counts' q).getD 0 ≤ (counts q).getD 0)) ∨
        (zustandRestbudget u.baum c after = some (saved + base.wert counts') ∧
          (∀ q, (counts' q).getD 0 ≤ (counts q).getD 0)))

/-- The loop-start tick obligation follows once the profile supplies these rows. -/
theorem kostenRestSchleifenStart_ausZeilen (zeilen : schleifenStartZeilenPflicht) :
    KostenRestSchleifenStartAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest hrest
  obtain ⟨saved, base, cond, cleanup, body, passes, tailP, counts, counts',
    hb, budgetVor, instruction, outcome⟩ := zeilen P u c s after b t ρ tick art
  have restEq : rest = saved +
      (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts :=
    Option.some.inj (hrest.symm.trans budgetVor)
  rcases outcome with halted | installed | empty
  · refine ⟨0, halted, ?_⟩
    rw [restEq]
    have wertPos : 1 ≤ (base.zahle (cond + schleifenTestRest cond body cleanup passes + 1)).wert counts := by
      rw [kostenStartZeile_wert_zahle]
      unfold KostenRestZeile.wert
      unfold schleifenTestRest
      omega
    omega
  · obtain ⟨test, n, nextRow, budgetNach, hn, hf, read, hle, hmono⟩ := installed
    refine ⟨saved + nextRow.wert counts', budgetNach, ?_⟩
    rw [restEq]
    have step := kostenRestZeile_startSchritt base nextRow counts counts'
      test (body + 1 + cond + 1) passes n cond cleanup body tailP
      hb hn hf rfl read hle hmono
    omega
  · obtain ⟨budgetNach, hmono⟩ := empty
    refine ⟨saved + base.wert counts', budgetNach, ?_⟩
    rw [restEq]
    have step := kostenRestZeile_startLeer base counts counts' cond cleanup body passes hmono
    omega

end Gabbro.Core.Beobachtung
