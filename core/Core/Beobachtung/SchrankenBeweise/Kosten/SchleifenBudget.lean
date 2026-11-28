module

public import Core.Beobachtung.SchrankenBeweise.KostenSchaetzer
public import Core.Beobachtung.SchrankenBeweise.Kosten.FensterSchritt
public import Core.Ast.Program.Loops

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Katalog Maschine

theorem fragmentKosten_laenge (p : Fragment) : fragmentKosten p = p.code.length := by
  have count (code : List Befehl) (start : Nat) :
      code.foldl (fun acc b => acc + befehlKosten b) start = start + code.length := by
    induction code generalizing start with
    | nil => exact (Nat.add_zero start).symm
    | cons b rest ih =>
      rw [List.foldl_cons, ih]
      simp only [befehlKosten, Wirkungsklasse.kostenZeile_kosten, List.length_cons]
      omega
  exact (count p.code 0).trans (Nat.zero_add _)

/-- Cost still reserved at the test instruction. One final test and the exit
    cleanup are reserved even with no passes left. Each pass also pays for
    the body, back edge, next condition evaluation and next test. -/
def schleifenTestRest (condition body cleanup passes : Nat) : Nat :=
  1 + cleanup + passes * (body + 1 + condition + 1)

theorem schleifenTestRest_monoton (condition body cleanup : Nat) {n m : Nat} (le : n ≤ m) :
    schleifenTestRest condition body cleanup n ≤ schleifenTestRest condition body cleanup m :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _

/-- The test budget pays one actual tick and the potential of the selected
    successor. A taken branch reserves the body and the back edge separately
    from the subsequent condition and test. -/
theorem schleifenTestRest_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t skip : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int} {b : Befehl}
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some b)
    (test : (∃ src handler, b = .whileTest src skip handler) ∨
      ∃ handler, b = .forTest skip handler)
    (condition body cleanup : Nat) :
    let before := s.lokal c
    let out := after.lokal c
    let testRest := schleifenTestRest condition body cleanup (before.zaehler before.pc |>.getD 0)
    (¬ out.Aktiv ∧ 1 ≤ testRest) ∨
      (out.Aktiv ∧ out.pc = before.pc + skip ∧ out.fortsetzungen = before.fortsetzungen ∧
        cleanup + 1 ≤ testRest) ∨
      ∃ next, out.Aktiv ∧ out.pc = before.pc + 1 ∧ out.fortsetzungen = before.fortsetzungen ∧
        out.zaehler before.pc = some next ∧
        body + 1 + condition + schleifenTestRest condition body cleanup next + 1 ≤ testRest := by
  obtain ⟨_, _, active, _⟩ := kostenRahmen_imTakt first last tick
  have pureTransfer : ∀ v, b.uebertrag (s.lokal c) s.regionLive v = b.auswerten (s.lokal c) := by
    rcases test with ⟨src, handler, rfl⟩ | ⟨handler, rfl⟩ <;> intro _ <;> rfl
  have outcome : (s.lokal c).Schleifentest skip (after.lokal c) := by
    rcases kostenUebertrag_imTakt first last tick lookup pureTransfer with halted | moved
    · exact .inl halted
    · rw [moved]
      rcases test with ⟨src, handler, rfl⟩ | ⟨handler, rfl⟩
      · exact whileTest_schleifentest _ active _ _ _
      · exact forTest_schleifentest _ active _ _
  dsimp only
  rcases outcome with halted | ⟨live, exited, stack⟩ | ⟨next, consumed, live, entered, stack, remaining⟩
  · exact .inl ⟨halted, by unfold schleifenTestRest; omega⟩
  · exact .inr (.inl ⟨live, exited, stack, by unfold schleifenTestRest; omega⟩)
  · refine .inr (.inr ⟨next, live, entered, stack, remaining, ?_⟩)
    simp only [consumed, Option.getD_some, schleifenTestRest, Nat.succ_mul]
    omega

/-- On either elaborated back edge, the charged step halts or moves to the
    next condition check in the same activation, keeping its reduced counter. -/
theorem schleifenRueckkante_imTakt {P : Plattform} {u : UnitMitSchranken}
    {ρ : Lauf (einheitMitSchranken P u)} {t jump : Nat} {s after : Zustand} {c : Kontext}
    {spurv : SchrittSpur Zelle Int} {b : Befehl}
    (first : ρ.zeit.zustand t = some s) (last : ρ.zeit.zustand (t + 1) = some after)
    (tick : ρ.zeit.spur t = some (.kontext c (), spurv))
    (lookup : (programm u.baum).code[(s.lokal c).pc]? = some b)
    (back : b = .zurueckSprung jump ∨ ∃ index, b = .forNaechster jump index) :
    let before := s.lokal c
    let out := after.lokal c
    ¬ out.Aktiv ∨ (out.Aktiv ∧ out.pc = before.pc - jump ∧
      out.fortsetzungen = before.fortsetzungen ∧ out.zaehler = before.zaehler) := by
  obtain ⟨_, _, active, _⟩ := kostenRahmen_imTakt first last tick
  have pureTransfer : ∀ v, b.uebertrag (s.lokal c) s.regionLive v = b.auswerten (s.lokal c) := by
    rcases back with rfl | ⟨index, rfl⟩ <;> intro _ <;> rfl
  dsimp only
  rcases kostenUebertrag_imTakt first last tick lookup pureTransfer with halted | moved
  · exact .inl halted
  · rw [moved]
    rcases back with rfl | ⟨index, rfl⟩
    · exact .inr ⟨active, rfl, rfl, rfl⟩
    · exact forNaechster_rueckkante _ active _ _

private theorem schleifenTestRest_aufteilen (condition body cleanup passes : Nat) :
    condition + schleifenTestRest condition body cleanup passes =
      (passes + 1) * (condition + 1) + passes * (body + 1) + cleanup := by
  unfold schleifenTestRest
  rw [show body + 1 + condition + 1 = (body + 1) + (condition + 1) by omega,
    Nat.mul_add, Nat.succ_mul]
  omega

/-- The while estimate funds the initial bound, setup and condition, then
    starts the test potential with the statically admitted pass count. -/
theorem schaetzeWhile_testRest (a : Surface.BoundedWhileArgs scope result)
    {oracle : Identifier → Nat → Option Nat} {body : Nat}
    (estimatedBody : schaetzeBracedBlock oracle a.body = some body) :
    schaetzeStmt oracle (.whileBounded a.condition a.bound a.staticBound
      a.nonnegative a.overflow a.body) =
      some (fragmentKosten (expr 0 a.bound) + 1 + fragmentKosten (expr 0 a.condition) +
        schleifenTestRest (fragmentKosten (expr 0 a.condition)) body 0 (boundSchranke a.bound)) := by
  simp only [schaetzeStmt, estimatedBody, Option.bind_eq_bind, Option.bind_some,
    Wirkungsklasse.kostenZeile_kosten, Option.some.injEq]
  have split := schleifenTestRest_aufteilen (fragmentKosten (expr 0 a.condition))
    body 0 (boundSchranke a.bound)
  simp only [Nat.add_zero] at split
  omega

/-- The range estimate funds both operands and setup, then starts the test
    potential with a cleanup instruction and no separate condition code. -/
theorem schaetzeFor_testRest (a : Surface.ForRangeArgs scope result)
    {oracle : Identifier → Nat → Option Nat} {body : Nat}
    (estimatedBody : schaetzeBracedBlock oracle a.body = some body) :
    schaetzeStmt oracle (.forRange a.name a.ordinary a.lower a.upper a.staticBounds
      a.overflow a.body) =
      some (fragmentKosten (expr 0 a.lower) + fragmentKosten (expr 1 a.upper) + 1 +
        schleifenTestRest 0 body 1 (forSchranke a.lower a.upper)) := by
  simp only [schaetzeStmt, estimatedBody, Option.bind_eq_bind, Option.bind_some,
    Wirkungsklasse.kostenZeile_kosten, Option.some.injEq]
  have split := schleifenTestRest_aufteilen 0 body 1 (forSchranke a.lower a.upper)
  simp only [Nat.zero_add, Nat.mul_one] at split ⊢
  rw [split]
  omega

/-- At a typed while entry, the estimated test, setup and back-edge costs
     cover the loop whenever its body meets the estimated invocation cost. -/
theorem schaetzeWhile_terminiert (a : Surface.BoundedWhileArgs scope result)
    (oracle : Identifier → Nat → Option Nat) (frame : Rahmen) (env : Umgebung scope)
    (initial : frame.pc = 0) (active : frame.Aktiv) (typed : frame.traegt env)
    (checked : frame.WaechterHalten ((boundedWhileForm scope result).fragment a).code)
    (bodyBudget : Nat) (estimatedBody : schaetzeBracedBlock oracle a.body = some bodyBudget)
    (body : let f := (boundedWhileForm scope result).fragment a
      let test := (boundedWhileForm scope result).position a
      SchleifenKoerper f.code frame 0 f.code.length (test + 1) (f.code.length - 1) bodyBudget)
    (estimate : Nat)
    (estimated : schaetzeStmt oracle (.whileBounded a.condition a.bound a.staticBound
      a.nonnegative a.overflow a.body) = some estimate) :
    let f := (boundedWhileForm scope result).fragment a
    Binnen f.code estimate frame (SchleifenAusgang 0 f.code.length frame) := by
  obtain ⟨cost, out, spent, walk, exit⟩ :=
    boundedWhile_terminiert a frame env initial active typed bodyBudget checked body
  have passes : (a.bound.wert env).wert.toNat ≤ boundSchranke a.bound :=
    Int.toNat_le_toNat (a.bound.wert env).oben
  have rest := schleifenTestRest_monoton ((expr 0 a.condition).code.length) bodyBudget 0 passes
  have split := schleifenTestRest_aufteilen ((expr 0 a.condition).code.length)
    bodyBudget 0 (a.bound.wert env).wert.toNat
  simp only [schaetzeWhile_testRest a estimatedBody, fragmentKosten_laenge, Option.some.injEq] at estimated
  exact ⟨cost, out, by omega, walk, exit⟩

/-- At a typed range entry, the two endpoint evaluations, branch, increment
    and cleanup are covered by the static estimate of the range. -/
theorem schaetzeFor_terminiert (a : Surface.ForRangeArgs scope result)
    (oracle : Identifier → Nat → Option Nat) (frame : Rahmen) (env : Umgebung scope)
    (initial : frame.pc = 0) (active : frame.Aktiv) (typed : frame.traegt env)
    (checked : frame.WaechterHalten ((forRangeForm scope result).fragment a).code)
    (bodyBudget : Nat) (estimatedBody : schaetzeBracedBlock oracle a.body = some bodyBudget)
    (body : let f := (forRangeForm scope result).fragment a
      let test := (forRangeForm scope result).position a
      SchleifenKoerper f.code frame 0 f.code.length (test + 1) (f.code.length - 2) bodyBudget)
    (estimate : Nat)
    (estimated : schaetzeStmt oracle (.forRange a.name a.ordinary a.lower a.upper a.staticBounds
      a.overflow a.body) = some estimate) :
    let f := (forRangeForm scope result).fragment a
    Binnen f.code estimate frame (SchleifenAusgang 0 f.code.length frame) := by
  obtain ⟨cost, out, spent, walk, exit⟩ :=
    forRange_terminiert a frame env initial active typed bodyBudget checked body
  have passes : ((a.upper.wert env).wert - (a.lower.wert env).wert).toNat ≤
      forSchranke a.lower a.upper :=
    Int.toNat_le_toNat (Int.sub_le_sub (a.upper.wert env).oben (a.lower.wert env).unten)
  have rest := schleifenTestRest_monoton 0 bodyBudget 1 passes
  have runtimeBound : schleifenTestRest 0 bodyBudget 1
      ((a.upper.wert env).wert - (a.lower.wert env).wert).toNat =
      2 + ((a.upper.wert env).wert - (a.lower.wert env).wert).toNat * (bodyBudget + 2) := by
    rw [schleifenTestRest, Nat.add_zero, Nat.add_assoc bodyBudget 1 1]
  simp only [schaetzeFor_testRest a estimatedBody, fragmentKosten_laenge, Option.some.injEq] at estimated
  exact ⟨cost, out, by omega, walk, exit⟩

end Gabbro.Core.Beobachtung
