module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Schleife.LoopSupplyF
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The static input still required at a loop test: every depth of a unit's
    profile supplies the test row, its body successor and its exit row. -/
def SchleifenTestSupplyAussage : Prop :=
  ∀ (u : Ast.Unit) (depth : Nat) {rows : List (Option KostenRestOrt)},
    unitRestProfil u depth = some rows →
      LoopTestSupplyF 0 (programm u).code (fun i => rows[i]?.join)

/-- With the static supply in hand, the test tick discharges its pinned
    residual-budget obligation. -/
theorem kostenRestSchleifenTest_ausSupply (supply : SchleifenTestSupplyAussage) :
    KostenRestSchleifenTestAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered installed art
  rcases (kostenTaktart_schleifenTest_iff b).mp art with
    ⟨src, skip, handler, rfl⟩ | ⟨skip, handler, rfl⟩
  · refine kostenRestSchleifenTest_imTakt (tick := tick)
      (test := Or.inl ⟨src, handler, rfl⟩) (aligned := ?_)
    intro depth current here
      obtain ⟨rows, place, profile, slot, owner, value⟩ := kostenRestAmOrt_zeilenform here
      obtain ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks, exitShape,
        exitTicks, atBody, atExit⟩ :=
        (supply u.baum depth profile) (s.lokal c).pc b tick.kopf rfl place (by
          simpa only [slot] using (Option.some.inj slot))
      refine ⟨place.zeile, bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks,
        exitShape, exitTicks, value, ?_, ?_⟩
      · intro counts
        unfold kostenRestAmOrt
        simp only [profile, Option.bind_eq_bind, Option.bind_some, Option.join_some]
        rw [show rows[(s.lokal c).pc + 1]?.join = some ⟨place.name, bodyRow⟩ by
          simpa only using atBody]
        simp only [Option.bind_some, if_pos (by rfl : place.name.map Subtype.val =
          ((s.lokal c).funktion).map Subtype.val)]
        simp only [KostenRestOrt.zeile]
        -- the owner agreement comes from `here`
        have agree : place.name.map Subtype.val = ((s.lokal c).funktion).map Subtype.val := owner
        simp only [agree, if_true]
      · intro counts
        unfold kostenRestAmOrt
        simp only [profile, Option.bind_eq_bind, Option.bind_some, Option.join_some]
        rw [show rows[(s.lokal c).pc + skip]?.join = some ⟨place.name, exitRow⟩ by
          simpa only [kostenTestWeite] using atExit]
        have agree : place.name.map Subtype.val = ((s.lokal c).funktion).map Subtype.val := owner
        simp only [agree, if_true, KostenRestOrt.zeile]
  · refine kostenRestSchleifenTest_imTakt (tick := tick)
      (test := Or.inr ⟨handler, rfl⟩) (aligned := ?_)
    intro depth current here
      obtain ⟨rows, place, profile, slot, owner, value⟩ := kostenRestAmOrt_zeilenform here
      obtain ⟨bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks, exitShape,
        exitTicks, atBody, atExit⟩ :=
        (supply u.baum depth profile) (s.lokal c).pc b tick.kopf rfl place (by
          simpa only [slot] using (Option.some.inj slot))
      refine ⟨place.zeile, bodyRow, exitRow, cycle, outer, shape, bodyShape, bodyTicks,
        exitShape, exitTicks, value, ?_, ?_⟩
      · intro counts
        unfold kostenRestAmOrt
        simp only [profile, Option.bind_eq_bind, Option.bind_some, Option.join_some]
        rw [show rows[(s.lokal c).pc + 1]?.join = some ⟨place.name, bodyRow⟩ by
          simpa only using atBody]
        have agree : place.name.map Subtype.val = ((s.lokal c).funktion).map Subtype.val := owner
        simp only [agree, if_true, KostenRestOrt.zeile]
      · intro counts
        unfold kostenRestAmOrt
        simp only [profile, Option.bind_eq_bind, Option.bind_some, Option.join_some]
        rw [show rows[(s.lokal c).pc + skip]?.join = some ⟨place.name, exitRow⟩ by
          simpa only [kostenTestWeite] using atExit]
        have agree : place.name.map Subtype.val = ((s.lokal c).funktion).map Subtype.val := owner
        simp only [agree, if_true, KostenRestOrt.zeile]

  end Gabbro.Core.Beobachtung
