module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RestLaderZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The loader's derived table at full depth prices its dispatch exactly as the
    estimate does. -/
private theorem laderTabelle {u : Ast.Unit} {derived : KostenTabelle} {entry : Nat}
    (computed : kostenEbene u (kostenTiefe u) = some derived)
    (start : schaetzeEintritt derived u = some entry) :
    ∃ main, derived.lookup mainName = some main ∧
      entry = summeDeklarationen u.2 + befehlKosten (.starte mainName) + main +
        befehlKosten .ende := by
  unfold schaetzeEintritt at start
  cases found : derived.lookup mainName with
  | none => simp only [found, Option.bind_none, reduceCtorEq] at start
  | some main =>
      refine ⟨main, found, ?_⟩
      simpa only [found, Option.bind_some] using (Option.some.inj start).symm

/-- At a loader-start cut the entry context owns a fresh frame, so its budget is
    exactly the reservation of the first unit slot and stays under the estimate. -/
theorem kostenRestLader_eintritt {P : Plattform} {u : UnitMitSchranken}
    {tab : KostenTabelle} {z : Wirkungsklasse → KlassenKostenzeile} {E : Nat}
    (accepted : EndlichAkzeptiertAussage P u tab z)
    (estimate : schaetzeEinheit z tab u.baum = some E)
    {h : Katalog.Umgebung} {ρ : Lauf (einheitMitSchranken P u)}
    (run : Laeufe (einheitMitSchranken P u) h ρ)
    {a b : Nat} {s : Zustand} (segment : EintrittSegmentAussage P u ρ a b)
    (loader : a = 0) (cut : ρ.zeit.zustand a = some s) :
    KostenRestInvariant u.baum eintritt s E 0 := by
  obtain ⟨derived, entry, computed, start, bound⟩ := kostenEbene_ausEstimate estimate
  obtain ⟨main, found, entryEq⟩ := laderTabelle computed start
  obtain ⟨pc, stack, funkt, counts, stopped, returned⟩ :=
    startRahmenFelder segment loader run cut
  subst pc
  subst stack
  subst funkt
  subst counts
  subst stopped
  subst returned
  refine ⟨kostenRestAmOrt u.baum (kostenTiefe u.baum) 0 none (fun _ => none), ?_, ?_⟩
  · simp only [zustandRestbudget, rahmenRestbudget, Option.isSome_none, Bool.false_or,
      if_false, Option.bind_eq_bind, Option.bind_some, Option.join, id_eq,
      Nat.zero_add]
    exact rfl
  · have rowBound := kostenRestAmOrt_null_le_eintritt (u := u.baum) (depth := kostenTiefe u.baum)
      (table := derived) (main := main) computed found (counts := fun _ => none)
    rw [entryEq] at bound
    exact (rowBound (by rfl)).trans bound

end Gabbro.Core.Beobachtung
