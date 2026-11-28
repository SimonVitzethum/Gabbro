module

public import Core.Ast.Semantik.Runtime.Faden.Async.Publication
public import Core.Ast.Semantik.Elaborierung
public import Core.Verfeinerung.Erfuellbar
public import Core.Verfeinerung.Formen.Abdeckung
public import Core.Maschine.Start
public import Core.Katalog.Erfuellbar
public import Core.Verfeinerung.Abnahme.LockFree

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine I
open Gabbro.Core.Katalog

/-- The pinned publication duty is false as stated. It quantifies over an arbitrary
    binding, so a binding that never names a return site cannot satisfy its conclusion.
    A runnable unit whose ideal run crashes at the first cut, together with a sight that
    reads that crash as a decoded poll commit, makes every premise true while the
    required return site does not exist. -/
theorem asyncExecutorPollPublication_widerlegt :
    ∃ (U : AsyncPollLibrary) (binding : AsyncPollPublicationBinding U 0),
      ¬ AsyncExecutorPollPublicationAussage U binding := by
  let E : Einheit := Fragment.leer.einheit Plattform.x86_64
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ =>
    ⟨fun _ => ⟨0, false, false, [], fun _ => 0⟩, fun _ _ => none, fun _ _ => none⟩
  let h : Gabbro.Core.Katalog.Umgebung := Umgebung.referenz E.katalog 1 sicht
  let hw : HwLauf := Umgebung.referenzLauf E.katalog 1 sicht
  have fair : FairLaeufe E.katalog h hw :=
    Umgebung.referenz_fair E.katalog 1 sicht Plattform.x86_64.katalog_wohlgeformt
      (Nat.zero_lt_succ _)
  have image : E.bild.gueltig E.katalog.plattform.ziel := by
    refine ⟨List.Mem.head _, ?_, ?_⟩
    · intro a byte present
      change (if a = 0 then some 0 else none) = some byte at present
      split at present
      · rename_i atZero
        subst a
        exact Nat.pow_pos (Nat.zero_lt_succ _)
      · cases present
    · intro a mem
      have ha : a = 0 := List.mem_singleton.mp mem
      subst a
      exact ⟨0, rfl⟩
  obtain ⟨s, admissible⟩ := zulStart_erfuellbar (bild := E.bild) fair.hardware image
  have passt : startRegionVoll E.schranken.speicher s = false := by rfl
  let z := (I.startzustand E s).2
  have loaded : E.laden s (h.lade E.bild) = some z := by
    rw [Fragment.laden_ideal Fragment.leer Plattform.x86_64 .leer fair.hardware admissible]
    simp only [I.start, passt, Bool.false_eq_true, if_false]
    rfl
  have persistence : E.katalog.enthaelt .persistence := by
    change .persistence ∈ (ZielZeilen ++ .persistence :: _ : List Zeile)
    exact List.mem_append.mpr (Or.inr (List.Mem.head _))
  obtain ⟨ρ, _, runρ, _, _, _, _, _, crash0, _⟩ :=
    absturz_laeufe_erfuellbar (E := E) admissible fair persistence loaded passt
  have pflicht : SimPflichten E :=
    (Fragment.simBasis Fragment.leer Plattform.x86_64).mit_formen
      (sim_formen Fragment.leer Plattform.x86_64)
  obtain ⟨η, ideal, matched, _, env⟩ := laufabgleich pflicht.abgleich runρ passt
  have spur0 : η.zeit.spur 0 = some (.absturz, absturzSpur) := by
    have aligned : SpurAbgleich (some (.absturz, absturzSpur)) (η.zeit.spur 0) := by
      simpa only [crash0] using matched.spur 0
    rcases aligned.ideales_etikett with idle | step
    · rw [idle] at aligned
      cases aligned
    · exact step
  let decoder : EffektSicht Zelle Int PUnit (LockFreeTakt _root_.Unit _root_.Unit _root_.Unit) :=
    { lesen := fun
        | none => none
        | some (.absturz, _) => some ⟨none, some ((), (), ()), none⟩
        | some _ => none
      leer := rfl
      privat := by intro c w; rfl }
  let U : AsyncPollLibrary :=
    ⟨E, _root_.Unit, _root_.Unit, _root_.Unit, _root_.Unit, fun _ => False, decoder,
      fun _ => (), (), fun _ _ _ _ => True⟩
  let binding : AsyncPollPublicationBinding U 0 :=
    { scheduler := fun _ => AsyncExecutorState.start 0
      operation := fun _ => .returnPoll 0 .pending
      reply := fun _ => .task 0
      owner := fun _ => Kontext.faden 0
      returnSite := fun _ => none
      published := fun _ _ => none }
  refine ⟨U, binding, ?_⟩
  intro aussage
  have commit : (U.sicht.lesen (η.zeit.spur 0)).bind LockFreeTakt.punkt =
      some ((), (), ()) := by
    rw [spur0]
    change (decoder.lesen (some (.absturz, absturzSpur))).bind LockFreeTakt.punkt =
      some ((), (), ())
    rfl
  have concrete : Maschine.Laeufe U.einheit η.umgebung ρ := by
    rw [env]
    change Maschine.Laeufe E h ρ
    exact runρ
  have conclusion := aussage η ρ ideal concrete matched 0 () () () 0 .pending 0
    commit rfl rfl
  rcases conclusion with ⟨site, take, join, missing, _⟩
  change binding.returnSite () = some site at missing
  cases missing

end Gabbro.Core.Ast.Semantik
