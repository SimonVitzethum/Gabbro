module

public import Core.Ast.Semantik.Runtime.Regeln
public import Core.Ast.Semantik.Runtime.Atom.Quellzeilen

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Beobachtung

private theorem eintrittArgumente_ausgaben {r e : Rahmen} {types : List (Ty .value)}
    (bound : r.eintrittArgumente types = some e) : e.ausgaben = r.ausgaben := by
  unfold Rahmen.eintrittArgumente at bound
  repeat' split at bound
  all_goals first | cases bound; rfl | cases bound

theorem Befehl.auswerten_ausgabe (b : Befehl) (r : Rahmen) (live : Nat → Bool) (frameOnly : b.Privat) :
    ∃ extra : List (Ausgabe Int),
      (b.auswerten r live).ausgaben = r.ausgaben ++ extra := by
  cases b with
  | emit channel source =>
    simp only [Befehl.auswerten]
    split
    · exact ⟨[], (List.append_nil _).symm⟩
    · rename_i value _
      exact ⟨[.wert channel value.zahl.wert], rfl⟩
  | release channel source secret lo hi =>
    simp only [Befehl.auswerten]
    split
    · exact ⟨[], (List.append_nil _).symm⟩
    · rename_i value _
      exact ⟨[.freigabe r.pc _ value], rfl⟩
  | zugriff form => cases form <;> rcases frameOnly with h | h | h | h | h | h <;> cases h
  | faden form => cases form <;> rcases frameOnly with h | h | h | h | h | h <;> cases h
  | aussen form => exact ⟨[], (List.append_nil _).symm⟩
  | _ =>
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    simp only [Befehl.auswerten, Rahmen.ruf, Rahmen.rueckkehr, Rahmen.setzeMass,
      Rahmen.pass, Rahmen.bindeRegion, Id.run, pure, Pure.pure, Monad.toApplicative]
    repeat' first
      | rfl
      | split
    all_goals
      try simp only [Rahmen.halt]
      apply eintrittArgumente_ausgaben
      assumption


theorem Zugriffsform.uebertrag_ausgaben (z : Zugriffsform) (r : Rahmen) (value : Int) :
    (z.uebertrag r value).ausgaben = r.ausgaben := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen]
  all_goals repeat' first | rfl | split

end Gabbro.Core.Ast.Semantik
