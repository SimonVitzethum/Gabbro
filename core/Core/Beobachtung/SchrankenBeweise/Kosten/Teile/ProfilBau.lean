module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.ProfilQuellen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A sequential prefix reserves one tick per instruction and decreases along
    every forward edge in it. -/
theorem ProfilGueltig_vor (code : List Befehl) (tail : KostenRestZeile)
    (extra : Nat) (pc : Nat) (counts : Nat → Option Nat)
    (cost : Nat) (costBound : extra + code.length ≤ cost) :
    ProfilGueltig code ((tail.zahle extra).vor code.length) pc tail cost counts := by
  unfold ProfilGueltig
  constructor
  · exact KostenRestZeile.vor_laenge _ _
  constructor
  · intro i below
    rw [KostenRestZeile.vor_laenge] at below
    have value := KostenRestZeile.vor_wert? (tail.zahle extra) code.length i below counts
    rw [value]
    simp only [Option.getD_some, KostenRestZeile.zahle_wert]
    omega
  · intro offset b target below head targetMember advance
    rw [KostenRestZeile.vor_laenge] at below
    have srcValue := KostenRestZeile.vor_wert? (tail.zahle extra) code.length offset below counts
    rw [srcValue]
    simp only [Option.getD_some, KostenRestZeile.zahle_wert]
    constructor
    · intro inside
      rw [KostenRestZeile.vor_laenge] at inside
      have targetBelow : target - pc < code.length := by omega
      have dstValue := KostenRestZeile.vor_wert? (tail.zahle extra) code.length (target - pc) targetBelow counts
      rw [dstValue]
      simp only [Option.getD_some, KostenRestZeile.zahle_wert]
      omega
    · intro outside
      omega

end Gabbro.Core.Beobachtung
