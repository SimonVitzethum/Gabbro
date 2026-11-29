module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.ProfilSuffix
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.VorZielBau
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.Restgrundlagen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenLiftung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every row of a profile is priced at or below a tail reservation. This is
    the obligation a continuation suffix has to meet before a band can hand a
    forward edge over to it. -/
def UnterProfil (rows : KostenRestProfil) (tail : KostenRestZeile)
    (counts : Nat → Option Nat) : Prop :=
  ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row → row.wert counts ≤ tail.wert counts

theorem UnterProfil.append {rowsL rowsR : KostenRestProfil} {tail : KostenRestZeile}
    {counts : Nat → Option Nat}
    (left : UnterProfil rowsL tail counts) (right : UnterProfil rowsR tail counts) :
    UnterProfil (rowsL ++ rowsR) tail counts := by
  intro i row found
  by_cases inside : i < rowsL.length
  · rw [List.getElem?_append_left inside] at found
    exact left i row found
  · exact right (i - rowsL.length) row (by
      rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at found
      exact found)

/-- A straight countdown band supplies every forward edge: an edge staying in
    the band spends the skipped ticks, and an edge leaving it pays the band's
    tail from a row that is at least one tick above that tail. -/
theorem vorSupplySuffixPlain_vor (code : List Befehl) (tail : KostenRestZeile)
    (extra pc : Nat) (counts : Nat → Option Nat) (suffix : KostenRestProfil)
    (innen : Vorziel.VorZielInnen code)
    (unter : UnterProfil suffix tail counts) (seamRow : ∃ row, suffix[0]? = some row) :
    VorSupplySuffixPlain code ((tail.zahle extra).vor code.length) suffix pc counts := by
  unfold VorSupplySuffixPlain
  refine ⟨KostenRestZeile.laengeVor _ _, ?_⟩
  intro i b target row head art member advance here
  have iBelow : i < code.length := (List.getElem?_eq_some_iff.mp head).1
  rw [KostenRestZeile.vor_get?, if_pos iBelow] at here
  have hrow : (tail.zahle extra).zahle (code.length - i) = row := Option.some.inj here
  subst row
  rw [Vorziel.vorZiele_shift] at member
  obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp member
  have targetEq : target = pc + z := by omega
  have inner := innen i b head art z hz
  subst target
  have tsub : pc + z - pc = z := by omega
  rw [tsub]
  by_cases zBelow : z < code.length
  · refine ⟨(tail.zahle extra).zahle (code.length - z), ?_, ?_⟩
    · rw [List.getElem?_append_left (by rw [KostenRestZeile.laengeVor]; exact zBelow)]
      rw [KostenRestZeile.vor_get?, if_pos zBelow]
    · simp only [KostenRestZeile.wertZahle]
      omega
  · have zEq : z = code.length := by omega
    subst z
    have atSeam : (((tail.zahle extra).vor code.length ++ suffix)[code.length]?) = suffix[0]? := by
      rw [List.getElem?_append_right (by rw [KostenRestZeile.laengeVor])]
      rw [KostenRestZeile.laengeVor, Nat.sub_self]
    obtain ⟨tailRow, htail⟩ := seamRow
    rw [atSeam, htail]
    simp only [Option.some.injEq]
    have bound := unter 0 tailRow htail
    refine ⟨tailRow, rfl, ?_⟩
    have srcBound : tail.wert counts + 1 ≤
        ((tail.zahle extra).zahle (code.length - i)).wert counts := by
      rw [KostenRestZeile.wertZahle, KostenRestZeile.wertZahle]
      have positive : 1 ≤ code.length - i := Nat.succ_le_iff.mpr (Nat.sub_pos_of_lt iBelow)
      omega
    omega

/-- Every straight-line statement profile is a countdown band, so it supplies
    its own forward edges and hands boundary crossings to the suffix. -/
theorem stmtRestProfil_supply_leaf (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil} (profile : stmtRestProfil oracle pc tail tree = some rows)
    (suffix : KostenRestProfil) (counts : Nat → Option Nat)
    (unter : UnterProfil suffix tail counts) (seamRow : ∃ row, suffix[0]? = some row)
    (leaf : IstBlattStmt tree) :
    VorSupplySuffixPlain (stmt tree).code rows suffix pc counts := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    exact vorSupplySuffixPlain_vor (stmt _).code tail (cost - (stmt _).code.length)
      pc counts suffix (Vorziel.stmtVorZielInnen _) unter seamRow

end Gabbro.Core.Beobachtung
