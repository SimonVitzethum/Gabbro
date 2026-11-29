module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.ProfilSuffix

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A suffix whose every row stays at or below a tail reservation, with the
    same pass list. Unlike a value bound this is independent of the counter
    map, so it also covers generated loop rows. -/
def UnterProfilFest (rows : KostenRestProfil) (tail : KostenRestZeile) : Prop :=
  ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row →
    row.fest ≤ tail.fest ∧ row.paesse = tail.paesse

theorem UnterProfilFest.nil (tail : KostenRestZeile) : UnterProfilFest [] tail := by
  intro i row found
  simp only [List.getElem?_nil, reduceCtorEq] at found

theorem UnterProfilFest.append {rowsL rowsR : KostenRestProfil} {tail : KostenRestZeile}
    (left : UnterProfilFest rowsL tail) (right : UnterProfilFest rowsR tail) :
    UnterProfilFest (rowsL ++ rowsR) tail := by
  simp only [UnterProfilFest] at left right ⊢
  intro i row found
  by_cases inside : i < rowsL.length
  · rw [List.getElem?_append_left inside] at found
    exact left i row found
  · rw [List.getElem?_append_right (Nat.le_of_not_gt inside)] at found
    exact right (i - rowsL.length) row found

theorem UnterProfilFest.zahle {rows : KostenRestProfil} {tail : KostenRestZeile} {n : Nat}
    (h : UnterProfilFest rows tail) : UnterProfilFest rows (tail.zahle n) := by
  simp only [UnterProfilFest] at h ⊢
  intro i row found
  obtain ⟨fest, paesse⟩ := h i row found
  refine ⟨?_, paesse⟩
  simp only [KostenRestZeile.zahle]
  omega

theorem UnterProfilFest.vor (tail : KostenRestZeile) (extra ticks : Nat) :
    UnterProfilFest ((tail.zahle extra).vor ticks) (tail.zahle (extra + ticks)) := by
  simp only [UnterProfilFest]
  intro i row found
  by_cases below : i < ticks
  · rw [KostenRestZeile.vor_get?, if_pos below] at found
    have rowEq : (tail.zahle extra).zahle (ticks - i) = row := Option.some.inj found
    subst row
    simp only [KostenRestZeile.zahle]
    constructor
    · omega
    · trivial
  · rw [KostenRestZeile.vor_get?, if_neg below] at found
    cases found

theorem UnterProfilFest.einzel (row tail : KostenRestZeile) (fest : row.fest ≤ tail.fest)
    (paesse : row.paesse = tail.paesse) : UnterProfilFest [row] tail := by
  simp only [UnterProfilFest]
  intro i r found
  cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst r
      exact ⟨fest, paesse⟩
  | succ i =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at found

/-- A countdown band supplies every forward edge whose target has a row: an
    edge staying in the band spends the skipped ticks, and an edge reaching the
    suffix pays from a row that is at least one tick above the tail. -/
theorem vorSupplySuffixPlain_zahleVor (code : List Befehl) (base tail : KostenRestZeile)
    (pc : Nat) (counts : Nat → Option Nat) (suffix : KostenRestProfil)
    (baseFest : tail.fest + 1 ≤ base.fest) (basePaesse : base.paesse = tail.paesse)
    (unter : UnterProfilFest suffix tail)
    (reach : ∀ i b target,
      code[i]? = some b → kostenTaktart b = .vorwaertskante →
      target ∈ Vorziel.vorZiele (pc + i) b → pc + i < target →
      target - pc < code.length + suffix.length) :
    VorSupplySuffixPlain code (base.vor code.length) suffix pc counts := by
  unfold VorSupplySuffixPlain
  refine ⟨KostenRestZeile.laengeVor _ _, ?_⟩
  intro i b target row head art member advance here
  have iBelow : i < code.length := (List.getElem?_eq_some_iff.mp head).1
  rw [KostenRestZeile.vor_get?, if_pos iBelow] at here
  have rowEq : base.zahle (code.length - i) = row := Option.some.inj here
  subst row
  have targetBelow : target - pc < code.length + suffix.length :=
    reach i b target head art member advance
  by_cases inside : target - pc < code.length
  · refine ⟨base.zahle (code.length - (target - pc)), ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa only [KostenRestZeile.laengeVor] using inside),
        KostenRestZeile.vor_get?, if_pos inside]
    · simp only [KostenRestZeile.wertZahle]
      have step : 1 ≤ code.length - (target - pc) := by omega
      omega
  · have lower : code.length ≤ target - pc := Nat.le_of_not_gt inside
    have suffixBelow : target - pc - code.length < suffix.length := by omega
    let dst := suffix[target - pc - code.length]
    have hdst : suffix[target - pc - code.length]? = some dst := by
      rw [List.getElem?_eq_some_iff]
      exact ⟨suffixBelow, rfl⟩
    refine ⟨dst, ?_, ?_⟩
    · rw [List.getElem?_append_right (by simpa only [KostenRestZeile.laengeVor] using lower)]
      have idxEq : target - pc - (base.vor code.length).length = target - pc - code.length := by
        rw [KostenRestZeile.laengeVor]
      rw [idxEq]
      exact hdst
    · simp only [UnterProfilFest] at unter
      obtain ⟨fest, paesse⟩ := unter (target - pc - code.length) dst hdst
      have srcFest : tail.fest + 1 ≤ (base.zahle (code.length - i)).fest := by
        simp only [KostenRestZeile.zahle]
        omega
      have srcPaesse : (base.zahle (code.length - i)).paesse = tail.paesse := by
        simpa only [KostenRestZeile.zahle] using basePaesse
      simp only [KostenRestZeile.wert, KostenRestZeile.zahle, basePaesse, paesse] at srcFest ⊢
      omega

end Gabbro.Core.Beobachtung
