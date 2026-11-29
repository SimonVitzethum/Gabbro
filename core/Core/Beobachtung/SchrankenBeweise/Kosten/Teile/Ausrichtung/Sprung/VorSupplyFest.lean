module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.ProfilSuffix
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.VorSupplyLift
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.VorZielBau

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
    (baseFest : tail.fest ≤ base.fest) (basePaesse : base.paesse = tail.paesse)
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

/-- Forward-edge row supply with fixed reservations. A forward target keeps
    the pass list and releases one tick of the fixed part. -/
def VorSupplySuffixFest (code : List Befehl) (rows suffix : KostenRestProfil)
    (pc : Nat) : Prop :=
  rows.length = code.length ∧
  ∀ (i : Nat) (b : Befehl) (target : Nat) (row : KostenRestZeile),
    code[i]? = some b → kostenTaktart b = .vorwaertskante →
    target ∈ Vorziel.vorZiele (pc + i) b → pc + i < target →
    rows[i]? = some row →
    ∃ row', (rows ++ suffix)[target - pc]? = some row' ∧
      row'.fest + 1 ≤ row.fest ∧ row'.paesse = row.paesse

theorem VorSupplySuffixFest.nil (suffix : KostenRestProfil) (pc : Nat) :
    VorSupplySuffixFest [] [] suffix pc := by
  refine ⟨rfl, ?_⟩
  intro i b target row head
  simp only [List.getElem?_nil, reduceCtorEq] at head

theorem VorSupplySuffixFest.of_keinVor {code : List Befehl} {rows suffix : KostenRestProfil}
    {pc : Nat} (len : rows.length = code.length)
    (clean : ∀ (i : Nat) (b : Befehl), code[i]? = some b → kostenTaktart b ≠ .vorwaertskante) :
    VorSupplySuffixFest code rows suffix pc := by
  refine ⟨len, ?_⟩
  intro i b target row head art
  exact (clean i b head art).elim

theorem VorSupplySuffixFest.append {codeL codeR : List Befehl}
    {rowsL rowsR suffix : KostenRestProfil} {pc : Nat}
    (front : VorSupplySuffixFest codeL rowsL (rowsR ++ suffix) pc)
    (back : VorSupplySuffixFest codeR rowsR suffix (pc + rowsL.length)) :
    VorSupplySuffixFest (codeL ++ codeR) (rowsL ++ rowsR) suffix pc := by
  obtain ⟨lenL, stepL⟩ := front
  obtain ⟨lenR, stepR⟩ := back
  refine ⟨by simp only [List.length_append, lenL, lenR], ?_⟩
  intro i b target row head art member advance here
  by_cases inside : i < codeL.length
  · have headL : codeL[i]? = some b := by
      rw [← List.getElem?_append_left inside]
      exact head
    have hereL : rowsL[i]? = some row := by
      rw [List.getElem?_append_left (by rwa [lenL])] at here
      exact here
    obtain ⟨row', found, fest, paesse⟩ :=
      stepL i b target row headL art member advance hereL
    refine ⟨row', ?_, fest, paesse⟩
    simpa only [List.append_assoc] using found
  · have lower : codeL.length ≤ i := Nat.le_of_not_gt inside
    have headR0 : codeR[i - codeL.length]? = some b := by
      rw [← List.getElem?_append_right lower]
      exact head
    have idxCode : i - codeL.length = i - rowsL.length := by rw [lenL]
    have headR : codeR[i - rowsL.length]? = some b := by
      simpa only [idxCode] using headR0
    have pcEq : (pc + rowsL.length) + (i - rowsL.length) = pc + i := by
      rw [lenL]
      omega
    have member' : target ∈ Vorziel.vorZiele ((pc + rowsL.length) + (i - rowsL.length)) b := by
      rw [pcEq]
      exact member
    have lowerRows : rowsL.length ≤ i := by rw [lenL]; exact lower
    have hereR : rowsR[i - rowsL.length]? = some row := by
      rw [List.getElem?_append_right lowerRows] at here
      exact here
    obtain ⟨row', found, fest, paesse⟩ :=
      stepR (i - rowsL.length) b target row headR art member'
        (by rw [pcEq]; exact advance) hereR
    refine ⟨row', ?_, fest, paesse⟩
    rw [List.append_assoc, List.getElem?_append_right (by omega : rowsL.length ≤ target - pc)]
    have idx : target - pc - rowsL.length = target - (pc + rowsL.length) := by omega
    rw [idx]
    exact found

/-- A countdown band supplies every forward edge under fixed reservations. -/
theorem vorSupplySuffixFest_zahleVor (code : List Befehl) (base tail : KostenRestZeile)
    (pc : Nat) (suffix : KostenRestProfil)
    (baseFest : tail.fest ≤ base.fest) (basePaesse : base.paesse = tail.paesse)
    (unter : UnterProfilFest suffix tail)
    (reach : ∀ i b target,
      code[i]? = some b → kostenTaktart b = .vorwaertskante →
      target ∈ Vorziel.vorZiele (pc + i) b → pc + i < target →
      target - pc < code.length + suffix.length) :
    VorSupplySuffixFest code (base.vor code.length) suffix pc := by
  refine ⟨KostenRestZeile.laengeVor _ _, ?_⟩
  intro i b target row head art member advance here
  have iBelow : i < code.length := (List.getElem?_eq_some_iff.mp head).1
  rw [KostenRestZeile.vor_get?, if_pos iBelow] at here
  have rowEq : base.zahle (code.length - i) = row := Option.some.inj here
  subst row
  have targetBelow : target - pc < code.length + suffix.length :=
    reach i b target head art member advance
  by_cases inside : target - pc < code.length
  · refine ⟨base.zahle (code.length - (target - pc)), ?_, ?_, ?_⟩
    · rw [List.getElem?_append_left (by simpa only [KostenRestZeile.laengeVor] using inside),
        KostenRestZeile.vor_get?, if_pos inside]
    · simp only [KostenRestZeile.zahle]
      omega
    · simp only [KostenRestZeile.zahle, basePaesse]
  · have lower : code.length ≤ target - pc := Nat.le_of_not_gt inside
    have suffixBelow : target - pc - code.length < suffix.length := by omega
    let dst := suffix[target - pc - code.length]
    have hdst : suffix[target - pc - code.length]? = some dst := by
      rw [List.getElem?_eq_some_iff]
      exact ⟨suffixBelow, rfl⟩
    simp only [UnterProfilFest] at unter
    obtain ⟨dstFest, dstPaesse⟩ := unter (target - pc - code.length) dst hdst
    refine ⟨dst, ?_, ?_, ?_⟩
    · rw [List.getElem?_append_right (by simpa only [KostenRestZeile.laengeVor] using lower)]
      have idxEq : target - pc - (base.vor code.length).length = target - pc - code.length := by
        rw [KostenRestZeile.laengeVor]
      rw [idxEq]
      exact hdst
    · simp only [KostenRestZeile.zahle]
      omega
    · rw [dstPaesse]
      exact basePaesse.symm

/-- Every straight-line statement profile is a countdown band, so it supplies
    its own forward edges and hands the seam row to the suffix. -/
theorem stmtRestProfil_supplyFest_leaf (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    {rows : KostenRestProfil} (profile : stmtRestProfil oracle pc tail tree = some rows)
    (suffix : KostenRestProfil) (unter : UnterProfilFest suffix tail)
    (nonempty : 0 < suffix.length) (leaf : IstBlattStmt tree) :
    VorSupplySuffixFest (stmt tree).code rows suffix pc := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals
    simp only [stmtRestProfil] at profile
    obtain ⟨cost, _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    have len : (stmt _).code.length = cost := by
      simpa only [schaetzeStmt, fragmentKosten_laenge] using (Option.some.inj (by
        simpa only [schaetzeStmt, fragmentKosten_laenge] : schaetzeStmt oracle _ = some cost)).symm
    let base : KostenRestZeile := tail.zahle (cost - (stmt _).code.length)
    have baseFest : tail.fest ≤ base.fest := by
      simp only [base, KostenRestZeile.zahle]
      omega
    have basePaesse : base.paesse = tail.paesse := by
      simp only [base, KostenRestZeile.zahle]
    have reach : ∀ i b target,
        ((stmt _).code)[i]? = some b → kostenTaktart b = .vorwaertskante →
        target ∈ Vorziel.vorZiele (pc + i) b → pc + i < target →
        target - pc < (stmt _).code.length + suffix.length := by
      intro i b target head art member advance
      have innen := Vorziel.stmtVorZielInnen _ i b head art target member
      have upper : target - pc ≤ (stmt _).code.length := by omega
      omega
    simpa only [base, List.length_map] using
      (vorSupplySuffixFest_zahleVor (stmt _).code base tail pc suffix
        baseFest basePaesse unter reach)

end Gabbro.Core.Beobachtung
