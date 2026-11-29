module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.Vor.VorSupplyFest

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Raising the reservation keeps every row below it. -/
theorem UnterProfilFest.mono {rows : KostenRestProfil} {upper upper' : KostenRestZeile}
    (h : UnterProfilFest rows upper) (fest : upper.fest ≤ upper'.fest)
    (paesse : upper.paesse = upper'.paesse) : UnterProfilFest rows upper' := by
  intro i row found
  obtain ⟨f, p⟩ := h i row found
  exact ⟨by omega, p.trans paesse⟩

private theorem paesseGleich_links {rows sub : KostenRestProfil} {paesse : List (Nat × Nat)}
    (h : ∀ (i : Nat) (row : KostenRestZeile), (rows ++ sub)[i]? = some row → row.paesse = paesse) :
    ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row → row.paesse = paesse := by
  intro i row found
  apply h i row
  rw [List.getElem?_append_left (by exact (List.getElem?_eq_some_iff.mp found).1)]
  exact found

private theorem paesseGleich_rechts {rows sub : KostenRestProfil} {paesse : List (Nat × Nat)}
    (h : ∀ (i : Nat) (row : KostenRestZeile), (rows ++ sub)[i]? = some row → row.paesse = paesse) :
    ∀ (i : Nat) (row : KostenRestZeile), sub[i]? = some row → row.paesse = paesse := by
  intro i row found
  apply h (rows.length + i) row
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact found

private theorem paesseGleich_mitte {a b c : KostenRestProfil} {paesse : List (Nat × Nat)}
    (h : ∀ (i : Nat) (row : KostenRestZeile), (a ++ b ++ c)[i]? = some row → row.paesse = paesse) :
    ∀ (i : Nat) (row : KostenRestZeile), b[i]? = some row → row.paesse = paesse := by
  intro i row found
  have iBelow : i < b.length := (List.getElem?_eq_some_iff.mp found).1
  apply h (a.length + i) row
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left iBelow]
  exact found

mutual

/-- Every row of a straight or branching statement profile stays at or below
    the full-estimate reservation row derived from the statement's tail. -/
theorem stmtRestProfil_upperFest (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Stmt result before after) {rows : KostenRestProfil} {cost : Nat}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeStmt oracle tree = some cost)
    (paesseGleich : ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row → row.paesse = tail.paesse) :
    UnterProfilFest rows (tail.zahle cost) :=
  match tree with
  | .ite condition yes no => by
      simp only [stmtRestProfil] at profile
      obtain ⟨noCost, estimatedNo, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesRows, yesProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨noRows, noProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨yesCost, estimatedYes, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeStmt, estimatedNo, estimatedYes, Option.bind_eq_bind,
        Option.bind_some, Wirkungsklasse.kostenZeile_kosten, fragmentKosten_laenge,
        Option.some.injEq] at estimate
      subst cost
      have headPos : 0 < (expr 0 condition).code.length + 1 := by omega
      have headBand : UnterProfilFest
          ((tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1))
          (tail.zahle ((expr 0 condition).code.length + 1 + yesCost + 1 + noCost)) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (UnterProfilFest.vor tail (yesCost + 1 + noCost) ((expr 0 condition).code.length + 1))
      have yesBound := bracedRestProfil_upperFest oracle oracleBound
        (pc + (expr 0 condition).code.length + 1) (tail.zahle 1) yes
        (rows := yesRows) (cost := yesCost) yesProfile estimatedYes
        (paesseGleich_mitte (a := (tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1))
          (b := yesRows) (c := [tail.zahle 1] ++ noRows) (paesse := tail.paesse) (by
            simpa only [List.append_assoc] using paesseGleich))
      have noBound := bracedRestProfil_upperFest oracle oracleBound
        (pc + (expr 0 condition).code.length + 1 + yesRows.length + 1) tail no
        (rows := noRows) (cost := noCost) noProfile estimatedNo
        (paesseGleich_rechts (rows := (tail.zahle (yesCost + 1 + noCost)).vor ((expr 0 condition).code.length + 1) ++ yesRows ++ [tail.zahle 1])
          (sub := noRows) (paesse := tail.paesse) (by
            simpa only [List.append_assoc] using paesseGleich))
      have yesLift : UnterProfilFest yesRows
          (tail.zahle ((expr 0 condition).code.length + 1 + yesCost + 1 + noCost)) := by
        apply UnterProfilFest.mono yesBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have noLift : UnterProfilFest noRows
          (tail.zahle ((expr 0 condition).code.length + 1 + yesCost + 1 + noCost)) := by
        apply UnterProfilFest.mono noBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have seam : UnterProfilFest [tail.zahle 1]
          (tail.zahle ((expr 0 condition).code.length + 1 + yesCost + 1 + noCost)) := by
        apply UnterProfilFest.einzel
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      simpa only [List.append_assoc] using
        (UnterProfilFest.append (UnterProfilFest.append (UnterProfilFest.append headBand yesLift) seam) noLift)
  | .variantMatch value arms => by
      simp only [stmtRestProfil] at profile
      obtain ⟨armsCost, estimatedArms, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨armRows, armProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeStmt, estimatedArms, Option.bind_eq_bind, Option.bind_some,
        Wirkungsklasse.kostenZeile_kosten, fragmentKosten_laenge, Option.some.injEq] at estimate
      subst cost
      have headBand : UnterProfilFest
          ((tail.zahle armsCost).vor ((expr 0 value).code.length + 1))
          (tail.zahle ((expr 0 value).code.length + 1 + armsCost)) := by
        simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          (UnterProfilFest.vor tail armsCost ((expr 0 value).code.length + 1))
      have armsBound := armsRestProfil_upperFest oracle oracleBound
        (pc + (expr 0 value).code.length + 1) tail arms
        (rows := armRows) (cost := armsCost) armProfile estimatedArms
        (paesseGleich_rechts (rows := (tail.zahle armsCost).vor ((expr 0 value).code.length + 1))
          (sub := armRows) (paesse := tail.paesse) paesseGleich)
      have armsLift : UnterProfilFest armRows
          (tail.zahle ((expr 0 value).code.length + 1 + armsCost)) := by
        apply UnterProfilFest.mono armsBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      simpa only [List.append_assoc] using UnterProfilFest.append headBand armsLift
  | .whileBounded condition bound staticBound nonnegative overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, estimatedBody, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨w, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have estimated := schaetzeWhile_testRest
        ⟨condition, _, _, bound, staticBound, nonnegative, overflow, body⟩ estimatedBody
      rw [estimate] at estimated
      have hc := Option.some.inj estimated
      rw [hc]
      simp only [List.append_assoc]
      exfalso
      let init := (expr 0 bound).code.length + 1
      let cond := (expr 0 condition).code.length
      let layout := schleifenRestZeilen tail (pc + init + cond) init cond bodyCost 0 (boundSchranke bound)
      have hfound : (layout.1 ++ w ++ [layout.2])[layout.1.length + w.length]? = some layout.2 := by
        rw [List.append_assoc,
          List.getElem?_append_right (by omega : layout.1.length ≤ layout.1.length + w.length),
          Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl w.length),
          Nat.sub_self, List.getElem?_cons_zero]
      have hgl := paesseGleich (layout.1.length + w.length) layout.2 hfound
      have hneq : layout.2.paesse ≠ tail.paesse := by
        simp only [layout, schleifenRestZeilen, KostenRestZeile.zahle]
        intro h
        have hl := congrArg List.length h
        simp only [List.length_cons] at hl
        omega
      exact (hneq hgl).elim
  | .forRange name ordinary low high staticBounds overflow body => by
      simp only [stmtRestProfil] at profile
      obtain ⟨bodyCost, estimatedBody, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨w, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have estimated := schaetzeFor_testRest
        ⟨name, ordinary, _, _, _, _, low, high, staticBounds, overflow, body⟩ estimatedBody
      rw [estimate] at estimated
      have hc := Option.some.inj estimated
      rw [hc]
      simp only [List.append_assoc]
      exfalso
      let init := (expr 0 low).code.length + (expr 1 high).code.length + 1
      let layout := schleifenRestZeilen tail (pc + init) init 0 bodyCost 1 (forSchranke low high)
      have hfound : (layout.1 ++ w ++ [layout.2, tail.zahle 1])[layout.1.length + w.length]? =
          some layout.2 := by
        rw [List.append_assoc,
          List.getElem?_append_right (by omega : layout.1.length ≤ layout.1.length + w.length),
          Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl w.length),
          Nat.sub_self, List.getElem?_cons_zero]
      have hgl := paesseGleich (layout.1.length + w.length) layout.2 hfound
      have hneq : layout.2.paesse ≠ tail.paesse := by
        simp only [layout, schleifenRestZeilen, KostenRestZeile.zahle]
        intro h
        have hl := congrArg List.length h
        simp only [List.length_cons] at hl
        omega
      exact (hneq hgl).elim
  | .forever label body => by
      simp only [schaetzeStmt] at estimate
      cases estimate
  | s@(.directCall call) => by
      simp only [stmtRestProfil] at profile
      obtain ⟨c, hs, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have hc : c = cost := Option.some.inj (hs.symm.trans estimate)
      rw [← hc]
      have hs' : oracle call.name (fragmentKosten (callCode call none)) = some c := by
        simpa only [schaetzeStmt] using hs
      refine UnterProfilFest.mono (UnterProfilFest.vor tail _ _) ?_ rfl
      simp only [KostenRestZeile.zahle, stmt, Fragment.mitScope_code]
      have hob := oracleBound call.name (fragmentKosten (callCode call none)) c hs'
      rw [fragmentKosten_laenge] at hob
      omega
  | .bindDirect name ordinary written valid call => by
      simp only [stmtRestProfil] at profile
      obtain ⟨c, hs, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have hc : c = cost := Option.some.inj (hs.symm.trans estimate)
      rw [← hc]
      have hs' : oracle call.name (fragmentKosten (callCode call (some written.type))) = some c := by
        simpa only [schaetzeStmt] using hs
      refine UnterProfilFest.mono (UnterProfilFest.vor tail _ _) ?_ rfl
      simp only [KostenRestZeile.zahle, stmt, Fragment.mitScope_code]
      have hob := oracleBound call.name (fragmentKosten (callCode call (some written.type))) c hs'
      rw [fragmentKosten_laenge] at hob
      omega
  | s@(.letValue ..) | s@(.assignVar ..) | s@(.ret ..) | s@(.retVoid ..) |
    s@(.letMutable ..) | s@(.tupleBind ..) | s@(.assignField ..) |
    s@(.letMutableValue ..) | s@(.letOption ..) | s@(.retOption ..) |
    s@(.letRegion ..) | s@(.access ..) | s@(.emit ..) | s@(.release ..) |
    s@(.narrowElse ..) => by
      simp only [stmtRestProfil] at profile
      obtain ⟨c, hs, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      have hc : c = cost := Option.some.inj (hs.symm.trans estimate)
      rw [← hc]
      refine UnterProfilFest.mono (UnterProfilFest.vor tail _ _) ?_ rfl
      simp only [KostenRestZeile.zahle]
      have hk := Option.some.inj hs
      rw [fragmentKosten_laenge] at hk
      omega

theorem blockRestProfil_upperFest (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : Block result before after) {rows : KostenRestProfil} {cost : Nat}
    (profile : blockRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeBlock oracle tree = some cost)
    (paesseGleich : ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row → row.paesse = tail.paesse) :
    UnterProfilFest rows (tail.zahle cost) :=
  match tree with
  | .done => by
      cases profile
      cases estimate
      exact UnterProfilFest.nil _
  | .step first rest => by
      simp only [blockRestProfil] at profile
      obtain ⟨costRest, estimatedRest, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨leftRows, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨rightRows, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeBlock, estimatedRest] at estimate
      obtain ⟨costFirst, estimatedFirst, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      cases estimate
      have leftBound := stmtRestProfil_upperFest oracle oracleBound pc (tail.zahle costRest)
        first (rows := leftRows) (cost := costFirst) leftProfile estimatedFirst
        (paesseGleich_links (sub := rightRows) (paesse := tail.paesse) (by simpa only [List.append_assoc] using paesseGleich))
      have rightBound := blockRestProfil_upperFest oracle oracleBound (pc + leftRows.length) tail
        rest (rows := rightRows) (cost := costRest) rightProfile estimatedRest
        (paesseGleich_rechts (rows := leftRows) (sub := rightRows) (paesse := tail.paesse) (by simpa only [List.append_assoc] using paesseGleich))
      have leftLift : UnterProfilFest leftRows (tail.zahle (costFirst + costRest)) := by
        apply UnterProfilFest.mono leftBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have rightLift : UnterProfilFest rightRows (tail.zahle (costFirst + costRest)) := by
        apply UnterProfilFest.mono rightBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      simpa only [List.append_assoc] using UnterProfilFest.append leftLift rightLift

theorem bracedRestProfil_upperFest (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : BracedBlock result before) {rows : KostenRestProfil} {cost : Nat}
    (profile : bracedRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeBracedBlock oracle tree = some cost)
    (paesseGleich : ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row → row.paesse = tail.paesse) :
    UnterProfilFest rows (tail.zahle cost) :=
  match tree with
  | .braces body => by
      simp only [bracedRestProfil] at profile
      obtain ⟨bodyRows, bodyProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeBracedBlock, Wirkungsklasse.kostenZeile_kosten] at estimate
      obtain ⟨bodyCost, bodyEstimate, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      cases estimate
      have bodyBound := blockRestProfil_upperFest oracle oracleBound pc (tail.zahle 1) body
        (rows := bodyRows) (cost := bodyCost) bodyProfile bodyEstimate
        (paesseGleich_links (sub := [tail.zahle 1]) (paesse := tail.paesse) paesseGleich)
      have bodyLift : UnterProfilFest bodyRows (tail.zahle (bodyCost + 1)) := by
        apply UnterProfilFest.mono bodyBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have seam : UnterProfilFest [tail.zahle 1] (tail.zahle (bodyCost + 1)) := by
        apply UnterProfilFest.einzel
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      simpa only [List.append_assoc] using UnterProfilFest.append bodyLift seam

theorem armsRestProfil_upperFest (oracle : Identifier → Nat → Option Nat)
    (oracleBound : oracleGut oracle) (pc : Nat) (tail : KostenRestZeile)
    (tree : VariantArms result scope allowed labels payloads) {rows : KostenRestProfil} {cost : Nat}
    (profile : armsRestProfil oracle pc tail tree = some rows)
    (estimate : schaetzeArme oracle tree = some cost)
    (paesseGleich : ∀ (i : Nat) (row : KostenRestZeile), rows[i]? = some row → row.paesse = tail.paesse) :
    UnterProfilFest rows (tail.zahle cost) :=
  match tree with
  | .done => by
      cases profile
      cases estimate
      exact UnterProfilFest.nil _
  | .nullary label caseName body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨leftRows, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨rightRows, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeArme, befehlKosten, Wirkungsklasse.kostenZeile_kosten] at estimate
      obtain ⟨a, ea, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      obtain ⟨b, eb, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      cases estimate
      have leftBound := bracedRestProfil_upperFest oracle oracleBound pc (tail.zahle 1) body
        (rows := leftRows) (cost := a) leftProfile ea
        (by
          have hm := paesseGleich_links (rows := leftRows) (sub := [tail.zahle 1] ++ rightRows)
            (paesse := tail.paesse) (by simpa only [List.append_assoc] using paesseGleich)
          intro i row found
          simpa only [KostenRestZeile.zahle] using hm i row found)
      have rightBound := armsRestProfil_upperFest oracle oracleBound (pc + leftRows.length + 1) tail rest
        (rows := rightRows) (cost := b) rightProfile eb
        (paesseGleich_rechts (rows := leftRows ++ [tail.zahle 1]) (sub := rightRows)
          (paesse := tail.paesse) paesseGleich)
      have leftLift : UnterProfilFest leftRows (tail.zahle (a + 1 + b)) := by
        apply UnterProfilFest.mono leftBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have seam : UnterProfilFest [tail.zahle 1] (tail.zahle (a + 1 + b)) := by
        apply UnterProfilFest.einzel
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have rightLift : UnterProfilFest rightRows (tail.zahle (a + 1 + b)) := by
        apply UnterProfilFest.mono rightBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      simpa only [List.append_assoc] using
        (UnterProfilFest.append (UnterProfilFest.append leftLift seam) rightLift)
  | .payload label binder ordinary body rest => by
      simp only [armsRestProfil] at profile
      obtain ⟨leftRows, leftProfile, profile⟩ := Option.bind_eq_some_iff.mp profile
      obtain ⟨rightRows, rightProfile, same⟩ := Option.bind_eq_some_iff.mp profile
      cases same
      simp only [schaetzeArme, befehlKosten, Wirkungsklasse.kostenZeile_kosten] at estimate
      obtain ⟨a, ea, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      obtain ⟨b, eb, estimate⟩ := Option.bind_eq_some_iff.mp estimate
      cases estimate
      have leftBound := bracedRestProfil_upperFest oracle oracleBound pc (tail.zahle 2) body
        (rows := leftRows) (cost := a) leftProfile ea
        (by
          have hm := paesseGleich_links (rows := leftRows) (sub := [tail.zahle 2, tail.zahle 1] ++ rightRows)
            (paesse := tail.paesse) (by simpa only [List.append_assoc] using paesseGleich)
          intro i row found
          simpa only [KostenRestZeile.zahle] using hm i row found)
      have rightBound := armsRestProfil_upperFest oracle oracleBound (pc + leftRows.length + 2) tail rest
        (rows := rightRows) (cost := b) rightProfile eb
        (paesseGleich_rechts (rows := leftRows ++ [tail.zahle 2, tail.zahle 1]) (sub := rightRows)
          (paesse := tail.paesse) paesseGleich)
      have leftLift : UnterProfilFest leftRows (tail.zahle (a + 1 + 1 + b)) := by
        apply UnterProfilFest.mono leftBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      have seam2 : UnterProfilFest [tail.zahle 2, tail.zahle 1] (tail.zahle (a + 1 + 1 + b)) := by
        apply UnterProfilFest.append (rowsL := [tail.zahle 2]) (rowsR := [tail.zahle 1])
        · apply UnterProfilFest.einzel
          · simp only [KostenRestZeile.zahle]
            omega
          · simp only [KostenRestZeile.zahle]
        · apply UnterProfilFest.einzel
          · simp only [KostenRestZeile.zahle]
            omega
          · simp only [KostenRestZeile.zahle]
      have rightLift : UnterProfilFest rightRows (tail.zahle (a + 1 + 1 + b)) := by
        apply UnterProfilFest.mono rightBound
        · simp only [KostenRestZeile.zahle]
          omega
        · simp only [KostenRestZeile.zahle]
      simpa only [List.append_assoc] using
        (UnterProfilFest.append (UnterProfilFest.append leftLift seam2) rightLift)
  | .wildcard body _ _ => by
      exact bracedRestProfil_upperFest oracle oracleBound pc tail body profile estimate paesseGleich
termination_by structural tree
end

end Gabbro.Core.Beobachtung
