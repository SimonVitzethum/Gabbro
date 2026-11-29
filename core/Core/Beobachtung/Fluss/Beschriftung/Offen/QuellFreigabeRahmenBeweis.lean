module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellFreigabeRahmenHilfen
public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellFreigabeStarte

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik Katalog Maschine
open QuellFreigabeRahmenHilfen

/-- The public view survives each instruction of the classified unit. -/
theorem quellFreigabeRahmen : QuellFreigabeRahmenAussage := by
  intro pc f hfind left right live hpc hview
  have hkan : left.kanaele = right.kanaele := by
    simpa only [Fragment.rahmenSicht, Rahmen.sicht] using
      congrArg (fun r : Rahmen => r.kanaele) hview
  have hpcEq := view_pc hview
  have hrpc : right.pc = pc := by rw [← hpcEq]; exact hpc
  have htemp := view_temp hview
  have hrueck := view_rueckgabe hview
  have hfort := view_fortsetzungen hview
  have hfun := view_funktionen hview
  have hglob := view_globale hview
  have hstopp := view_stopp hview
  have hzahl := view_zaehler hview
  have hober := view_obergrenzen hview
  have hfunk := view_funktion hview
  have hmass := view_mass hview
  have harr := view_arrival hview
  have hplat := view_platform hview
  have henv := view_environment hview
  have hfj := view_freigabeSicht hview
  have hj := journal_gleich hfj
  rw [hcode] at hfind
  have hlt : pc < 8 := by
    have hb := (List.getElem?_eq_some_iff.mp hfind).1
    have hlen : Code.length = 8 := by rfl
    omega
  cases pc with
  | zero =>
      simp only [Code, List.getElem?_cons_zero, Option.some.injEq] at hfind
      subst f
      have hlokLR : left.lokale = right.lokale := by
        have hm := view_maskiere hview
        rw [hpc, hrpc, maskiere_leer_pc 0 pegel0 left.lokale,
          maskiere_leer_pc 0 pegel0 right.lokale] at hm
        exact hm
      apply view_eq
      · simpa only [auswerten_kanaele] using hkan
      · simp only [Befehl.auswerten, hpc, hrpc]
      · simpa only [Befehl.auswerten] using htemp
      · simp only [Befehl.auswerten]
        rw [hpc, hrpc]
        simp only [Nat.zero_add, Nat.add_zero]
        rw [maskiere_leer_pc 6 pegel6 left.lokale, maskiere_leer_pc 6 pegel6 right.lokale]
        exact hlokLR
      · simpa only [Befehl.auswerten] using hrueck
      · simpa only [Befehl.auswerten] using hstopp
      · simpa only [Befehl.auswerten] using hzahl
      · simpa only [Befehl.auswerten] using hober
      · simpa only [Befehl.auswerten] using hglob
      · simp only [Befehl.auswerten, hpc, hrpc, hfun]
      · simpa only [Befehl.auswerten] using hfort
      · simpa only [Befehl.auswerten] using hfunk
      · simpa only [Befehl.auswerten] using hmass
      · simpa only [Befehl.auswerten] using harr
      · simpa only [Befehl.auswerten] using hplat
      · simpa only [Befehl.auswerten] using henv
      · apply fSichtNR
        · rfl
        · rfl
        · simpa only [journal, Befehl.auswerten] using hj
        · simp only [Befehl.auswerten, hpc]
          simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
        · simp only [Befehl.auswerten, hrpc]
          simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
  | succ pc =>
    cases pc with
    | zero =>
        simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
        simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hfind
        subst f
        have hlokLR : left.lokale = right.lokale := by
          have hm := view_maskiere hview
          rw [hpc, hrpc, maskiere_leer_pc 1 pegel1 left.lokale,
            maskiere_leer_pc 1 pegel1 right.lokale] at hm
          exact hm
        apply view_eq
        · simpa only [auswerten_kanaele] using hkan
        · simp only [Befehl.auswerten, Rahmen.schreibe, hpc, hrpc]
        · funext s
          by_cases hs : s = 0
          · subst s
            rfl
          · simpa only [Befehl.auswerten, Rahmen.schreibe, Function.update_of_ne hs] using congrFun htemp s
        · simp only [Befehl.auswerten, Rahmen.schreibe]
          rw [hpc, hrpc]
          simp only [Nat.reduceAdd]
          rw [maskiere_leer_pc 2 pegel2 left.lokale, maskiere_leer_pc 2 pegel2 right.lokale]
          exact hlokLR
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hrueck
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hstopp
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hzahl
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hober
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hglob
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hfun
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hfort
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hfunk
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hmass
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using harr
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using hplat
        · simpa only [Befehl.auswerten, Rahmen.schreibe] using henv
        · apply fSichtNR
          · rfl
          · rfl
          · simpa only [journal, Befehl.auswerten, Rahmen.schreibe] using hj
          · simp only [Befehl.auswerten, Rahmen.schreibe, hpc]
            simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
          · simp only [Befehl.auswerten, Rahmen.schreibe, hrpc]
            simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
    | succ pc =>
      cases pc with
      | zero =>
          simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
          simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.some.injEq] at hfind
          subst f
          have hlokLR : left.lokale = right.lokale := by
            have hm := view_maskiere hview
            rw [hpc, hrpc, maskiere_leer_pc 2 pegel2 left.lokale,
              maskiere_leer_pc 2 pegel2 right.lokale] at hm
            exact hm
          have hval : (left.temp 0).bind (wertIn (.int 0 7)) =
              (right.temp 0).bind (wertIn (.int 0 7)) := by
            rw [congrFun htemp 0]
          apply view_eq
          · simpa only [auswerten_kanaele] using hkan
          · simp only [Befehl.auswerten, hpc, hrpc]
          · simpa only [Befehl.auswerten] using htemp
          · simp only [Befehl.auswerten]
            rw [hpc, hrpc]
            simp only [Nat.reduceAdd]
            rw [← hval]
            simp only [maskiereLokal, lokal3_kopf, Bool.false_eq_true, if_false]
            rw [maskiere3_tail 0 left.lokale, maskiere3_tail 0 right.lokale]
            exact congrArg (fun xs => none :: xs) hlokLR
          · simpa only [Befehl.auswerten] using hrueck
          · simpa only [Befehl.auswerten] using hstopp
          · simpa only [Befehl.auswerten] using hzahl
          · simpa only [Befehl.auswerten] using hober
          · simpa only [Befehl.auswerten, Bool.false_eq_true, if_false] using hglob
          · simpa only [Befehl.auswerten] using hfun
          · simpa only [Befehl.auswerten] using hfort
          · simpa only [Befehl.auswerten] using hfunk
          · simpa only [Befehl.auswerten] using hmass
          · simpa only [Befehl.auswerten] using harr
          · simpa only [Befehl.auswerten] using hplat
          · simpa only [Befehl.auswerten] using henv
          · have hHeadEq : P.freigabeJetzt ((Befehl.bindeWert 0 (.int 0 7) false).auswerten left live) =
                P.freigabeJetzt ((Befehl.bindeWert 0 (.int 0 7) false).auswerten right live) := by
              apply freigabeJetzt_gleich
              · simp only [Befehl.auswerten, hpc, hrpc, Nat.reduceAdd]
              · simp only [Befehl.auswerten]
                rw [← hval]
                exact congrArg (fun xs => (left.temp 0).bind (wertIn (.int 0 7)) :: xs) hlokLR
            have hTailEq : journal ((Befehl.bindeWert 0 (.int 0 7) false).auswerten left live) =
                journal ((Befehl.bindeWert 0 (.int 0 7) false).auswerten right live) := by
              simpa only [Befehl.auswerten, journal] using hj
            rw [freigabeSicht_form, freigabeSicht_form, hHeadEq, hTailEq]
      | succ pc =>
        cases pc with
        | zero =>
            simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
            simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_succ,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hfind
            subst f
            have hmaskLR : maskiereLokal (B.lokal 3) 0 left.lokale =
                maskiereLokal (B.lokal 3) 0 right.lokale := by
              simpa only [hpc, hrpc] using view_maskiere hview
            have hhead : (P.freigabeJetzt left).getD (.wert 0 0) =
                (P.freigabeJetzt right).getD (.wert 0 0) := by
              simpa only [Fragment.freigabeSicht] using (List.cons.inj hfj).1
            rcases hlRel : left.releaseValue 0 0 7 with _ | vL
            · have hnoneL := fj3_none left hpc hlRel
              have hnoneR : right.releaseValue 0 0 7 = none := by
                rcases hrRel : right.releaseValue 0 0 7 with _ | vR
                · rfl
                · have hsomeR := fj3_some right hrpc vR hrRel
                  simp only [hnoneL, hsomeR, Option.getD_none, Option.getD_some] at hhead
                  cases hhead
              apply view_eq
              · simpa only [auswerten_kanaele] using hkan
              · simp only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt, hpc, hrpc]
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using htemp
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt, hpc, hrpc] using hmaskLR
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hrueck
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hstopp
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hzahl
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hober
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hglob
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hfun
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hfort
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hfunk
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hmass
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using harr
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using hplat
              · simpa only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt] using henv
              · simp only [Befehl.auswerten, hlRel, hnoneR, Rahmen.halt]
                change P.freigabeSicht left = P.freigabeSicht right
                exact hfj
            · have hsomeL := fj3_some left hpc vL hlRel
              have hrSome : ∃ vR, right.releaseValue 0 0 7 = some vR := by
                rcases hrRel : right.releaseValue 0 0 7 with _ | vR
                · have hnoneR := fj3_none right hrpc hrRel
                  simp only [hsomeL, hnoneR, Option.getD_some, Option.getD_none] at hhead
                  cases hhead
                · exact ⟨vR, rfl⟩
              rcases hrSome with ⟨vR, hrRel⟩
              have hsomeR := fj3_some right hrpc vR hrRel
              have hmaskPost : maskiereLokal (B.lokal 4) 0 left.lokale =
                  maskiereLokal (B.lokal 4) 0 right.lokale := by
                rw [← lokal3_eq_lokal4]
                exact hmaskLR
              apply view_eq
              · simpa only [auswerten_kanaele] using hkan
              · simp only [Befehl.auswerten, hlRel, hrRel, hpc, hrpc, Nat.reduceAdd]
              · simpa only [Befehl.auswerten, hlRel, hrRel] using htemp
              · simp only [Befehl.auswerten, hlRel, hrRel, hpc, hrpc, Nat.reduceAdd]
                exact hmaskPost
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hrueck
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hstopp
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hzahl
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hober
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hglob
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hfun
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hfort
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hfunk
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hmass
              · simpa only [Befehl.auswerten, hlRel, hrRel] using harr
              · simpa only [Befehl.auswerten, hlRel, hrRel] using hplat
              · simpa only [Befehl.auswerten, hlRel, hrRel] using henv
              · apply freigabeSicht_ausJournal
                · apply freigabeJetzt_none
                  simp only [Befehl.auswerten, hlRel, hpc, Nat.reduceAdd]
                  simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                · apply freigabeJetzt_none
                  simp only [Befehl.auswerten, hrRel, hrpc, Nat.reduceAdd]
                  simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                · simp only [Befehl.auswerten, hlRel, hrRel, hpc, hrpc, Nat.reduceAdd, if_true,
                    journal_append_release left 4 vL (releaseValue_range hlRel),
                    journal_append_release right 4 vR (releaseValue_range hrRel)]
                  rw [hj]
        | succ pc =>
          cases pc with
          | zero =>
              simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
              simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_succ,
                List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.some.injEq] at hfind
              subst f
              have hmaskLR : maskiereLokal (B.lokal 4) 0 left.lokale =
                  maskiereLokal (B.lokal 4) 0 right.lokale := by
                simpa only [hpc, hrpc] using view_maskiere hview
              have htails : left.lokale.tail = right.lokale.tail := maskiere4_tails hmaskLR
              apply view_eq
              · simpa only [auswerten_kanaele] using hkan
              · simp only [Befehl.auswerten, hpc, hrpc, Nat.reduceAdd]
              · simpa only [Befehl.auswerten] using htemp
              · simp only [Befehl.auswerten]
                rw [hpc, hrpc]
                rw [drop1 left.lokale,
                  drop1 right.lokale]
                rw [maskiere_leer_pc 5 pegel5 left.lokale.tail,
                  maskiere_leer_pc 5 pegel5 right.lokale.tail]
                exact htails
              · simpa only [Befehl.auswerten] using hrueck
              · simpa only [Befehl.auswerten] using hstopp
              · simpa only [Befehl.auswerten] using hzahl
              · simpa only [Befehl.auswerten] using hober
              · simpa only [Befehl.auswerten] using hglob
              · simpa only [Befehl.auswerten] using hfun
              · simpa only [Befehl.auswerten] using hfort
              · simpa only [Befehl.auswerten] using hfunk
              · simpa only [Befehl.auswerten] using hmass
              · simpa only [Befehl.auswerten] using harr
              · simpa only [Befehl.auswerten] using hplat
              · simpa only [Befehl.auswerten] using henv
              · apply fSichtNR
                · rfl
                · rfl
                · simpa only [Befehl.auswerten, journal] using hj
                · simp only [Befehl.auswerten, hpc, Nat.reduceAdd]
                  simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                · simp only [Befehl.auswerten, hrpc, Nat.reduceAdd]
                  simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
          | succ pc =>
            cases pc with
            | zero =>
                simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
                simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_succ,
                  List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
                  List.getElem?_cons_zero, Option.some.injEq] at hfind
                subst f
                have hlokLR : left.lokale = right.lokale := by
                  have hm := view_maskiere hview
                  rw [hpc, hrpc, maskiere_leer_pc 5 pegel5 left.lokale,
                    maskiere_leer_pc 5 pegel5 right.lokale] at hm
                  exact hm
                cases hstack : left.fortsetzungen with
                | nil =>
                    have hstackR : right.fortsetzungen = [] := by simpa only [hstack] using hfort.symm
                    simp only [Befehl.auswerten, hstack, hstackR, Rahmen.rueckkehr]
                    apply view_eq
                    · simpa only [auswerten_kanaele] using hkan
                    · simp only [hpc, hrpc, Nat.reduceAdd]
                    · exact htemp
                    · simp only [hpc, hrpc, Nat.reduceAdd]
                      rw [maskiere_leer_pc 6 pegel6 left.lokale,
                        maskiere_leer_pc 6 pegel6 right.lokale]
                      exact hlokLR
                    · rfl
                    · rfl
                    · exact hzahl
                    · exact hober
                    · exact hglob
                    · exact hfun
                    · rfl
                    · exact hfunk
                    · exact hmass
                    · exact harr
                    · exact hplat
                    · exact henv
                    · apply fSichtNR
                      · rfl
                      · rfl
                      · simpa only [journal] using hj
                      · simp only [hpc, Nat.reduceAdd]
                        simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                      · simp only [hrpc, Nat.reduceAdd]
                        simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                | cons k stack =>
                    have hstackR : right.fortsetzungen = k :: stack := by simpa only [hstack] using hfort.symm
                    have hFpost : P.freigabeSicht (Befehl.rueckVoid.auswerten left live) =
                        P.freigabeSicht (Befehl.rueckVoid.auswerten right live) := by
                      rw [freigabeSicht_form, freigabeSicht_form]
                      apply congrArg₂ List.cons
                      · apply congrArg (fun x : Option (Ausgabe Int) => x.getD (.wert 0 0))
                        apply freigabeJetzt_gleich <;>
                          simp only [Befehl.auswerten, hstack, hstackR, Rahmen.rueckkehr]
                      · simpa only [Befehl.auswerten, hstack, hstackR, Rahmen.rueckkehr, journal] using hj
                    simp only [Befehl.auswerten, hstack, hstackR, Rahmen.rueckkehr]
                    apply view_eq
                    · simpa only [auswerten_kanaele] using hkan
                    · rfl
                    · rfl
                    · rfl
                    · exact hrueck
                    · exact hstopp
                    · rfl
                    · rfl
                    · exact hglob
                    · exact hfun
                    · rfl
                    · rfl
                    · rfl
                    · exact harr
                    · exact hplat
                    · exact henv
                    · simpa only [Befehl.auswerten, hstack, hstackR, Rahmen.rueckkehr] using hFpost
            | succ pc =>
              cases pc with
            | zero =>
                simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
                simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_succ,
                  List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
                  List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq] at hfind
                subst f
                have hlokLR : left.lokale = right.lokale := by
                  have hm := view_maskiere hview
                  rw [hpc, hrpc, maskiere_leer_pc 6 pegel6 left.lokale,
                    maskiere_leer_pc 6 pegel6 right.lokale] at hm
                  exact hm
                have hRight : right = { left with ausgaben := right.ausgaben } := by
                  rw [Rahmen.mk.injEq]
                  exact ⟨hpcEq.symm, htemp.symm, hlokLR.symm, hrueck.symm, hstopp.symm, hzahl.symm,
                    hober.symm, hglob.symm, hfun.symm, hfort.symm, hfunk.symm, hmass.symm, harr.symm,
                    hplat.symm, henv.symm, ⟨rfl, hkan.symm⟩⟩
                have hsR : (Befehl.starte mainName).auswerten right live =
                    { (Befehl.starte mainName).auswerten left live with ausgaben := right.ausgaben } := by
                  rw [hRight]
                  exact starte_ausgaben mainName left right.ausgaben live
                apply view_eq
                · simpa only [auswerten_kanaele] using hkan
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [hsR]
                · rw [freigabeSicht_form, freigabeSicht_form, hsR]
                  apply congrArg₂ List.cons
                  · apply congrArg (fun o : Option (Ausgabe Int) => o.getD (.wert 0 0))
                    rfl
                  · change journal ((Befehl.starte mainName).auswerten left live) = journal right
                    rw [show journal ((Befehl.starte mainName).auswerten left live) = journal left from by
                      simp only [journal, starte_ausgaben_preserve mainName left live]]
                    exact hj
              | succ pc =>
                cases pc with
                | zero =>
                    simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at hpc hrpc
                    simp only [Code, List.getElem?_cons_succ, List.getElem?_cons_succ,
                      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_succ,
                      List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero,
                      Option.some.injEq] at hfind
                    subst f
                    have hlokLR : left.lokale = right.lokale := by
                      have hm := view_maskiere hview
                      rw [hpc, hrpc, maskiere_leer_pc 7 pegel7 left.lokale,
                        maskiere_leer_pc 7 pegel7 right.lokale] at hm
                      exact hm
                    apply view_eq
                    · simpa only [auswerten_kanaele] using hkan
                    · exact hpcEq
                    · exact htemp
                    · simp only [Befehl.auswerten]
                      rw [hpc, hrpc]
                      rw [maskiere_leer_pc 7 pegel7 left.lokale,
                        maskiere_leer_pc 7 pegel7 right.lokale]
                      exact hlokLR
                    · simp only [Befehl.auswerten]
                      exact congrArg (fun xs => xs.head?.join) hlokLR
                    · simpa only [Befehl.auswerten] using hstopp
                    · simpa only [Befehl.auswerten] using hzahl
                    · simpa only [Befehl.auswerten] using hober
                    · simpa only [Befehl.auswerten] using hglob
                    · simpa only [Befehl.auswerten] using hfun
                    · simpa only [Befehl.auswerten] using hfort
                    · simpa only [Befehl.auswerten] using hfunk
                    · simpa only [Befehl.auswerten] using hmass
                    · simpa only [Befehl.auswerten] using harr
                    · simpa only [Befehl.auswerten] using hplat
                    · simpa only [Befehl.auswerten] using henv
                    · apply fSichtNR
                      · rfl
                      · rfl
                      · simpa only [Befehl.auswerten, journal] using hj
                      · simp only [Befehl.auswerten, hpc]
                        simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                      · simp only [Befehl.auswerten, hrpc]
                        simp only [Nat.reduceEqDiff, reduceCtorEq, or_true, true_or, or_false, false_or]
                | succ pc => omega

theorem quellFreigabeQuellannahme_beweis : QuellFreigabeQuellannahmeAussage :=
  quellFreigabeQuellannahme quellFreigabeRahmen

end Gabbro.Core.Beobachtung
