module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellFreigabeRahmenHilfen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik Katalog Maschine

private theorem update_ausgaben_self (r : Rahmen) :
    ({ r with ausgaben := r.ausgaben } : Rahmen) = r := by
  cases r
  rfl

theorem eintrittArgumente_ausgaben (r : Rahmen) (types : List (Ty .value))
    (a : List (Ausgabe Int)) :
    ({ r with ausgaben := a } : Rahmen).eintrittArgumente types =
      (r.eintrittArgumente types).map (fun e => { e with ausgaben := a }) := by
  unfold Rahmen.eintrittArgumente
  dsimp
  by_cases htypes : types = []
  · simp only [htypes, if_true]
    rfl
  · simp only [htypes, if_false]
    by_cases hreg : types.all (fun x => x == .ownedRegion) && types.length ≤ r.arrivalRegions.length
    · simp only [hreg, if_true]
      rfl
    · simp only [hreg, if_false]
      rfl

theorem ruf_ausgaben (r : Rahmen) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) (a : List (Ausgabe Int)) :
    ({ r with ausgaben := a } : Rahmen).ruf name args bind =
      { r.ruf name args bind with ausgaben := a } := by
  have hArgs : ∀ (slot : Nat) (sources targets : List (Ty .value)),
      ({ r with ausgaben := a } : Rahmen).rufArgumente slot sources targets =
        r.rufArgumente slot sources targets := by
    intro slot sources targets
    exact rufArgumente_gleich _ _ (fun _ => rfl) slot sources targets
  unfold Rahmen.ruf
  simp only [hArgs]
  cases hfind : Funktion.finde r.funktionen name with
  | none =>
      simp only [hfind, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true]
      rfl
  | some callee =>
      simp only [hfind, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true]
      cases hargs : r.rufArgumente 0 args callee.parameter with
      | none =>
          simp only [hargs, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true]
          rfl
      | some callArgs =>
          cases hbind : bind with
          | none =>
              simp only [hbind, Id.run, pure]
              by_cases habstieg :
                ((⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen,
                    r.funktion, r.mass, none⟩ : Fortsetzung) :: r.fortsetzungen).any
                    (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                  !callee.misstAbstieg
              · simp only [habstieg, if_true, Bool.false_eq_true, eq_self_iff_true]
                rfl
              · simp only [habstieg, if_false, Bool.false_eq_true, eq_self_iff_true]
                rfl
          | some target =>
              cases hres : callee.result with
              | none =>
                  simp only [hres, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true]
                  rfl
              | some source =>
                  by_cases hfit : !tyFits source target
                  · simp only [hfit, Id.run, pure, if_true, if_false, Bool.false_eq_true, eq_self_iff_true]
                    rfl
                  · simp only [hfit, Id.run, pure, if_false, Bool.false_eq_true, eq_self_iff_true]
                    by_cases habstieg :
                      ((⟨r.pc + 1, r.temp, r.lokale, r.zaehler, r.obergrenzen,
                          r.funktion, r.mass, some target⟩ : Fortsetzung) :: r.fortsetzungen).any
                          (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                        !callee.misstAbstieg
                    · simp only [habstieg, if_true, Bool.false_eq_true, eq_self_iff_true]
                      rfl
                    · simp only [habstieg, if_false, Bool.false_eq_true, eq_self_iff_true]
                      rfl

theorem starte_ausgaben (name : Identifier) (r : Rahmen) (a : List (Ausgabe Int))
    (live : Nat → Bool) :
    (Befehl.starte name).auswerten { r with ausgaben := a } live =
      { (Befehl.starte name).auswerten r live with ausgaben := a } := by
  unfold Befehl.auswerten
  simp only [Id.run, pure]
  split
  · simp only [not_false_eq_true, not_true_eq_false, ↓reduceIte]
    rfl
  · simp only [not_false_eq_true, not_true_eq_false, ↓reduceIte]
    cases hrec : r.funktionen.find?
        (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | none =>
        simp only [hrec]
        cases hbad : (r.funktionen.flatMap Funktion.ruft).find?
            (fun call => !(call.passt r.funktionen)) with
        | none =>
            simp only [hbad]
            cases htarget : Funktion.finde r.funktionen name with
            | none =>
                simp only [htarget]
                rfl
            | some target =>
                simp only [htarget]
                rw [eintrittArgumente_ausgaben r target.parameter a]
                cases hentry : r.eintrittArgumente target.parameter with
                | none =>
                    simp only [Option.map_none]
                    rfl
                | some entry =>
                    simp only [Option.map_some]
                    exact ruf_ausgaben entry name target.parameter target.result a
        | some bad =>
            simp only [hbad]
            rfl
    | some f =>
        simp only [hrec]
        rfl

theorem starte_ausgaben_preserve (name : Identifier) (r : Rahmen) (live : Nat → Bool) :
    ((Befehl.starte name).auswerten r live).ausgaben = r.ausgaben := by
  have h := starte_ausgaben name r r.ausgaben live
  have h' : (Befehl.starte name).auswerten r live =
      { (Befehl.starte name).auswerten r live with ausgaben := r.ausgaben } := by
    simpa only [update_ausgaben_self] using h
  exact congrArg Rahmen.ausgaben h'

end Gabbro.Core.Beobachtung
