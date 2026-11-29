module

public import Core.Beobachtung.Fluss.Beschriftung.Beweise.FortsetzungTransfer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast Ast.Semantik

private theorem maskiereStack_idempotent (β : Beschriftung) (s : List Fortsetzung) :
    (s.map (quellFortsetzungSicht β)).map (quellFortsetzungSicht β) =
      s.map (quellFortsetzungSicht β) := by
  simp only [List.map_map, Function.comp_def, fortsetzungSicht_idempotent]

private theorem maskiereFortsetzungen_idempotent (β : Beschriftung) (r : Rahmen) :
    (r.maskiereFortsetzungen β).maskiereFortsetzungen β = r.maskiereFortsetzungen β := by
  simp only [Rahmen.maskiereFortsetzungen, maskiereStack_idempotent, Rahmen.halt, List.map_cons]

private theorem qfsFunktion (β : Beschriftung) (k : Fortsetzung) :
    (quellFortsetzungSicht β k).funktion = k.funktion := rfl

private theorem qfsMass (β : Beschriftung) (k : Fortsetzung) :
    (quellFortsetzungSicht β k).mass = k.mass := rfl

private theorem anyFortsetzung_maskiert (β : Beschriftung) (s : List Fortsetzung)
    (name : Identifier) :
    (s.map (quellFortsetzungSicht β)).any
        (fun k => (k.funktion.map Subtype.val) == some name.val) =
      s.any (fun k => (k.funktion.map Subtype.val) == some name.val) := by
  simp only [List.any_map, Function.comp_def, qfsFunktion]

private theorem find?_maskiert (β : Beschriftung) (s : List Fortsetzung)
    (P : Fortsetzung → Bool) (hP : ∀ k, P (quellFortsetzungSicht β k) = P k) :
    (s.map (quellFortsetzungSicht β)).find? P =
      (s.find? P).map (quellFortsetzungSicht β) := by
  induction s with
  | nil => rfl
  | cons k rest ih =>
      rw [List.map_cons]
      by_cases head : P k = true
      · have headM : P (quellFortsetzungSicht β k) = true := by
          rw [hP]
          exact head
        simp only [List.find?_cons, head, headM, Option.map_some]
      · have headM : P (quellFortsetzungSicht β k) = false := by
          rw [hP]
          exact Bool.eq_false_iff.mpr head
        simp only [List.find?_cons, head, headM, ih]

private theorem transfer_von_maskiert (β : Beschriftung) (f : Befehl) (r : Rahmen)
    (live : Nat → Bool)
    (h : (f.auswerten (r.maskiereFortsetzungen β) live).maskiereFortsetzungen β =
      (f.auswerten r live).maskiereFortsetzungen β) :
    (f.auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      (f.auswerten r live).quellSicht β := by
  unfold Rahmen.quellSicht
  exact congrArg (Rahmen.sicht β) h

private def ohneFortsetzungen (f : Befehl) : Prop :=
  match f with
  | .zurueck .. => False
  | .rufe .. => False
  | .rueckVoid => False
  | .pruefeMass .. => False
  | .starte .. => False
  | .bindeRegion .. => False
  | _ => True

/-- Every command outside the six stack-reading forms transports the masked
    frame exactly: only its continuation field can differ, and that field is
    the mask of the original frame's stack. -/
private theorem auswerten_maskiert_gleich (β : Beschriftung) (f : Befehl) (r : Rahmen)
    (live : Nat → Bool) (hf : ohneFortsetzungen f) :
    f.auswerten (r.maskiereFortsetzungen β) live =
      (f.auswerten r live).maskiereFortsetzungen β := by
  cases f <;> simp only [ohneFortsetzungen] at hf <;> try contradiction
  all_goals
    simp only [Befehl.auswerten, Rahmen.maskiereFortsetzungen, Rahmen.zahl, Rahmen.schreibe,
      Rahmen.halt, Rahmen.pass, Rahmen.weiter, Rahmen.installSchema, Rahmen.bindeGelesen,
      Rahmen.releaseValue, Zugriffsform.uebertrag, Fadenform.uebertrag, Rahmen.eintrittArgumente,
      Funktion.finde, Funktion.rekursiv, Funktion.erreichbar, Rufstelle.passt, tyFits, Id.run, pure]
    repeat' (first | rfl | split)
  all_goals repeat' (first | rfl | split)

private theorem transfer_allgemein (β : Beschriftung) (f : Befehl) (r : Rahmen)
    (live : Nat → Bool) (hf : ohneFortsetzungen f) :
    (f.auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      (f.auswerten r live).quellSicht β := by
  apply transfer_von_maskiert β f r live
  rw [auswerten_maskiert_gleich β f r live hf]
  exact maskiereFortsetzungen_idempotent β (f.auswerten r live)

private theorem transfer_zurueck (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (h : QuellFortsetzungRahmen β r) (src : Nat) (target : Ty .value) :
    ((Befehl.zurueck src target).auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      ((Befehl.zurueck src target).auswerten r live).quellSicht β := by
  simpa only [Befehl.auswerten, Rahmen.maskiereFortsetzungen] using
    (quellFortsetzungRueckkehr_kommutiert β r ((r.temp src).bind (wertIn target)) h.1)

private theorem transfer_rueckVoid (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (h : QuellFortsetzungRahmen β r) :
    (Befehl.rueckVoid.auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      (Befehl.rueckVoid.auswerten r live).quellSicht β := by
  simpa only [Befehl.auswerten] using
    (quellFortsetzungRueckkehr_kommutiert β r none h.1)

private theorem ruf_maskiert_gleich (β : Beschriftung) (r₁ r₂ : Rahmen)
    (hfields : { r₁ with fortsetzungen := [] } = { r₂ with fortsetzungen := [] })
    (hstack : r₁.fortsetzungen.map (quellFortsetzungSicht β) =
      r₂.fortsetzungen.map (quellFortsetzungSicht β))
    (name : Identifier) (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r₁.ruf name args bind).maskiereFortsetzungen β =
      (r₂.ruf name args bind).maskiereFortsetzungen β := by
  have hpc := congrArg (fun r : Rahmen => r.pc) hfields
  change r₁.pc = r₂.pc at hpc
  have htemp := congrArg (fun r : Rahmen => r.temp) hfields
  change r₁.temp = r₂.temp at htemp
  have hlok := congrArg (fun r : Rahmen => r.lokale) hfields
  change r₁.lokale = r₂.lokale at hlok
  have hret := congrArg (fun r : Rahmen => r.rueckgabe) hfields
  change r₁.rueckgabe = r₂.rueckgabe at hret
  have hstopp := congrArg (fun r : Rahmen => r.stopp) hfields
  change r₁.stopp = r₂.stopp at hstopp
  have hzaehler := congrArg (fun r : Rahmen => r.zaehler) hfields
  change r₁.zaehler = r₂.zaehler at hzaehler
  have hob := congrArg (fun r : Rahmen => r.obergrenzen) hfields
  change r₁.obergrenzen = r₂.obergrenzen at hob
  have hglob := congrArg (fun r : Rahmen => r.globale) hfields
  change r₁.globale = r₂.globale at hglob
  have hfuns := congrArg (fun r : Rahmen => r.funktionen) hfields
  change r₁.funktionen = r₂.funktionen at hfuns
  have hfunktion := congrArg (fun r : Rahmen => r.funktion) hfields
  change r₁.funktion = r₂.funktion at hfunktion
  have hmass := congrArg (fun r : Rahmen => r.mass) hfields
  change r₁.mass = r₂.mass at hmass
  have harr := congrArg (fun r : Rahmen => r.arrivalRegions) hfields
  change r₁.arrivalRegions = r₂.arrivalRegions at harr
  have hplat := congrArg (fun r : Rahmen => r.platform) hfields
  change r₁.platform = r₂.platform at hplat
  have henv := congrArg (fun r : Rahmen => r.environment) hfields
  change r₁.environment = r₂.environment at henv
  have haus := congrArg (fun r : Rahmen => r.ausgaben) hfields
  change r₁.ausgaben = r₂.ausgaben at haus
  have hanyStack :
      r₁.fortsetzungen.any (fun k => (k.funktion.map Subtype.val) == some name.val) =
        r₂.fortsetzungen.any (fun k => (k.funktion.map Subtype.val) == some name.val) := by
    rw [← anyFortsetzung_maskiert β r₁.fortsetzungen name,
      ← anyFortsetzung_maskiert β r₂.fortsetzungen name, hstack]
  have hArgsEq : ∀ slot sources targets,
      ({ r₁ with fortsetzungen := r₂.fortsetzungen } : Rahmen).rufArgumente slot sources targets =
        r₁.rufArgumente slot sources targets := by
    intro slot sources targets
    exact rufArgumente_gleich ({ r₁ with fortsetzungen := r₂.fortsetzungen } : Rahmen) r₁
      (fun _ => rfl) slot sources targets
  have hArgs21 : ∀ slot sources targets,
      r₂.rufArgumente slot sources targets = r₁.rufArgumente slot sources targets := by
    intro slot sources targets
    exact rufArgumente_gleich r₂ r₁ (fun s => (congrFun htemp s).symm) slot sources targets
  unfold Rahmen.ruf
  simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns,
    ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
  cases hfind : Funktion.finde r₁.funktionen name with
  | none =>
      simp only [hArgsEq, hArgs21, hfind, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
        Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack]
      try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
      try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
  | some callee =>
      simp only [hArgsEq, hArgs21, hfind, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true]
      cases hargs : r₁.rufArgumente 0 args callee.parameter with
      | none =>
          simp only [hArgsEq, hArgs21, hargs, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
            Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack]
          try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
          try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
      | some _callArgs =>
          cases hbind : bind with
          | none =>
              simp only [hArgsEq, hArgs21, hbind, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true]
              have hany :
                  ((⟨r₁.pc + 1, r₁.temp, r₁.lokale, r₁.zaehler, r₁.obergrenzen,
                      r₁.funktion, r₁.mass, none⟩ : Fortsetzung) :: r₁.fortsetzungen).any
                      (fun k => (k.funktion.map Subtype.val) == some name.val) =
                    ((⟨r₁.pc + 1, r₁.temp, r₁.lokale, r₁.zaehler, r₁.obergrenzen,
                      r₁.funktion, r₁.mass, none⟩ : Fortsetzung) :: r₂.fortsetzungen).any
                      (fun k => (k.funktion.map Subtype.val) == some name.val) := by
                simp only [hArgsEq, hArgs21, List.any_cons, hanyStack]
              rw [← hany]
              by_cases habstieg :
                ((⟨r₁.pc + 1, r₁.temp, r₁.lokale, r₁.zaehler, r₁.obergrenzen,
                    r₁.funktion, r₁.mass, none⟩ : Fortsetzung) :: r₁.fortsetzungen).any
                    (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                  !callee.misstAbstieg
              · simp only [hArgsEq, hArgs21, habstieg, if_true, Bool.false_eq_true, eq_self_iff_true]
                simp only [hArgsEq, hArgs21, Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack, List.map_cons]
                try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
              · simp only [hArgsEq, hArgs21, habstieg, if_false, Bool.false_eq_true, eq_self_iff_true]
                simp only [hArgsEq, hArgs21, Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack, List.map_cons]
                try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
          | some target =>
              cases hres : callee.result with
              | none =>
                  simp only [hArgsEq, hArgs21, hres, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
                    Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack]
                  try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
                  try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
              | some source =>
                  by_cases hfit : !tyFits source target
                  · simp only [hArgsEq, hArgs21, hfit, Id.run, pure, if_true, if_false, Bool.false_eq_true,
                      eq_self_iff_true, Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack]
                    try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
                  · simp only [hArgsEq, hArgs21, hfit, Id.run, pure, if_true, if_false, Bool.false_eq_true,
                      eq_self_iff_true]
                    have hany :
                        ((⟨r₁.pc + 1, r₁.temp, r₁.lokale, r₁.zaehler, r₁.obergrenzen,
                            r₁.funktion, r₁.mass, some target⟩ : Fortsetzung) ::
                            r₁.fortsetzungen).any
                            (fun k => (k.funktion.map Subtype.val) == some name.val) =
                          ((⟨r₁.pc + 1, r₁.temp, r₁.lokale, r₁.zaehler, r₁.obergrenzen,
                            r₁.funktion, r₁.mass, some target⟩ : Fortsetzung) ::
                            r₂.fortsetzungen).any
                            (fun k => (k.funktion.map Subtype.val) == some name.val) := by
                      simp only [hArgsEq, hArgs21, List.any_cons, hanyStack]
                    rw [← hany]
                    by_cases habstieg :
                      ((⟨r₁.pc + 1, r₁.temp, r₁.lokale, r₁.zaehler, r₁.obergrenzen,
                          r₁.funktion, r₁.mass, some target⟩ : Fortsetzung) ::
                          r₁.fortsetzungen).any
                          (fun k => (k.funktion.map Subtype.val) == some name.val) &&
                        !callee.misstAbstieg
                    · simp only [hArgsEq, hArgs21, habstieg, if_true, Bool.false_eq_true, eq_self_iff_true]
                      simp only [hArgsEq, hArgs21, Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack, List.map_cons]
                      try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
                    · simp only [hArgsEq, hArgs21, habstieg, if_false, Bool.false_eq_true, eq_self_iff_true]
                      simp only [hArgsEq, hArgs21, Rahmen.maskiereFortsetzungen, Rahmen.halt, hstack, List.map_cons]
                      try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
  all_goals
    simp only [hArgsEq, hArgs21, Rahmen.maskiereFortsetzungen, Rahmen.halt, List.map_cons, hstack]
    try simp only [hArgsEq, hArgs21, ← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns, ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]
    rw [← hpc, ← htemp, ← hlok, ← hret, ← hstopp, ← hzaehler, ← hob, ← hglob, ← hfuns,
      ← hfunktion, ← hmass, ← harr, ← hplat, ← henv, ← haus]

private theorem ruf_maskiert (β : Beschriftung) (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    ((r.maskiereFortsetzungen β).ruf name args bind).maskiereFortsetzungen β =
      (r.ruf name args bind).maskiereFortsetzungen β := by
  apply ruf_maskiert_gleich β (r.maskiereFortsetzungen β) r
  · rfl
  · exact maskiereStack_idempotent β r.fortsetzungen

private theorem transfer_rufe (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (_h : QuellFortsetzungRahmen β r) (name : Identifier) (args : List (Ty .value))
    (bind : Option (Ty .value)) :
    ((Befehl.rufe name args bind).auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      ((Befehl.rufe name args bind).auswerten r live).quellSicht β := by
  apply transfer_von_maskiert β (.rufe name args bind) r live
  simpa only [Befehl.auswerten] using ruf_maskiert β r name args bind

private theorem zahl_maskiert (β : Beschriftung) (r : Rahmen) (slot : Nat) :
    (r.maskiereFortsetzungen β).zahl slot = r.zahl slot := rfl

private theorem setzeMass_maskiert (β : Beschriftung) (r : Rahmen) (slot : Nat) :
    ((r.maskiereFortsetzungen β).setzeMass slot).maskiereFortsetzungen β =
      (r.setzeMass slot).maskiereFortsetzungen β := by
  unfold Rahmen.maskiereFortsetzungen
  unfold Rahmen.setzeMass
  cases hfun : r.funktion with
  | none =>
      simp only [zahl_maskiert, hfun, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
        maskiereStack_idempotent, Rahmen.halt, List.map_cons]
  | some name =>
      have hzahlL : ({ r with fortsetzungen := r.fortsetzungen.map (quellFortsetzungSicht β), funktion := some name } : Rahmen).zahl slot = r.zahl slot := rfl
      cases hzahl : r.zahl slot with
      | none =>
          simp only [hzahlL, zahl_maskiert, hfun, hzahl, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
            maskiereStack_idempotent, Rahmen.halt, List.map_cons]
      | some value =>
          have hfind := find?_maskiert β r.fortsetzungen
            (fun k => (k.funktion.map Subtype.val) == some name.val)
            (fun k => by rw [qfsFunktion β k])
          cases found : r.fortsetzungen.find?
              (fun k => (k.funktion.map Subtype.val) == some name.val) with
          | none =>
              have foundL : (r.fortsetzungen.map (quellFortsetzungSicht β)).find?
                    (fun k => (k.funktion.map Subtype.val) == some name.val) = none := by
                rw [hfind, found]
                rfl
              by_cases hneg : value.zahl.wert < 0
              · simp only [hzahlL, zahl_maskiert, hfun, hzahl, found, foundL, hneg, Id.run, pure, if_true,
                  Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
              · simp only [hzahlL, zahl_maskiert, hfun, hzahl, found, foundL, hneg, Id.run, pure, if_false,
                  Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
          | some k =>
              have foundL : (r.fortsetzungen.map (quellFortsetzungSicht β)).find?
                    (fun k => (k.funktion.map Subtype.val) == some name.val) =
                    some (quellFortsetzungSicht β k) := by
                rw [hfind, found]
                rfl
              by_cases hneg : value.zahl.wert < 0
              · simp only [hzahlL, zahl_maskiert, hfun, hzahl, found, foundL, hneg, Id.run, pure, if_true,
                  Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
              · cases old : k.mass with
                | none =>
                    simp only [hzahlL, zahl_maskiert, hfun, hzahl, found, foundL, hneg, old, qfsMass, Id.run, pure,
                      if_false, Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
                | some oldValue =>
                    by_cases hge : value.zahl.wert.toNat ≥ oldValue
                    · simp only [hzahlL, zahl_maskiert, hfun, hzahl, found, foundL, hneg, old, qfsMass, hge, Id.run,
                        pure, if_true, if_false, Bool.false_eq_true, eq_self_iff_true,
                        maskiereStack_idempotent, Rahmen.halt, List.map_cons]
                    · simp only [hzahlL, zahl_maskiert, hfun, hzahl, found, foundL, hneg, old, qfsMass, hge, Id.run,
                        pure, if_true, if_false, Bool.false_eq_true, eq_self_iff_true,
                        maskiereStack_idempotent, Rahmen.halt, List.map_cons]

private theorem transfer_pruefeMass (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (_h : QuellFortsetzungRahmen β r) (slot : Nat) :
    ((Befehl.pruefeMass slot).auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      ((Befehl.pruefeMass slot).auswerten r live).quellSicht β := by
  apply transfer_von_maskiert β (.pruefeMass slot) r live
  simpa only [Befehl.auswerten] using setzeMass_maskiert β r slot

private theorem bindeRegion_maskiert (β : Beschriftung) (r : Rahmen) (receiver : Nat)
    (init : RegionInitializer) (live : Nat → Bool)
    (hborrow : ∀ slot, (r.maskiereFortsetzungen β).borrowsRegion slot = r.borrowsRegion slot) :
    ((r.maskiereFortsetzungen β).bindeRegion receiver init live).maskiereFortsetzungen β =
      (r.bindeRegion receiver init live).maskiereFortsetzungen β := by
  unfold Rahmen.maskiereFortsetzungen
  unfold Rahmen.bindeRegion
  cases hslot : (r.lokale[receiver]?.join.bind (wertAls .ownedRegion) : Option Nat) with
  | none =>
      have hslot' : r.lokale[receiver]?.join.bind (wertAls .ownedRegion) = none := hslot
      simp only [hslot', hslot, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
        maskiereStack_idempotent, Rahmen.halt, List.map_cons]
  | some slot =>
      have hslot' : r.lokale[receiver]?.join.bind (wertAls .ownedRegion) = some slot := hslot
      have hborrowL : ({ r with fortsetzungen := r.fortsetzungen.map (quellFortsetzungSicht β) } : Rahmen).borrowsRegion slot =
          r.borrowsRegion slot := by exact hborrow slot
      cases hextent : r.arrivalRegions[slot]? with
      | none =>
          simp only [hslot', hslot, hextent, Id.run, pure, if_true, Bool.false_eq_true, eq_self_iff_true,
            maskiereStack_idempotent, Rahmen.halt, List.map_cons]
      | some extent =>
          by_cases hbad : (!live slot || r.borrowsRegion slot) = true
          · simp only [hslot', hslot, hborrowL, hextent, hbad, hborrow slot, Id.run, pure, if_true, if_false,
              Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
          · cases hvalue : LowLevel.RegionInitializer.value r.platform.ziel slot extent init with
            | none =>
                simp only [hslot', hslot, hborrowL, hextent, hbad, hborrow slot, hvalue, Id.run, pure, if_true,
                  if_false, Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
            | some value =>
                simp only [hslot', hslot, hborrowL, hextent, hbad, hborrow slot, hvalue, Id.run, pure, if_true,
                  if_false, Bool.false_eq_true, eq_self_iff_true, maskiereStack_idempotent, Rahmen.halt, List.map_cons]

private theorem transfer_bindeRegion (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (h : QuellFortsetzungRahmen β r) (receiver : Nat) (init : RegionInitializer) :
    ((Befehl.bindeRegion receiver init).auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      ((Befehl.bindeRegion receiver init).auswerten r live).quellSicht β := by
  apply transfer_von_maskiert β (.bindeRegion receiver init) r live
  simpa only [Befehl.auswerten] using bindeRegion_maskiert β r receiver init live h.2

private theorem starte_maskiert (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (name : Identifier) :
    ((Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live).maskiereFortsetzungen β =
      ((Befehl.starte name).auswerten r live).maskiereFortsetzungen β := by
  by_cases hnd : ¬ (r.funktionen.map (fun f => f.name.val)).Nodup
  · have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
        (r.maskiereFortsetzungen β).halt (.ungueltigerRuf name) := by
      simpa only [Befehl.auswerten, hnd, Rahmen.maskiereFortsetzungen, Id.run, pure, if_true,
        not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
    have e₂ : (Befehl.starte name).auswerten r live =
        r.halt (.ungueltigerRuf name) := by
      simpa only [Befehl.auswerten, hnd, Id.run, pure, if_true, not_false_eq_true,
        Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
    rw [e₁, e₂]
    simp only [Rahmen.halt, Rahmen.maskiereFortsetzungen, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
  · cases hrec : r.funktionen.find?
        (fun f => !f.misstAbstieg && Funktion.rekursiv r.funktionen f) with
    | some f =>
        have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
            (r.maskiereFortsetzungen β).halt (.unbeschraenkteRekursion f.name) := by
          simpa only [Befehl.auswerten, hnd, hrec, Rahmen.maskiereFortsetzungen, Id.run, pure,
            if_true, if_false, not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
        have e₂ : (Befehl.starte name).auswerten r live =
            r.halt (.unbeschraenkteRekursion f.name) := by
          simpa only [Befehl.auswerten, hnd, hrec, Id.run, pure, if_true, if_false,
            not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
        rw [e₁, e₂]
        simp only [Rahmen.halt, Rahmen.maskiereFortsetzungen, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
    | none =>
        cases hbad : (r.funktionen.flatMap Funktion.ruft).find?
            (fun call => !(call.passt r.funktionen)) with
        | some bad =>
            have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
                (r.maskiereFortsetzungen β).halt (.ungueltigerRuf bad.name) := by
              simpa only [Befehl.auswerten, hnd, hrec, hbad, Rahmen.maskiereFortsetzungen, Id.run,
                pure, if_true, if_false, not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
            have e₂ : (Befehl.starte name).auswerten r live =
                r.halt (.ungueltigerRuf bad.name) := by
              simpa only [Befehl.auswerten, hnd, hrec, hbad, Id.run, pure, if_true, if_false,
                not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
            rw [e₁, e₂]
            simp only [Rahmen.halt, Rahmen.maskiereFortsetzungen, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
        | none =>
            cases htarget : Funktion.finde r.funktionen name with
            | none =>
                have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
                    (r.maskiereFortsetzungen β).halt (.ungueltigerRuf name) := by
                  simpa only [Befehl.auswerten, hnd, hrec, hbad, htarget,
                    Rahmen.maskiereFortsetzungen, Id.run, pure, if_true, if_false,
                    not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                have e₂ : (Befehl.starte name).auswerten r live =
                    r.halt (.ungueltigerRuf name) := by
                  simpa only [Befehl.auswerten, hnd, hrec, hbad, htarget, Id.run, pure, if_true,
                    if_false, not_false_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                rw [e₁, e₂]
                simp only [Rahmen.halt, Rahmen.maskiereFortsetzungen, maskiereStack_idempotent, Rahmen.halt, List.map_cons]
            | some target =>
                by_cases htypes : target.parameter = []
                · have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
                      (({ r.maskiereFortsetzungen β with lokale := [] } : Rahmen).ruf
                        name target.parameter target.result) := by
                    simpa only [Befehl.auswerten, hnd, hrec, hbad, htarget, htypes,
                      Rahmen.eintrittArgumente, Rahmen.maskiereFortsetzungen, Id.run, pure,
                      if_true, if_false, not_false_eq_true, Bool.not_eq_true,
                      Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                  have e₂ : (Befehl.starte name).auswerten r live =
                      (({ r with lokale := [] } : Rahmen).ruf
                        name target.parameter target.result) := by
                    simpa only [Befehl.auswerten, hnd, hrec, hbad, htarget, htypes,
                      Rahmen.eintrittArgumente, Id.run, pure, if_true, if_false,
                      not_false_eq_true, Bool.not_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                  rw [e₁, e₂]
                  have hentry : ({ r.maskiereFortsetzungen β with lokale := [] } : Rahmen) =
                      ({ r with lokale := [] } : Rahmen).maskiereFortsetzungen β := by
                    simp only [Rahmen.maskiereFortsetzungen]
                  rw [hentry]
                  exact ruf_maskiert β ({ r with lokale := [] } : Rahmen) name
                    target.parameter target.result
                · by_cases hready :
                    (target.parameter.all (fun t => t == .ownedRegion) &&
                      decide (target.parameter.length ≤ r.arrivalRegions.length)) = true
                  · let frisch : Nat → Option Dynamisch := fun slot =>
                      if slot < target.parameter.length then some ⟨.ownedRegion, slot⟩ else none
                    have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
                        (({ r.maskiereFortsetzungen β with lokale := [], temp := frisch } : Rahmen).ruf
                          name target.parameter target.result) := by
                      simp only [Befehl.auswerten, hnd, hrec, hbad, htarget, htypes, hready,
                        frisch, Rahmen.eintrittArgumente, Rahmen.maskiereFortsetzungen, Id.run,
                        pure, if_true, if_false, not_false_eq_true, Bool.not_eq_true,
                        Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                      simp only [hready]
                    have e₂ : (Befehl.starte name).auswerten r live =
                        (({ r with lokale := [], temp := frisch } : Rahmen).ruf
                          name target.parameter target.result) := by
                      simp only [Befehl.auswerten, hnd, hrec, hbad, htarget, htypes, hready,
                        frisch, Rahmen.eintrittArgumente, Id.run, pure, if_true, if_false,
                        not_false_eq_true, Bool.not_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                      simp only [hready]
                    rw [e₁, e₂]
                    have hentry :
                        ({ r.maskiereFortsetzungen β with lokale := [], temp := frisch } : Rahmen) =
                          ({ r with lokale := [], temp := frisch } : Rahmen).maskiereFortsetzungen β := by
                      simp only [Rahmen.maskiereFortsetzungen]
                    rw [hentry]
                    exact ruf_maskiert β ({ r with lokale := [], temp := frisch } : Rahmen) name
                      target.parameter target.result
                  · have e₁ : (Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live =
                        (r.maskiereFortsetzungen β).halt (.ungueltigerRuf name) := by
                      simp only [Befehl.auswerten, hnd, hrec, hbad, htarget, htypes, hready,
                        Rahmen.maskiereFortsetzungen, Id.run, pure, if_true, if_false,
                        not_false_eq_true, Bool.not_eq_true, Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                      simp only [Bool.eq_false_iff.mpr hready]
                    have e₂ : (Befehl.starte name).auswerten r live =
                        r.halt (.ungueltigerRuf name) := by
                      simp only [Befehl.auswerten, hnd, hrec, hbad, htarget, htypes, hready,
                        Id.run, pure, if_true, if_false, not_false_eq_true, Bool.not_eq_true,
                        Bool.false_eq_true, eq_self_iff_true, Rahmen.halt, List.map_cons]
                      simp only [Bool.eq_false_iff.mpr hready]
                    rw [e₁, e₂]
                    simp only [Rahmen.halt, Rahmen.maskiereFortsetzungen, maskiereStack_idempotent, Rahmen.halt, List.map_cons]

private theorem transfer_starte (β : Beschriftung) (r : Rahmen) (live : Nat → Bool)
    (_h : QuellFortsetzungRahmen β r) (name : Identifier) :
    ((Befehl.starte name).auswerten (r.maskiereFortsetzungen β) live).quellSicht β =
      ((Befehl.starte name).auswerten r live).quellSicht β := by
  apply transfer_von_maskiert β (.starte name) r live
  simpa only [Befehl.auswerten] using starte_maskiert β r live name

/-- The pinned statement: every command preserves the source view when the
    saved continuations are masked beforehand, provided the return edges and
    the region-borrow observation agree. -/
theorem quellFortsetzungTransfer_beweis : QuellFortsetzungTransferAussage := by
  unfold QuellFortsetzungTransferAussage
  intro β f r live h
  cases f <;> first
    | exact transfer_zurueck β r live h _ _
    | exact transfer_rueckVoid β r live h
    | exact transfer_rufe β r live h _ _ _
    | exact transfer_pruefeMass β r live h _
    | exact transfer_starte β r live h _
    | exact transfer_bindeRegion β r live h _ _
    | exact transfer_allgemein β _ r live (by trivial)

end Gabbro.Core.Beobachtung
