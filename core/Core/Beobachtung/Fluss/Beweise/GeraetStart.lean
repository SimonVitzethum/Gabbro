module

public import Core.Beobachtung.Fluss.Beweise.GeraetKopplung
public import Core.Ast.LowLevel.DeviceUnit

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Gabbro.Core.Ast.LowLevel.Device

/-- Public source-state equality is reflexive for every unit. -/
theorem geraet_quellgleich_refl {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type}
    {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form} (v : Zustand L Ort Wert Raum Lok Grund) :
    QuellzustandGleich E v v := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro c p _
    rfl
  · intro c
    rfl
  · intro x
    rfl
  · intro c
    rfl

/-- The device loader installs empty ledgers: a successful load starts with no
    question, no history, no answer and no consumption. -/
theorem geraete_laden_ledger_leer {k : Katalog} {scope : Gabbro.Core.Ast.Scope}
    {locals : Gabbro.Core.Ast.Umgebung scope} {d : Denotation k scope}
    {start : AussenStart} {load : Ladung} {z : State}
    (geladen : ((d.unit locals).laden start load) = some z) :
    z.fragen = [] ∧ z.verlauf = [] ∧ z.antworten = [] ∧ z.verbraucht = (fun _ => 0) ∧
      z.verworfen = (fun _ => 0) := by
  unfold Denotation.unit Gabbro.Core.Ast.LowLevel.Device.unit at geladen
  dsimp only at geladen
  split at geladen
  · obtain rfl := Option.some.inj geladen
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · cases geladen

private theorem geraete_startHandoff_gleich {k : Katalog} {scope : Gabbro.Core.Ast.Scope}
    {locals : Gabbro.Core.Ast.Umgebung scope} {d : Denotation k scope} {s₁ s₂ : AussenStart}
    (start : NiedrigGleich (d.unit locals) s₁ s₂) :
    deviceHandoffValid d.binding s₁ = deviceHandoffValid d.binding s₂ := by
  have visible {A : Type} (item : A) : sichtbar ((∅ : Etikett) ∪ ∅) item = some item := by
    simp only [Finset.empty_union, sichtbar, oeffentlich, decide_eq_true_eq, ite_true]
  have unmask (channel : Option Handle) :
      channel.bind (fun h => sichtbar ((∅ : Etikett) ∪ ∅) h) = channel := by
    cases channel <;> simp only [Option.bind_none, Option.bind_some, visible]
  have outside : niedereAussensicht (.leer : Etiketten Nat) s₁.outside =
      niedereAussensicht (.leer : Etiketten Nat) s₂.outside :=
    congrArg (fun p => p.2.2.2.2) start
  have objects : s₁.outside.objects = s₂.outside.objects := by
    funext object
    have seen := congrFun (congrArg Prod.fst outside) object
    change sichtbar ((∅ : Etikett) ∪ ∅) (s₁.outside.objects object) =
      sichtbar ((∅ : Etikett) ∪ ∅) (s₂.outside.objects object) at seen
    simpa only [visible, Option.some.injEq] using seen
  have channels : s₁.outside.channels = s₂.outside.channels := by
    funext endpoint slot
    have seen := congrFun (congrFun (congrArg (fun p => p.2.1) outside) endpoint) slot
    change (s₁.outside.channels endpoint slot).bind (fun h => sichtbar ((∅ : Etikett) ∪ ∅) h) =
      (s₂.outside.channels endpoint slot).bind (fun h => sichtbar ((∅ : Etikett) ∪ ∅) h) at seen
    simpa only [unmask] using seen
  simp only [deviceHandoffValid, AussenSicht.gueltig, AussenSicht.herkunft, objects, channels] <;> rfl

/-- The two device loads coincide under a compared start: the load bytes and
    starts agree through the low environment projection, and the boot core
    and admitted device handle agree through the low start projection. -/
theorem geraete_laden_gleich {k : Katalog} {scope : Gabbro.Core.Ast.Scope}
    {locals : Gabbro.Core.Ast.Umgebung scope} {d : Denotation k scope}
    {h₁ h₂ : Umgebung} {s₁ s₂ : AussenStart}
    (umgebung : GleicheNiedrigeUmgebung (d.unit locals) h₁ h₂)
    (start : NiedrigGleich (d.unit locals) s₁ s₂) :
    (d.unit locals).laden s₁ (h₁.lade (d.unit locals).bild) =
      (d.unit locals).laden s₂ (h₂.lade (d.unit locals).bild) := by
  have hladeFun := congrArg (fun p => p.2.2.2.2.1) umgebung
  have hbild := congrFun hladeFun (d.unit locals).bild
  have hstarts : (h₁.lade (d.unit locals).bild).starts = (h₂.lade (d.unit locals).bild).starts := by
    have h := congrArg (fun b : Ladebild => b.starts) hbild
    simp only at h
    exact h
  have hbytes : (h₁.lade (d.unit locals).bild).bytes = (h₂.lade (d.unit locals).bild).bytes := by
    have h := congrArg (fun b : Ladebild => b.startBytes) hbild
    simp only [Bild.beobachtung] at h
    exact h
  have hassign : s₁.assignment = s₂.assignment :=
    congrArg (fun p => p.2.1) start
  have hstarts0 : (h₁.lade (d.unit locals).bild).starts 0 = (h₂.lade (d.unit locals).bild).starts 0 := by
    simp only [hstarts]
  have hbytes0 : (h₁.lade (d.unit locals).bild).bytes 0 = (h₂.lade (d.unit locals).bild).bytes 0 := by
    simp only [hbytes]
  have hcore : s₁.assignment 0 = s₂.assignment 0 := by
    simp only [hassign]
  have hmed : Gabbro.Core.Ast.LowLevel.medium s₁ = Gabbro.Core.Ast.LowLevel.medium s₂ := rfl
  have hvalid := geraete_startHandoff_gleich (d := d) start
  have hbild_eq : (d.unit locals).bild = Gabbro.Core.Ast.LowLevel.image := rfl
  have hstarts_img : (h₁.lade Gabbro.Core.Ast.LowLevel.image).starts =
      (h₂.lade Gabbro.Core.Ast.LowLevel.image).starts := hbild_eq ▸ hstarts
  have hbytes_img : (h₁.lade Gabbro.Core.Ast.LowLevel.image).bytes =
      (h₂.lade Gabbro.Core.Ast.LowLevel.image).bytes := hbild_eq ▸ hbytes
  have hstarts0_img : (h₁.lade Gabbro.Core.Ast.LowLevel.image).starts 0 =
      (h₂.lade Gabbro.Core.Ast.LowLevel.image).starts 0 := by
    simp only [hstarts_img]
  have hbytes0_img : (h₁.lade Gabbro.Core.Ast.LowLevel.image).bytes 0 =
      (h₂.lade Gabbro.Core.Ast.LowLevel.image).bytes 0 := by
    simp only [hbytes_img]
  simp only [Denotation.unit, Gabbro.Core.Ast.LowLevel.Device.unit, hstarts0_img,
    hbytes0_img, hcore, hmed, hvalid] <;> rfl

/-- The strengthened coupling holds at cut zero for every compared device run:
    both runs load the same state, so the low prefixes, the public states, the
    machine fields and the four ledgers all agree. -/
theorem geraete_start_kopplungAussage {k : Katalog} {scope : Gabbro.Core.Ast.Scope}
    {locals : Gabbro.Core.Ast.Umgebung scope} {d : Denotation k scope}
    {h₁ h₂ : Umgebung} {ρ₁ ρ₂ : Lauf (d.unit locals)}
    (vergleich : Vergleich (d.unit locals) h₁ h₂ ρ₁ ρ₂) (predictor : Praediktor) :
    GeraeteKopplungAussage (d.unit locals) ρ₁ ρ₂ predictor 0 0 := by
  have ladenEq := geraete_laden_gleich (d := d) vergleich.umgebung vergleich.start
  have zustand₁ : ρ₁.zeit.zustand 0 = (d.unit locals).laden ρ₁.start (h₁.lade (d.unit locals).bild) :=
    vergleich.links.anfang
  have zustand₂ : ρ₂.zeit.zustand 0 = (d.unit locals).laden ρ₂.start (h₂.lade (d.unit locals).bild) :=
    vergleich.rechts.anfang
  have zustandEq : ρ₁.zeit.zustand 0 = ρ₂.zeit.zustand 0 := by
    simp only [zustand₁, zustand₂, ladenEq]
  have hpre : NiedrigeBeob (d.unit locals) ρ₁ predictor 0 =
      NiedrigeBeob (d.unit locals) ρ₂ predictor 0 := by
    simp only [NiedrigeBeob, NiedrigeBeob.praefix, zustandEq, ladefehlerBeob_niedrig vergleich.start]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hrefl : ∀ L : List (NiedrigesEreignis Nat UInt8 PUnit PUnit),
          List.Forall₂ (EreignisAequiv (d.unit locals).fluss.freigabe) L L := by
        intro L
        induction L with
        | nil => exact List.Forall₂.nil
        | cons x xs ih => exact List.Forall₂.cons (EreignisAequiv.gleich x) ih
      simp only [hpre, List.take_length]
      exact hrefl _
    · intro v w hv hw
      have vw : v = w := Option.some.inj (hv.symm.trans (zustandEq.trans hw))
      subst vw
      exact ⟨geraet_quellgleich_refl _, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hpre]
  · intro v w hv hw
    have vw : v = w := Option.some.inj (hv.symm.trans (zustandEq.trans hw))
    subst vw
    exact ⟨GeraeteLedgerGleichAussage.refl _, rfl⟩

end Gabbro.Core.Beobachtung
