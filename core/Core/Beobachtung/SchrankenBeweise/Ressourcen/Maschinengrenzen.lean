module

public import Core.Beobachtung.SchrankenBeweise.Ressourcen.Stapelgrenze
public import Core.Beobachtung.SchrankenBeweise.BindungRessourcen
import Core.Sicherheit.Laufkonstruktion
import Core.Ziel.Korrektheit.Pruefer

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Befehl Fragment Rahmen Schrittform)

theorem ressourcenschutz_regionVoll (p : Fragment) (P : Plattform)
    (grenzen : Schrankendaten Nat Rahmen) (a : AussenStart) (image : Ladung) {n : Nat}
    (bild : image.starts 0 = some 0 ∧ image.bytes 0 = some 0)
    (grenze : grenzen.speicher = some n) (voll : n < handoffByteFootprint a.regions) :
    (p.einheit P grenzen).laden a image = none := by
  change (Ast.Semantik.ladeStartbuchung p.eingang p.eintritte p.speicher P a image
    grenzen.speicher).toOption = none
  rw [grenze, ladeStartbuchung_regionVoll p P a image bild voll]
  rfl

/-- The load cut of a concrete run carries the full canonical charge of its grants. -/
theorem ressourcenschutz_start_bytes (P : Plattform) (p : Fragment)
    (grenzen : Schrankendaten Nat Rahmen)
    {h : Umgebung} {ρ : Lauf (p.einheit P grenzen)} (lauf : Laeufe _ h ρ)
    {s : Ast.Semantik.Zustand} (schnitt : ρ.zeit.zustand 0 = some s) :
    (LebendeZellen s).encard = handoffByteFootprint ρ.start.regions := by
  have geladen := lauf.2.2.2.symm.trans schnitt
  rw [(p.laden_start P grenzen geladen).1]
  exact fragment_start_bytes p P grenzen ρ.start

theorem ressourcenschutz_start (P : Plattform) (p : Fragment)
    (grenzen : Schrankendaten Nat Rahmen) : ressourcenStartAussage (p.einheit P grenzen) :=
  ressourcenStart_unterLade (fun _ _ _ geladen => fragmentLadeSchranken p P grenzen geladen)

theorem ressourcenschutz_regel (P : Plattform) (p : Fragment) (grenzen : Schrankendaten Nat Rahmen) (b : Befehl) :
    ressourcenRegelAussage (p.einheit P grenzen) b := by
  intro h ρ lauf t c w spur vor nach vorEq kopf spurEq nachEq step stapelVor speicherVor
  cases step with
  | kontext _ _ regel aus =>
    obtain ⟨i, kopfI, regelI⟩ := regel
    have gleich : i = b := Option.some.inj (kopfI.symm.trans kopf)
    subst i
    let E := p.einheit P grenzen
    let F := b.form.mitStapelgrenze E.schranken.stapel
    have rule : F.ideal c vor w [_] _ := regelI
    exact ⟨Ast.Semantik.klassenSchrankenStapel E F
      (Schrittform.mitStapelgrenze_stapel E b.form) (fun _ => rfl) c vor nach w _ spur rule aus stapelVor,
      Ast.Semantik.klassenSchrankenSpeicher E F c vor nach w _ spur rule aus speicherVor⟩

/-- The same checked transfer supplies the per-form ideal checker row. -/
theorem ressourcenschutz_regelSchranken (P : Plattform) (p : Fragment) (grenzen : Schrankendaten Nat Rahmen) (b : Befehl) :
    Annahme.RegelSchranken (p.einheit P grenzen) b := by
  intro η
  let E := p.einheit P grenzen
  let F := b.form.mitStapelgrenze E.schranken.stapel
  exact @Ast.Semantik.klassenSchranken F.klasse Befehl E b F rfl
    ⟨rfl, rfl, rfl⟩ (Schrittform.mitStapelgrenze_stapel E b.form) (fun _ => rfl) η

private theorem fragmentWiederanlaufSchranken (P : Plattform) (p : Fragment)
    (grenzen : Schrankendaten Nat Rahmen) :
    let E := p.einheit P grenzen
    ∀ (t : Nat) (s : Ast.Semantik.Zustand) (medium : PersistZustand) (c : Kontext),
      UnterGrenze E.schranken.stapel
        (E.schranken.stapelTiefe (E.einrichtung.wiederanlauf.verwerfen
          ((E.einrichtung.wiederanlauf.daten medium.dauerhaft).lokal c))) ∧
      ∀ z, z ∈ LebendeZellen { s.wiederanlauf E.einrichtung.wiederanlauf t medium with
        rechte := (E.einrichtung.wiederanlauf.daten medium.dauerhaft).rechte } → False := by
  intro E t s medium c
  refine ⟨fun _ _ => Nat.zero_le _, ?_⟩
  intro z hz
  have hlt := hz.2
  change z.2 < 0 at hlt
  exact Nat.not_lt_zero _ hlt

/-- Crash recovery clears the continuation stack and starts without live cells. -/
theorem ressourcenschutz_protokoll (P : Plattform) (p : Fragment) (grenzen : Schrankendaten Nat Rahmen) :
    ressourcenProtokollAussage (p.einheit P grenzen) :=
  ressourcenProtokoll_unterWiederanlauf (fragmentWiederanlaufSchranken P p grenzen)

theorem ressourcenschutz_schrankenLokal (P : Plattform) (p : Fragment)
    (grenzen : Schrankendaten Nat Rahmen) : Annahme.SchrankenLokal (p.einheit P grenzen) := by
  let E := p.einheit P grenzen
  refine ⟨fragmentIdealSchranken p P grenzen, ressourcenschutz_regelSchranken P p grenzen,
    ?_, Annahme.tiefenBezug_eq rfl⟩
  intro η lauf t w spur vor nach vorEq spurEq wahl nachEq step stapelVor speicherVor
  cases step with
  | kontext => exact wahl.elim
  | antwort _ s => exact antwortErhalten E stapelVor speicherVor s
  | interrupt _ s => exact unterbrechungErhalten E stapelVor speicherVor s
  | absturz s => exact absturzSchranken E (fragmentWiederanlaufSchranken P p grenzen t vor) stapelVor speicherVor s

theorem ressourcenschutz (P : Plattform) (p : Fragment) (grenzen : Schrankendaten Nat Rahmen) :
    RessourcenPflichten (p.einheit P grenzen) :=
  ⟨ressourcenschutz_start P p grenzen, ressourcenschutz_regel P p grenzen, ressourcenschutz_protokoll P p grenzen⟩

/-- The four resource obligations hold on the unit used by source acceptance. -/
theorem elaborierteRessourcen (P : Plattform) (t : Ast.Unit) :
    RessourcenPflichten (Ziel.Korrektheit.einheitVon P t) ∧
      ∀ b, Annahme.RegelSchranken (Ziel.Korrektheit.einheitVon P t) b :=
  ⟨ressourcenschutz P (Ast.Semantik.fragment .unit t) .leer,
    ressourcenschutz_regelSchranken P (Ast.Semantik.fragment .unit t) .leer⟩

/-- A positive handoff matches the ideal start and satisfies both finite ceilings at every cut. -/
theorem ressourcenschutz_erfuellbar (baum : Ast.Unit) (stapel : Option Nat := some 1) :
    let p := Ast.Semantik.fragment .unit baum
    let grenzen : Schrankendaten Nat Rahmen := { stapel := stapel, speicher := some 1 }
    let E := p.einheit .x86_64 grenzen
    ∃ (h : Umgebung) (ρ : Lauf E) (s : Ast.Semantik.Zustand),
      Laeufe E h ρ ∧ ρ.zeit.zustand 0 = some s ∧ (LebendeZellen s).encard = 1 ∧
      (∀ t, RessourcenPrefix E ρ t) ∧ (I.start E ρ.start).2 = .ok s ∧
      let voll := p.einheit .x86_64 { grenzen with speicher := some 0 }
      ∃ abgelehnt : Lauf voll, Laeufe voll h abgelehnt ∧ abgelehnt.start = ρ.start ∧
        abgelehnt.zeit.zustand 0 = none ∧ (I.start voll abgelehnt.start).2 = .error .regionVoll := by
  intro p grenzen E
  let h := Sicherheit.Laufkonstruktion.umgebung Sicherheit.Laufkonstruktion.leer
  have hardware : Hardware E.katalog h := Sicherheit.Laufkonstruktion.erlaubt _
  have imageOk : E.bild.gueltig E.katalog.plattform.ziel := Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨empty, image, core, assigned, fits, _, _, _, outside⟩ := zulStart_erfuellbar hardware imageOk
  let a : AussenStart := { empty with regions := [⟨0, 1⟩], inputBytes := fun _ => none }
  have startOk : E.ZulStart h a := by
    refine ⟨image, core, assigned, fits, List.pairwise_singleton _ _, ?_,
      (fun _ _ impossible => nomatch impossible), outside⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨Nat.zero_lt_one, ?_, ?_⟩
    · change 1 ≤ 2 ^ (52 : Nat)
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · intro endpoint device selected mmio
      cases endpoint <;> cases selected
      · cases mmio
      · exact Or.inl (by change 1 ≤ 0x10000000; omega)
  let s := (I.startzustand E a).2
  have bild : (h.lade E.bild).starts 0 = some 0 ∧ (h.lade E.bild).bytes 0 = some 0 :=
    ⟨rfl, rfl⟩
  have charge : handoffByteFootprint a.regions = 1 := rfl
  have geladen : E.laden a (h.lade E.bild) = some s := by
    change (Ast.Semantik.ladeStartbuchung p.eingang p.eintritte p.speicher .x86_64 a
      (h.lade E.bild) (some 1)).toOption = some s
    rw [Ast.Semantik.ladeStartbuchung, if_pos bild]
    simp only [startRegionVoll, Option.any, charge,
      decide_eq_false (Nat.lt_irrefl 1), Bool.false_eq_true, ite_false]
    first | rfl | assumption
  obtain ⟨ρ, lauf, startEq⟩ := lauf_ab_start E hardware startOk
  have schnitt : ρ.zeit.zustand 0 = some s := lauf.2.2.2.trans (startEq.symm ▸ geladen)
  have count := ressourcenschutz_start_bytes .x86_64 p grenzen lauf schnitt
  rw [startEq, charge] at count
  refine ⟨h, ρ, s, lauf, schnitt, count,
    b9_b21_aus_pflichten (ressourcenschutz .x86_64 p grenzen) lauf, ?_, ?_⟩
  · rw [startEq]
    apply I.start_ok E
    change decide (1 < handoffByteFootprint a.regions) = false
    rw [charge]
    exact decide_eq_false (Nat.lt_irrefl 1)
  · let zuKlein := { grenzen with speicher := some 0 }
    let voll := p.einheit .x86_64 zuKlein
    obtain ⟨abgelehnt, laeuft, startVoll⟩ := lauf_ab_start voll hardware startOk
    have overflow : 0 < handoffByteFootprint a.regions := charge.symm ▸ Nat.zero_lt_one
    have leer : voll.laden a (h.lade voll.bild) = none :=
      ressourcenschutz_regionVoll p .x86_64 zuKlein a _ bild rfl overflow
    refine ⟨abgelehnt, laeuft, startVoll.trans startEq.symm, ?_, ?_⟩
    · exact laeuft.2.2.2.trans (startVoll.symm ▸ leer)
    · apply I.start_regionVoll voll
      rw [startVoll]
      exact decide_eq_true overflow

end Gabbro.Core.Beobachtung
