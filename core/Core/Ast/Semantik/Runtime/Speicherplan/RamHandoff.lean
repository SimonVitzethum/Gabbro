module

public import Core.Ast.Semantik.Elaborierung
public import Core.Ast.Semantik.Pflichten
public import Core.Ast.Semantik.Runtime.Atom.Quelle
public import Core.Ast.Semantik.Runtime.Klasse.Ankunft
public import Core.Katalog.Erfuellbar
public import Core.Sicherheit.Praefix
public import Core.Verfeinerung.Formen.Abdeckung
public import Core.Ziel.Korrektheit.Beweise2.ZugriffSchrittExistiert

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine Katalog

theorem Fragment.startbuchung_public (p : Fragment) (platform : Plattform) {left right : AussenStart}
    (same : Beobachtung.NiedrigGleich (p.einheit platform) left right) :
    (I.startzustand (p.einheit platform) left).2.buchung =
      (I.startzustand (p.einheit platform) right).2.buchung := by
  have regions : left.regions = right.regions := congrArg (fun proj => proj.2.2.1) same
  change startbuchung left = startbuchung right
  simp only [startbuchung, regions]

/-- The public start grant supplies exactly the handle and extent checked by
    an ordinary source access. Both machines install this same booking. -/
theorem Fragment.handoff_befugt_iff (p : Fragment) (platform : Plattform) (start : AussenStart)
    (context : Kontext) (slot offset : Nat) (right : Sicherheit.Speicherrecht) :
    Zustand.befugt (I.startzustand (p.einheit platform) start).2 context (.region slot offset) right ↔
      context = eintritt ∧ (right = .lesen ∨ right = .schreiben) ∧
        ∃ extent, start.regions[slot]? = some extent ∧ offset < extent.bis - extent.von := by
  constructor
  · rintro ⟨handle, bookedOffset, _, object, _, _, booked, held⟩
    have slotEq : handle.objekt = slot := object
    have ⟨entry, _, slotBound, canAccess⟩ := (startbuchung_haelt start context handle right).1 held
    rw [slotEq] at slotBound
    have grant : start.regions[slot]? = some (start.regions[slot]'slotBound) :=
      List.getElem?_eq_some_iff.mpr ⟨slotBound, rfl⟩
    change ((startbuchung start).umfang handle.objekt)[bookedOffset]? = some (.region slot offset) at booked
    rw [startbuchung_umfang, slotEq] at booked
    have mem := List.mem_of_getElem? booked
    simp only [Beobachtung.handoffCells, Beobachtung.handoffCellsWith, grant, Nat.div_one,
      List.mem_map, List.mem_range] at mem
    obtain ⟨i, inside, equal⟩ := mem
    cases equal
    exact ⟨entry, canAccess, _, grant, inside⟩
  · rintro ⟨rfl, canAccess, extent, granted, inside⟩
    have slotBound := (List.getElem?_eq_some_iff.mp granted).1
    refine ⟨⟨slot, 0⟩, offset, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · change (if slot < start.regions.length then some (⟨slot, 0⟩ : Griff) else none) = some ⟨slot, 0⟩
      exact if_pos slotBound
    · exact ⟨decide_eq_true slotBound, rfl⟩
    · trivial
    · change ((startbuchung start).umfang slot)[offset]? = some (.region slot offset)
      rw [startbuchung_umfang]
      exact Beobachtung.handoffCellsWith_lookup Zelle.region granted
        (by simpa only [Nat.div_one] using inside)
    · exact (startbuchung_haelt start eintritt ⟨slot, 0⟩ right).2 ⟨rfl, rfl, slotBound, canAccess⟩

private theorem local_ramBooking (p : Fragment) (platform : Plattform)
    (classes : p.KlassenRein) {b : Befehl} {c : Kontext} {s next : Zustand} {choice : PUnit} {q : Plan}
    (head : (p.einheit platform).system.kopf s c = some b)
    (step : ((p.einheit platform).system.regel b).ideal c s choice [q] next) :
    (next.buchung.haelt, next.buchung.umfang) = (s.buchung.haelt, s.buchung.umfang) := by
  change b.ideal c s choice [q] next at step
  rcases classes b (kopf_mem head) with privateForm | ⟨z, rfl⟩
  · rw [((b.ideal_privat privateForm c s choice [q] next).1 step).2] <;> rfl
  · rcases (z.ideal_iff c s choice [q] next).1 step with ⟨_, _, refused⟩ | ⟨_, _, _, _, granted⟩
    · rw [refused] <;> rfl
    · rw [granted]
      cases z <;> rfl

/-- The current source instruction classes retain the public initial RAM
    allocation. A crash clears those rights along with the volatile frames. -/
theorem Fragment.ramBooking_epoch (p : Fragment) (platform : Plattform)
    (classes : p.KlassenRein) (run : I.Lauf (p.einheit platform))
    (valid : I.Laeufe (p.einheit platform) run) (tick : Nat) :
    let s := run.zeit.zustand tick
    let book := if s.epoche = 0 then startbuchung run.start else Sicherheit.Buchung.leer
    (s.buchung.haelt, s.buchung.umfang) = (book.haelt, book.umfang) := by
  dsimp only
  induction tick with
  | zero => rw [valid.2.2.2.1] <;> rfl
  | succ tick ih =>
    cases run.zeit.takt tick with
    | wartet _ same _ => rw [same]; exact ih
    | schritt _ step =>
      cases step with
      | @kontext _ _ q _ _ choice _ _ rule executes =>
        obtain ⟨b, head, transfer⟩ := rule
        have still := Befehl.klassenGut_aktion_still (classes b (kopf_mem head))
          (w := choice) (by exact transfer)
        obtain ⟨frame, _, _, protocolState, action, _, state⟩ := executes
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch, _, stable⟩ := action.still_erhaelt still
        rw [state]
        change (protocolState.buchung.haelt, protocolState.buchung.umfang) =
          ((if protocolState.epoche = 0 then startbuchung run.start else Sicherheit.Buchung.leer).haelt,
            (if protocolState.epoche = 0 then startbuchung run.start else Sicherheit.Buchung.leer).umfang)
        rw [stable, epoch, frame.epoche, local_ramBooking p platform classes head transfer]
        exact ih
      | antwort _ step => rw [step.2.2.2]; exact ih
      | interrupt _ step =>
        obtain ⟨_, _, _, _, _, _, _, _, _, _, state⟩ := step
        rw [state]
        exact ih
      | iommu _ => exact (Bool.false_ne_true (by assumption)).elim
      | absturz step =>
        rw [step.genau.2]
        simp only [Zustand.wiederanlauf, Nat.succ_ne_zero, if_false] <;> rfl

/-- In compared source runs, public loader equality and an equal crash epoch
    suffice to couple the access holdings and allocation extents. -/
theorem Fragment.ramBooking_public (p : Fragment) (platform : Plattform)
    (classes : p.KlassenRein) (left right : I.Lauf (p.einheit platform))
    (leftValid : I.Laeufe (p.einheit platform) left) (rightValid : I.Laeufe (p.einheit platform) right)
    (starts : Beobachtung.NiedrigGleich (p.einheit platform) left.start right.start)
    (tick : Nat) (epoch : (left.zeit.zustand tick).epoche = (right.zeit.zustand tick).epoche) :
    let v := left.zeit.zustand tick
    let w := right.zeit.zustand tick
    (v.buchung.haelt, v.buchung.umfang) = (w.buchung.haelt, w.buchung.umfang) := by
  have bookings : startbuchung left.start = startbuchung right.start := p.startbuchung_public platform starts
  dsimp only
  rw [p.ramBooking_epoch platform classes left leftValid tick,
    p.ramBooking_epoch platform classes right rightValid tick, epoch, bookings]

private theorem handoffImageValid : bild.gueltig Plattform.x86_64.ziel := by
  refine ⟨List.Mem.head _, ?_, ?_⟩
  · intro a byte present
    change (if a = 0 then some 0 else none) = some byte at present
    split at present
    · rename_i atZero
      subst a
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · cases present
  · intro a member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨0, rfl⟩

private theorem handoffRegionValid :
    ∀ x ∈ ([⟨0x1000, 0x2000⟩] : List Strecke),
      x.von < x.bis ∧ x.bis ≤ 2 ^ Plattform.x86_64.ziel.physicalBits ∧
      ∀ e d, Plattform.x86_64.geraet e = some d → d.bus = .mmio → x.getrennt d.window := by
  intro x member
  obtain rfl := List.mem_singleton.mp member
  refine ⟨?_, ?_, ?_⟩
  · change (0x1000 : Nat) < 0x2000
    omega
  · change 0x2000 ≤ 2 ^ (52 : Nat)
    omega
  · intro endpoint device existsDevice mmio
    cases endpoint with
    | uart =>
      change some Plattform.x86_64.uart = some device at existsDevice
      cases existsDevice
      cases mmio
    | virtio =>
      change some Plattform.x86_64.virtio = some device at existsDevice
      cases existsDevice
      exact Or.inl (show 0x2000 ≤ 0x10000000 by omega)
    | bios | uefi | psci | sbi | hosted | cProcess => cases existsDevice

private theorem handoffFrame (p : Fragment) (platform : Plattform) (hw : HwLauf)
    (tick : Nat) (b : Befehl) (s : Zustand) (frame : b.klasse = .lokal ∨ b.klasse = .ruf)
    (offered : KannSchreiten hw tick eintritt s) (live : (hw.angebot tick).crash = false)
    (head : (p.einheit platform).system.kopf s eintritt = some b) :
    Lauffolge (p.einheit platform) hw tick (some s) (.kontext eintritt (), ⟨[], []⟩)
      (some (b.nach eintritt s)) := by
  have privateForm : b.Privat := frame.elim Or.inl (fun h => Or.inr (Or.inl h))
  have execution := b.vollzug (p.einheit platform).einrichtung tick eintritt s privateForm
  rw [b.maschinennach_lokal_ruf frame tick eintritt s (b.nach eintritt s)] at execution
  exact .schritt (.kontext live offered
    ⟨b, head, (b.impl_privat privateForm eintritt s () _ _).2 ⟨rfl, rfl⟩⟩ execution)

private theorem handoffFrame_arrival (b : Befehl) (s : Zustand) :
    ((b.nach eintritt s).lokal eintritt).arrivalRegions = (s.lokal eintritt).arrivalRegions := by
  change (Function.update s.lokal eintritt (b.auswerten (s.lokal eintritt) s.regionLive) eintritt).arrivalRegions = _
  rw [Function.update_self]
  exact ankunftUnveraendert b (s.lokal eintritt) s.regionLive

private theorem memorySpur_matches {left right : Option (SchrittWahl PUnit × SchrittSpur Zelle Int)}
    (matched : I.SpurAbgleich left right)
    (visible : ∀ choice spur, left = some (choice, spur) → spur.speicher ≠ []) : right = left := by
  cases matched with
  | pause => rfl
  | privat context choice => exact (visible (.kontext context choice) ⟨[], []⟩ rfl rfl).elim
  | schritt => rfl

private def handoffSource : Ast.Unit := by
  let regionName := keywordName 'r' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)
  let resultName := keywordName 'x' [] (by decide) (fun _ member => (List.not_mem_nil member).elim)
  have regionOrdinary : ordinaryLocal regionName := (directName_of_singleton (name := regionName) rfl).1
  have resultOrdinary : ordinaryLocal resultName := (directName_of_singleton (name := resultName) rfl).1
  have resultNotMut : resultName.val ≠ "mut".toList := by
    change ['x'] ≠ ['m', 'u', 't']
    intro same
    cases same
  let parameter : Parameter [] := ⟨regionName, .ownedRegion, trivial, regionOrdinary⟩
  let scope := functionScope [] [parameter]
  let written := WrittenType.integer false 8 none
  have valid : written.valid scope := by
    change 1 ≤ 8 ∧ 8 ≤ 64 ∧ (0 : Int) ≤ 0 ∧ (0 : Int) ≤ 255 ∧ (255 : Int) ≤ 255
    omega
  let swap : Access scope (written.binding resultName false false :: scope) :=
    .swap resultName ⟨resultNotMut, resultOrdinary⟩ written valid .here trivial regionOrdinary
      (Expr.lit 0) (Expr.lit 5) .ra
  let entry : Decl [] [] := .function mainName mainName_direct [parameter] none
    (fun _ impossible => (List.not_mem_nil impossible).elim) none
    (.braces (.step (.access swap) .done)) (List.nodup_singleton _) (fun h => nomatch h) none
  exact ⟨[], .step entry .done⟩

/-- One admitted external RAM region is installed by the actual source
    loader. The registered entry and its two operand steps reach the atomic
    exchange, which records the same memory effect in both machines. -/
theorem quellRamHandoff_erfuellbar :
    ∃ (source : Ast.Unit) (env : Katalog.Umgebung)
      (concrete : Maschine.Lauf ((fragment .unit source).einheit .x86_64))
      (ideal : I.Lauf ((fragment .unit source).einheit .x86_64)) (extent : Strecke)
      (spur : SchrittSpur Zelle Int) (read : Int),
      let E := (fragment .unit source).einheit .x86_64
      Maschine.Laeufe E env concrete ∧ I.Laeufe E ideal ∧ I.Laufabgleich concrete ideal ∧
      concrete.start.regions[0]? = some extent ∧ extent.von < extent.bis ∧
      concrete.zeit.spur 4 = some (.kontext eintritt (), spur) ∧
      ideal.zeit.spur 4 = some (.kontext eintritt (), spur) ∧
      (.kontext eintritt, ⟨.rmw, .region 0 0, .ra, read, 5⟩) ∈ spur.speicher := by
  let platform := Plattform.x86_64
  let sight : Nat → AussenVerlauf → AussenSicht := fun _ _ => .leer
  let env := Umgebung.referenz platform.katalog 1 sight
  let hw := Umgebung.referenzLauf platform.katalog 1 sight
  have fair := Umgebung.referenz_fair platform.katalog 1 sight platform.katalog_wohlgeformt Nat.zero_lt_one
  let start : AussenStart := ⟨0, fun i => if i = 0 then some 0 else none,
    [⟨0x1000, 0x2000⟩], fun _ => none, env.politik.sicht 0 []⟩
  let z : Zugriffsform := .tausche 0 0 0 1 (.int 0 255) .ra
  let b := Befehl.zugriff z
  let p := fragment .unit handoffSource
  let E := p.einheit platform
  have admitted : E.ZulStart env start := by
    refine ⟨handoffImageValid, Nat.zero_lt_one, ?_, ?_, ?_, handoffRegionValid, ?_, rfl⟩
    · intro i h
      have zero : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      exact ⟨0, by rw [zero]; rfl⟩
    · intro i c selected
      change (if i = 0 then some 0 else none) = some c at selected
      split at selected
      · rename_i zero
        cases selected
        refine ⟨?_, Nat.zero_lt_one⟩
        rw [zero]
        exact Nat.zero_lt_one
      · cases selected
    · exact .cons (fun _ member => (List.not_mem_nil member).elim) .nil
    · intro _ _ absent
      cases absent
  let s₀ := (I.startzustand E start).2
  let header : Befehl := .definiere mainName [.ownedRegion] none 0 7 false [] none
  let enter : Befehl := .starte mainName
  let s₁ := header.nach eintritt s₀
  let s₂ := enter.nach eintritt s₁
  let s₃ := (Befehl.literal 0 0).nach eintritt s₂
  let s₄ := (Befehl.literal 1 5).nach eintritt s₃
  have offer (t : Nat) : hw.gelegenheit t 0 := by
    change some (t % 1) = some 0
    rw [Nat.mod_one]
  have h₀ := handoffFrame p platform hw 0 header s₀ (Or.inl rfl) ⟨0, offer 0, rfl, rfl⟩ rfl rfl
  have h₁ := handoffFrame p platform hw 1 enter s₁ (Or.inr rfl) ⟨0, offer 1, rfl, rfl⟩ rfl rfl
  have h₂ := handoffFrame p platform hw 2 (.literal 0 0) s₂ (Or.inl rfl) ⟨0, offer 2, rfl, rfl⟩ rfl rfl
  have h₃ := handoffFrame p platform hw 3 (.literal 1 5) s₃ (Or.inl rfl) ⟨0, offer 3, rfl, rfl⟩ rfl rfl
  have granted (right : Sicherheit.Speicherrecht) (allowed : right = .lesen ∨ right = .schreiben) :
      Zustand.befugt s₄ eintritt (.region 0 0) right := by
    have fits : (0 : Nat) < 0x2000 - 0x1000 := by omega
    have base := (p.handoff_befugt_iff platform start eintritt 0 0 right).2
      ⟨rfl, allowed, ⟨0x1000, 0x2000⟩, rfl, fits⟩
    have arrival : (s₄.lokal eintritt).arrivalRegions = (s₀.lokal eintritt).arrivalRegions :=
      (handoffFrame_arrival (.literal 1 5) s₃).trans
        ((handoffFrame_arrival (.literal 0 0) s₂).trans
          ((handoffFrame_arrival enter s₁).trans (handoffFrame_arrival header s₀)))
    have rights : s₄.rechte = s₀.rechte := rfl
    have loans : s₄.leihen = s₀.leihen := rfl
    have booking : s₄.buchung = s₀.buchung := rfl
    change Zustand.befugt s₀ eintritt (.region 0 0) right at base
    simpa only [Zustand.befugt, Zustand.griff, arrival, rights, loans, booking] using base
  have atomic : Speicher.Modus.ra ≠ .na := by
    intro same
    cases same
  have both : z.klasse.befugt (z.operand (s₄.lokal eintritt)) s₄ eintritt := by
    change Zustand.befugt s₄ eintritt (.region 0 0) .lesen ∧ Zustand.befugt s₄ eintritt (.region 0 0) .schreiben ∧
      Speicher.Modus.ra ≠ .na
    exact ⟨granted _ (Or.inl rfl), granted _ (Or.inr rfl), atomic⟩
  have memoryGood : s₄.SpeicherGut :=
    ⟨Speicher.Zustand.leer_konsistent, Speicher.Zustand.leer_vollstaendig⟩
  obtain ⟨read, es, graph, memory⟩ :=
    Ziel.Korrektheit.ZugriffSchritt.speicherzug_nachWert_existiert s₄.initial (.kontext eintritt)
      memoryGood.1 memoryGood.2 (.region 0 0) .ra (fun _ => (.rmw, 5))
      (fun _ => trivial) (fun _ impossible => by cases impossible) (fun _ _ => atomic)
  let plan := b.form.plan (s₄.lokal eintritt) read
  let out := b.form.zugriffNach eintritt s₄ read
  let post := { out with graph := graph }
  have localRule : b.form.zugriffsschritt eintritt s₄ [plan] out :=
    Or.inr ⟨both, read, Or.inl rfl, rfl, rfl⟩
  have access : b.impl eintritt s₄ () [plan] out := (z.ideal_iff eintritt s₄ () _ _).2 localRule
  have execution : FuehrtSchrittAus E.einrichtung 4 eintritt s₄ out plan ⟨es, []⟩ post := by
    refine ⟨zugriffsschritt_rahmen _ _ _ _ localRule, zugriffsschritt_liest _ _ _ _ localRule,
      [], out, .intern, ?_, rfl⟩
    exact memory
  have reached : E.system.kopf s₄ eintritt = some b := rfl
  have ready : KannSchreiten hw 4 eintritt s₄ := ⟨0, offer 4, rfl, rfl⟩
  let spur : SchrittSpur Zelle Int := ⟨es, []⟩
  have swapCut : Lauffolge E hw 4 (some s₄) (.kontext eintritt (), spur) (some post) :=
    .schritt (.kontext rfl ready ⟨b, reached, access⟩ execution)
  have event : (.kontext eintritt, ⟨.rmw, .region 0 0, .ra, read, 5⟩) ∈ spur.speicher := by
    cases memory with
    | cons _ _ tail =>
      cases tail
      exact List.mem_append_right _ (List.mem_cons_self ..)
  let steps := Lauffolge E hw
  obtain ⟨rest, restStart⟩ := Zeitlauf.existiert (fun t => steps (t + 5)) (some post)
  let cutFour := Sicherheit.voran (schritt := fun t => steps (t + 4)) rest (some s₄) _ (restStart.symm ▸ swapCut)
  let cutThree := Sicherheit.voran (schritt := fun t => steps (t + 3)) cutFour (some s₃) _ h₃
  let cutTwo := Sicherheit.voran (schritt := fun t => steps (t + 2)) cutThree (some s₂) _ h₂
  let cutOne := Sicherheit.voran (schritt := fun t => steps (t + 1)) cutTwo (some s₁) _ h₁
  let concrete : Maschine.Lauf E := ⟨start, hw, Sicherheit.voran (schritt := steps) cutOne (some s₀) _ h₀⟩
  have valid : Maschine.Laeufe E env concrete := ⟨fair.hardware, fair.konform, admitted, rfl, rfl⟩
  have simulation := (p.simBasis platform).mit_formen (sim_formen p platform)
  obtain ⟨ideal, idealValid, matched, _, _⟩ := I.laufabgleich simulation.abgleich valid valid.start_erlaubt
  have concreteCut : concrete.zeit.spur 4 = some (.kontext eintritt (), spur) := rfl
  have idealCut : ideal.zeit.spur 4 = some (.kontext eintritt (), spur) := by
    refine (memorySpur_matches (matched.spur 4) ?_).trans concreteCut
    intro choice other seen empty
    have same := congrArg Prod.snd (Option.some.inj (concreteCut.symm.trans seen))
    have noEvents : spur.speicher = [] := (congrArg SchrittSpur.speicher same).trans empty
    exact List.not_mem_nil (noEvents ▸ event)
  have nonempty : (0x1000 : Nat) < 0x2000 := by omega
  exact ⟨handoffSource, env, concrete, ideal, ⟨0x1000, 0x2000⟩, spur, read,
    valid, idealValid, matched, rfl, nonempty, concreteCut, idealCut, event⟩

end Gabbro.Core.Ast.Semantik
