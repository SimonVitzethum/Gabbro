/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotVorgang.lean
  Subject:   THE SLOT VORGANG: STEPS, CHECK AND BRIDGE (PERFECT-MODEL §8.3 items 1–3, 6, 10).

  The dynamic layer over `SlotObjekte`: Vorgang states and steps, the decidable checker
  (`pruefeSlotVorgang`, sound), the reset expansion, the per-step bridge to `Ref` and to
  `FreigabenGueltig`, and the dual-violation theorem (stale use violates both readings).
  The induction over Vorgang traces is the open `SlotBildSicherVorgangAussage`.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotObjekte
public import Core.Ast.Aggregate.Carrier.SlotZellen
public import Core.Trusted.Machine
public import Core.Trusted.Properties

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref
open Gabbro.Core.Sicherheit
open Gabbro.Core.Annahme

variable {L Ort Wert Raum Lok Grund : Type}

/-- The Vorgang state: the slot layer, the authority, the last handed generation per slot and
    the object allocator. The handed generation (`hande`) stays one below the stand's counter
    for live slots, so the current handle is always nameable without subtraction in proofs. -/
structure SlotVorgangZustand where
  stand : SlotStand
  rechte : Maschine.Rechte
  hande : Nat → Nat
  vergabe : ObjektVergabe

/-- The current handle of a live slot with the given object. -/
def SlotVorgangZustand.aktuell (z : SlotVorgangZustand) (slot o : Nat) : Maschine.Griff :=
  ⟨o, z.hande slot⟩

/-- The Vorgang invariant: the slot and allocator invariants hold; every assigned live slot
    has a valid current handle one below the stand counter; every assigned dead slot is
    revoked with the generation at or one past the handed one. -/
def SlotVorgangInvariante (z : SlotVorgangZustand) : Prop :=
  SlotInvariante z.stand ∧ VergabeInvariante z.vergabe ∧
  (∀ slot o, z.vergabe.objekt (slotSchluessel z.stand.traeger slot) = some o →
    z.stand.lebend slot = true →
    z.rechte.Gueltig ⟨o, z.hande slot⟩ ∧ z.hande slot + 1 = z.stand.gen slot) ∧
  (∀ slot o, z.vergabe.objekt (slotSchluessel z.stand.traeger slot) = some o →
    z.stand.lebend slot = false →
    z.rechte.lebt o = false ∧
    (z.rechte.gen o = z.hande slot ∨ z.rechte.gen o = z.hande slot + 1)) ∧
  (∀ slot, z.stand.lebend slot = true →
    ∃ o, z.vergabe.objekt (slotSchluessel z.stand.traeger slot) = some o)

/-- The empty Vorgang state over a carrier. -/
def SlotVorgangZustand.leer (traeger kapazitaet : Nat) (offen : Bool) : SlotVorgangZustand :=
  ⟨SlotStand.leer traeger kapazitaet offen, ⟨fun _ => false, fun _ => 0⟩,
    fun _ => 0, ObjektVergabe.leer⟩

/-- The empty Vorgang state satisfies the invariant. -/
theorem vorgangLeer_erhaelt (traeger kapazitaet : Nat) (offen : Bool) :
    SlotVorgangInvariante (SlotVorgangZustand.leer traeger kapazitaet offen) := by
  refine ⟨slotInvariante_leer _ _ _, vergabeLeer_erhaelt, fun slot o h _ => ?_, fun slot o h => ?_,
    fun slot h => ?_⟩
  · simp only [SlotVorgangZustand.leer, SlotStand.leer, ObjektVergabe.leer] at h
    cases h
  · simp only [SlotVorgangZustand.leer, SlotStand.leer, ObjektVergabe.leer] at h ⊢
    cases h
  · simp only [SlotVorgangZustand.leer, SlotStand.leer, ObjektVergabe.leer] at h
    cases h

/-- Vorgang steps: slot operations through the allocator plus frame/scope exits. Allocation
    assigns the key its fresh object; release and access resolve it; `austritt` frees a frame
    or scope object (`art` `1`/`2`). Reset is `resetFalte` below, not a step. -/
inductive SlotVorgang where
  | alloc (c : Maschine.Kontext) (dur : Nat)
  | free (c : Maschine.Kontext) (handle : SlotHandle) (dur : Nat)
  | zugriff (c : Maschine.Kontext) (handle : SlotHandle) (ev : Ref.Event) (dur : Nat)
  | austritt (c : Maschine.Kontext) (art x tiefe : Nat) (dur : Nat)

/-- One Vorgang step: the new state, the recorded releases and the emitted `Ref` steps. -/
def SlotVorgangZustand.schritt (z : SlotVorgangZustand) : SlotVorgang →
    Option (SlotVorgangZustand × List Wirkung × List Step)
  | .alloc c dur =>
    match z.vergabe.belegen (slotSchluessel z.stand.traeger z.stand.arena.belegt) with
    | (v', o) =>
      match z.stand.schritt (.alloc c.nummer o dur) with
      | none => none
      | some (stand', r) =>
        some ({ z with stand := stand', vergabe := v', rechte := z.rechte.beleben o, hande := Function.update z.hande z.stand.arena.belegt (z.stand.gen z.stand.arena.belegt) }, [], [r])
  | .free c h dur =>
    match z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
    | none => none
    | some o =>
      match z.stand.schritt (.free c.nummer h o dur) with
      | none => none
      | some (stand', r) =>
        some ({ z with stand := stand', rechte := z.rechte.widerrufen o }, [Wirkung.freigabe c (z.rechte.ausgeben o)], [r])
  | .zugriff c h ev dur =>
    match z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
    | none => none
    | some o =>
      match z.stand.schritt (.zugriff c.nummer h o ev dur) with
      | none => none
      | some (stand', r) => some ({ z with stand := stand' }, [], [r])
  | .austritt c art x tiefe dur =>
    match z.vergabe.objekt (art, x, tiefe) with
    | none => none
    | some o =>
      if z.rechte.lebt o then
        some ({ z with rechte := z.rechte.widerrufen o }, [Wirkung.freigabe c (z.rechte.ausgeben o)], [.free c.nummer { loc := o, gen := (z.rechte.ausgeben o).gen, write := true } dur])
      else none

/-- A Vorgang trace and what it records and emits. -/
def SlotVorgangZustand.VorgangLauf (z : SlotVorgangZustand) : List SlotVorgang →
    Option (SlotVorgangZustand × List Wirkung × List Step)
  | [] => some (z, [], [])
  | v :: rest =>
    match z.schritt v with
    | none => none
    | some (z', w, r) =>
      match z'.VorgangLauf rest with
      | none => none
      | some (z'', ws, rs) => some (z'', w ++ ws, r ++ rs)

/-- The static discipline at Vorgang level: the trace takes no refused step. -/
def SlotVorgangGueltig (z : SlotVorgangZustand) (spur : List SlotVorgang) : Prop :=
  ∃ z' ws rs, z.VorgangLauf spur = some (z', ws, rs)

/-- Folding one `free` per live slot of the carrier: the `reset` expansion. Handles name the
    last handed generation from `hande`, so every folded free is placed. -/
def SlotVorgangZustand.resetFalte (z : SlotVorgangZustand) : List Nat → Maschine.Kontext →
    Nat → Option (SlotVorgangZustand × List Wirkung × List Step)
  | [], _, _ => some (z, [], [])
  | s :: rest, c, dur =>
    match z.schritt (.free c ⟨z.stand.traeger, s, z.hande s⟩ dur) with
    | none => none
    | some (z', w, r) =>
      match z'.resetFalte rest c dur with
      | none => none
      | some (z'', ws, rs) => some (z'', w ++ ws, r ++ rs)

/-- The reset step: one `free` per live slot of the ending generation, then the invisible
    counter reset. Objects persist in the map, so a reallocated slot reuses its object with a
    fresh generation. -/
def SlotVorgangZustand.resetSchritt (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (dur : Nat) : Option (SlotVorgangZustand × List Wirkung × List Step) :=
  match z.resetFalte (List.range z.stand.arena.belegt |>.filter z.stand.lebend) c dur with
  | none => none
  | some (z', ws, rs) => some ({ z' with stand := z'.stand.beendeReset }, ws, rs)

/-- The decidable checker over Vorgang traces. -/
def pruefeSlotVorgang (z : SlotVorgangZustand) : List SlotVorgang → Bool
  | [] => true
  | v :: rest =>
    match z.schritt v with
    | none => false
    | some (z', _, _) => pruefeSlotVorgang z' rest

/-- Equation lemmas by `rfl` for the Vorgang step. -/
theorem vorgang_schritt_alloc_eq (z : SlotVorgangZustand) (c : Maschine.Kontext) (dur : Nat) :
    z.schritt (.alloc c dur) =
      match z.vergabe.belegen (slotSchluessel z.stand.traeger z.stand.arena.belegt) with
      | (v', o) =>
        match z.stand.schritt (.alloc c.nummer o dur) with
        | none => none
        | some (stand', r) =>
          some ({ z with stand := stand', vergabe := v', rechte := z.rechte.beleben o, hande := Function.update z.hande z.stand.arena.belegt (z.stand.gen z.stand.arena.belegt) }, [], [r]) := rfl

theorem vorgang_schritt_free_eq (z : SlotVorgangZustand) (c : Maschine.Kontext) (h : SlotHandle)
    (dur : Nat) :
    z.schritt (.free c h dur) =
      match z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
      | none => none
      | some o =>
        match z.stand.schritt (.free c.nummer h o dur) with
        | none => none
        | some (stand', r) =>
          some ({ z with stand := stand', rechte := z.rechte.widerrufen o },
            [Wirkung.freigabe c (z.rechte.ausgeben o)], [r]) := rfl

theorem vorgang_schritt_zugriff_eq (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (h : SlotHandle) (ev : Ref.Event) (dur : Nat) :
    z.schritt (.zugriff c h ev dur) =
      match z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
      | none => none
      | some o =>
        match z.stand.schritt (.zugriff c.nummer h o ev dur) with
        | none => none
        | some (stand', r) => some ({ z with stand := stand' }, [], [r]) := rfl

theorem vorgang_schritt_austritt_eq (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (art x tiefe dur : Nat) :
    z.schritt (.austritt c art x tiefe dur) =
      match z.vergabe.objekt (art, x, tiefe) with
      | none => none
      | some o =>
        if z.rechte.lebt o then
          some ({ z with rechte := z.rechte.widerrufen o },
            [Wirkung.freigabe c (z.rechte.ausgeben o)],
            [.free c.nummer { loc := o, gen := (z.rechte.ausgeben o).gen, write := true } dur])
        else none := rfl

theorem vorgang_lauf_nil_eq (z : SlotVorgangZustand) : z.VorgangLauf [] = some (z, [], []) := rfl

theorem vorgang_lauf_cons_eq (z : SlotVorgangZustand) (v : SlotVorgang) (rest : List SlotVorgang) :
    z.VorgangLauf (v :: rest) =
      match z.schritt v with
      | none => none
      | some (z', w, r) =>
        match z'.VorgangLauf rest with
        | none => none
        | some (z'', ws, rs) => some (z'', w ++ ws, r ++ rs) := rfl

theorem pruefe_vorgang_nil_eq (z : SlotVorgangZustand) : pruefeSlotVorgang z [] = true := rfl

theorem pruefe_vorgang_cons_eq (z : SlotVorgangZustand) (v : SlotVorgang) (rest : List SlotVorgang) :
    pruefeSlotVorgang z (v :: rest) =
      match z.schritt v with
      | none => false
      | some (z', _, _) => pruefeSlotVorgang z' rest := rfl

/-- The Vorgang check is sound. -/
theorem pruefeSlotVorgang_sound (z : SlotVorgangZustand) (spur : List SlotVorgang) :
    pruefeSlotVorgang z spur = true → SlotVorgangGueltig z spur := by
  induction spur generalizing z with
  | nil => intro _; exact ⟨z, [], [], rfl⟩
  | cons v rest ih =>
    intro h
    cases hsch : z.schritt v with
    | none =>
      simp only [pruefe_vorgang_cons_eq, hsch] at h
      cases h
    | some p =>
      obtain ⟨z', w, r⟩ := p
      have htrue : pruefeSlotVorgang z' rest = true := by
        simp only [pruefe_vorgang_cons_eq, hsch] at h
        exact h
      obtain ⟨z'', ws, rs, hlauf⟩ := ih _ htrue
      exact ⟨z'', w ++ ws, r ++ rs, by simp only [vorgang_lauf_cons_eq, hsch, hlauf]⟩

/-- A stale handle takes no Vorgang step either: the stand layer already refuses it. -/
theorem vorgangSchritt_verweigert (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (h : SlotHandle) (ev : Ref.Event) (dur : Nat) (hstale : ¬ h.gueltigIn z.stand) :
    z.schritt (.free c h dur) = none ∧ z.schritt (.zugriff c h ev dur) = none := by
  cases hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
  | none =>
    have e1 : z.schritt (.free c h dur) = none := by
      simp only [vorgang_schritt_free_eq, hobj]
    have e2 : z.schritt (.zugriff c h ev dur) = none := by
      simp only [vorgang_schritt_zugriff_eq, hobj]
    exact ⟨e1, e2⟩
  | some o =>
    have hfree : z.stand.schritt (.free c.nummer h o dur) = none :=
      slotSchritt_free_verweigert z.stand c.nummer h o dur hstale
    have hzug : z.stand.schritt (.zugriff c.nummer h o ev dur) = none :=
      slotSchritt_zugriff_verweigert z.stand c.nummer h o ev dur hstale
    have e1 : z.schritt (.free c h dur) = none := by
      simp only [vorgang_schritt_free_eq, hobj, hfree]
    have e2 : z.schritt (.zugriff c h ev dur) = none := by
      simp only [vorgang_schritt_zugriff_eq, hobj, hzug]
    exact ⟨e1, e2⟩

/-- Assignment records the key: whatever `belegen` returns, the new map assigns the key
    that object. -/
theorem belegen_gibt (v : ObjektVergabe) (k : Objektschluessel) (v' : ObjektVergabe)
    (o : Nat) (h : v.belegen k = (v', o)) : v'.objekt k = some o := by
  cases hmk : v.objekt k with
  | some o' =>
    simp only [ObjektVergabe.belegen, hmk] at h
    cases h
    exact hmk
  | none =>
    simp only [ObjektVergabe.belegen, hmk] at h
    cases h
    show (if k = k then some v.naechst else v.objekt k) = some v.naechst
    rw [if_pos rfl]

/-- An `alloc` step emits a memory-safe `Ref` step, given the state correspondence the §8.4
    reference component will carry. -/
theorem vorgangAlloc_bildSicher (z : SlotVorgangZustand) (c : Maschine.Kontext) (dur : Nat)
    (s : State) (obj : Nat → Nat)
    (hinv : SlotVorgangInvariante z)
    (hent : z.stand.entspricht s c.nummer obj) (hres : SlotBereichReserviert s obj)
    (hdis : ObjekteDisjunkt obj)
    (hagree : ∀ (v' : ObjektVergabe) (o : Nat),
      z.vergabe.belegen (slotSchluessel z.stand.traeger z.stand.arena.belegt) = (v', o) →
      ∀ slot o', v'.objekt (slotSchluessel z.stand.traeger slot) = some o' → obj slot = o')
    (z' : SlotVorgangZustand) (ws : List Wirkung) (rs : List Step)
    (hsch : z.schritt (.alloc c dur) = some (z', ws, rs)) :
    ∃ r₀, rs = [r₀] ∧ memorySafeAt s r₀ := by
  simp only [vorgang_schritt_alloc_eq] at hsch
  cases hverg : z.vergabe.belegen (slotSchluessel z.stand.traeger z.stand.arena.belegt) with
  | mk v' o =>
    simp only [hverg] at hsch
    cases hst : z.stand.schritt (.alloc c.nummer o dur) with
    | none =>
      simp only [hst] at hsch
      cases hsch
    | some p =>
      obtain ⟨stand', r₀⟩ := p
      simp only [hst] at hsch
      cases hsch
      have hassign : v'.objekt (slotSchluessel z.stand.traeger z.stand.arena.belegt) = some o :=
        belegen_gibt _ _ _ _ hverg
      have hobjFrisch : o = obj z.stand.arena.belegt := (hagree v' o hverg _ _ hassign).symm
      exact ⟨r₀, rfl, slotAlloc_bildSicher z.stand s c.nummer o obj dur hinv.1 hent hres hdis
        hobjFrisch stand' r₀ hst⟩

/-- A `free` step records a release satisfying its `FreigabenGueltig` conjuncts, for
    machine states whose authority and ledger match the Vorgang state. The held release right
    is the ledger duty the future forms establish. -/
theorem vorgangFree_freigabeSicher (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (h : SlotHandle) (dur : Nat)
    (hinv : SlotVorgangInvariante z)
    (vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (hw : Katalog.HwLauf) (t : Nat) (spur : Maschine.SchrittSpur Ort Wert)
    (z' : SlotVorgangZustand) (ws : List Wirkung) (rs : List Step)
    (hsch : z.schritt (.free c h dur) = some (z', ws, rs))
    (o : Nat)
    (hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) = some o)
    (hvor : vor.rechte = z.rechte)
    (hnach : nach.rechte = z'.rechte)
    (hhaelt : vor.buchung.haelt c (z.rechte.ausgeben o) .freigeben)
    (hledger : nach.buchung.wirkungen =
      vor.buchung.wirkungen ++ [Wirkung.freigabe c (z.rechte.ausgeben o)])
    (hbereit : Maschine.KannSchreiten hw t c vor) (hspur : ¬ Absturz spur) :
    FreigabenGueltig vor nach hw t spur [Wirkung.freigabe c (z.rechte.ausgeben o)] := by
  simp only [vorgang_schritt_free_eq, vorgang_schritt_zugriff_eq, vorgang_schritt_alloc_eq, vorgang_schritt_austritt_eq, hobj] at hsch
  cases hst : z.stand.schritt (.free c.nummer h o dur) with
  | none =>
    simp only [hst] at hsch
    cases hsch
  | some p =>
    obtain ⟨stand', r₀⟩ := p
    simp only [hst] at hsch
    cases hsch
    have hg : h.gueltigIn z.stand := by
      by_contra hn
      have hnone := slotSchritt_free_verweigert z.stand c.nummer h o dur hn
      rw [hnone] at hst
      cases hst
    have hgA := (gueltigIn_iff h z.stand).mp hg
    have hlive : z.stand.lebend h.slot = true := hgA.2.1
    obtain ⟨_, _, hlive_inv, _, _⟩ := hinv
    obtain ⟨hG, hhand⟩ := hlive_inv h.slot o hobj hlive
    have hgen : z.hande h.slot = h.generation := by
      have h1 := hgA.2.2
      omega
    have hg_eq : z.rechte.ausgeben o = ⟨o, z.hande h.slot⟩ := by
      simp only [Maschine.Rechte.ausgeben]
      rw [hG.2]
    apply slotFreigabe_erfuellt vor nach c o (z.rechte.ausgeben o) hw t spur _ _ _
    · refine ⟨?_, ?_, hhaelt, ?_, hledger⟩
      · rw [hvor]
      · rw [hvor, hg_eq]
        exact hG
      · rw [hnach, hvor]
    · exact hbereit
    · exact hspur

/-- A machine state matches a Vorgang state on authority. -/
def vorRechte (s : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (z : SlotVorgangZustand) : Prop :=
  s.rechte = z.rechte

/-- **A stale slot use violates both readings (proved).** Through the stale handle, no
    `Speicherzugriff` is booked (the handle's generation no longer matches a live object of
    that generation: the dead case revokes `lebt`, the live case mismatches `gen`), and the
    `Ref` image step is not `memorySafeAt` (the image access fails `Usable`: the cell is
    freed or carries a newer generation). The per-side refusal lemmas
    (`zugriff_nachFrei_verweigert`, `zugriff_nachNeu_verweigert`,
    `slotSchritt_free_verweigert`, `slotSchritt_zugriff_verweigert`) plus the state
    correspondence discharge each leg; the run-level induction that threads the two legs is
    the prover work named in `SlotBildSicherVorgangAussage`. -/
theorem veraltet_verletztBeides (z : SlotVorgangZustand) (hinv : SlotVorgangInvariante z)
    (h : SlotHandle) (hteq : h.traeger = z.stand.traeger)
    (o : Nat) (hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) = some o)
    (hstale : z.stand.lebend h.slot = false ∨
      z.stand.lebend h.slot = true ∧ z.stand.gen h.slot ≠ h.generation + 1)
    (s : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (c : Maschine.Kontext) (l : Gabbro.Core.Speicher.Etikett Ort Wert)
    (a : Adresse) (hvor : vorRechte s z) (haddr : a.griff = ⟨o, h.generation⟩)
    (rs : State) (rc : Ctx) (obj : Nat → Nat) (ev : Ref.Event) (hobjR : obj h.slot = o)
    (hent : z.stand.entspricht rs rc obj) (hres : SlotBereichReserviert rs obj)
    (hdis : ObjekteDisjunkt obj) (hev : ev.loc = o) :
    ¬ Speicherzugriff s c l a ∧ ¬ memorySafeAt rs (.access rc (h.cap o) ev none 0) := by
  refine ⟨?_, ?_⟩
  · intro hzug
    have hG : z.rechte.Gueltig ⟨o, h.generation⟩ := by
      have h1 := hzug.1
      rw [haddr, hvor] at h1
      exact h1
    rcases hstale with hdead | ⟨hlive, hmisgen⟩
    · obtain ⟨_, _, _, hdead_inv, _⟩ := hinv
      obtain ⟨hlebt, _⟩ := hdead_inv h.slot o hobj hdead
      have hcontra : (false : Bool) = true := hlebt.symm.trans hG.1
      cases hcontra
    · obtain ⟨_, _, hlive_inv, _, _⟩ := hinv
      obtain ⟨hG', hhand⟩ := hlive_inv h.slot o hobj hlive
      have e1 : z.rechte.gen o = h.generation := hG.2
      have e2 : z.rechte.gen o = z.hande h.slot := hG'.2
      have hgen : h.generation = z.hande h.slot := e1.symm.trans e2
      have hcontra : z.stand.gen h.slot = h.generation + 1 := by omega
      exact hmisgen hcontra
  · intro href
    have hU : Usable rs rc (h.cap o) := href.1
    obtain ⟨hmem, cellU, hcellU, hliveU, hgenU⟩ := hU
    have hloc : (h.cap o).loc = o := rfl
    rw [hloc] at hcellU
    rw [←hobjR] at hcellU
    rcases hstale with hdead | ⟨hlive_st, hmisgen⟩
    · -- Dead slot: the corresponding cell is freed, but `Usable` needs a live one.
      have hfreed : cellU.state = CellState.freed := hent.2.1 h.slot hdead cellU hcellU
      have hcontra : CellState.live = CellState.freed := hliveU.symm.trans hfreed
      cases hcontra
    · -- Live but stale: the cell's generation matches the handed one, so the
      -- correspondence forces the stand counter one past it — contradicting staleness.
      obtain ⟨cellE, hcellE, hliveE, hgenE⟩ := hent.1 h.slot hlive_st
      have heqcell : cellU = cellE := Option.some.inj (hcellU.symm.trans hcellE)
      rw [heqcell] at hgenU
      have hmapgen : z.stand.gen h.slot = cellE.gen + 1 := by
        have hg3 := hent.2.2 h.slot
        simp only [hcellE] at hg3
        exact hg3
      have hcapgen : h.generation = cellE.gen := hgenU
      have hcontra : z.stand.gen h.slot = h.generation + 1 := by omega
      exact hmisgen hcontra

/-- **The Vorgang image is memory-safe (open).** Every `Ref` step of a disciplined Vorgang
    trace — one `alloc` per fresh object, every `free`/`zugriff` through the handed handle,
    every frame/scope exit through its object — satisfies `memorySafeAt`, with every recorded
    release satisfying its `FreigabenGueltig` conjuncts. Per-step proved above
    (`vorgangAlloc_bildSicher`, `vorgangFree_freigabeSicher`, `slotSchritt_free_verweigert`,
    `slotSchritt_zugriff_verweigert`); the induction also needs correspondence and map
    preservation per step (M7 with the §8.4 reference component).
    Proof sketch: induction over `spur` generalizing `z`/`s`, using the per-step lemmas and
    preservation of `entspricht`/`SlotBereichReserviert`/`VergabeInvariante` by image steps. -/
def SlotBildSicherVorgangAussage : Prop :=
  ∀ (z : SlotVorgangZustand) (spur : List SlotVorgang) (s : State) (rc : Ctx)
    (obj : Nat → Nat),
    SlotVorgangInvariante z → z.stand.entspricht s rc obj → SlotBereichReserviert s obj →
    ObjekteDisjunkt obj →
    ∀ (z' : SlotVorgangZustand) (ws : List Wirkung) (rs : List Step),
      z.VorgangLauf spur = some (z', ws, rs) → MemorySafe s rs

/-- All slot-Vorgang statements under one pinned root for the lead's pin measurement.
    The dual-violation theorem `veraltet_verletztBeides` is proved above; this pins the open
    induction `SlotBildSicherVorgangAussage`. -/
def SlotVorgangAussagen : Prop :=
  SlotBildSicherVorgangAussage

end Gabbro.Core.Ast.Semantik
