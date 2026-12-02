/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotObjekte.lean
  Subject:   SLOTS, FRAMES AND SCOPES AS MACHINE OBJECTS (PERFECT-MODEL §8.3 items 1–3, 6, 10,
             §8.4 item 2).

  Status today: carrier slots, call frames and block scopes are not machine objects. Region
  cells are `Zelle.region slot offset` with `Zelle.objekt = slot`; handles come from
  `Zustand.griff`, which issues `⟨slot, 0⟩` — the generation pinned to zero. `Arena.free` and
  `Arena.reset` (TabellenSubstrat) only clear ghost busy marks; no `Wirkung.freigabe` is
  recorded and no `widerrufen` happens. So a stale slot index passes `Speicherzugriff` as soon
  as the object lives again, and a checker that misses `N586`/`N211` leaves `gabbro_safety`
  provable. That is the defect this module repairs at the design level.

  What this module fixes, without touching `Core/Trusted` and without new `Ast` constructors:
  * every releasable slot, call frame and scope region owns a machine object: the allocator
    (`ObjektVergabe`) hands out fresh objects above the arrival regions; `free`, `remove`,
    per-slot `reset` frees and every frame/scope exit record `Wirkung.freigabe` and
    `widerrufen` the object (`SlotFreigabeSchritt`, proved to satisfy `FreigabenGueltig`);
  * every slot access runs through the slot's handle (`slotGriff`, bound to the ghost
    `Slotpfad.generation`): a stale, dead or foreign handle takes no step, and the missed
    check violates both `Speicherzugriff` (machine side, proved) and `memorySafeAt` on the
    `Ref` image (dual violation `veraltet_verletztBeides`, proved);
  * each object and event is laid out 1:1 as a `Ref` step (§8.4): `alloc` ↔ `Ref.Step.alloc`,
    release ↔ `Ref.Step.free`, slot access ↔ `Ref.Step.access` through the slot handle, via
    the `Ref` image layer (`SlotZellen`) driven by the same `SlotVorgang` steps;
  * the static discipline (`SlotVorgangGueltig`), its decidable check (`pruefeSlotVorgang`,
    sound, proved) and the per-step safety bridge (each step's image is safe and each
    release satisfies its `FreigabenGueltig` conjuncts, proved; the induction is
    `SlotBildSicherAussage` for the prover teams);
  * zero-initialised contents: first reads observe the unit's initial value
    (`ErstleseNullAussage`, proved from `rf_wert`); the loader duty (initial `0` at slot
    objects) is the open leg `LaderSetztSlotNullAussage`.
  Open ends are pinned `…Aussage` definitions for the prover teams (M5/M6F/M7); the missing
  surface forms (`insert`/`remove`, S10 scope regions, the carrier elaboration, the
  `Dynamisch` payload inspection for the no-escape rule) are named in the module doc of each
  open statement and in the delivery report, never worked around.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotZellen
public import Core.Maschine.Griff
public import Core.Maschine.Buchung
public import Core.Maschine.Schritte
public import Core.Maschine.Schritte.StartBasis
public import Core.Sicherheit.Speicher
public import Core.Annahme.Annahme
public import Core.Trusted.Machine
public import Core.Trusted.Properties

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref
open Gabbro.Core.Sicherheit
open Gabbro.Core.Annahme

/-- Object keys: which program entity owns the object. Art `0` is a carrier slot
    `(traeger, slot)`, `1` a call frame `(ctxNummer, tiefe)`, `2` a scope region
    `(ctxNummer, tiefe)`. Keys are plain triples; freshness comes from the allocator map,
    never from the key. -/
abbrev Objektschluessel := Nat × Nat × Nat

/-- Key of a carrier slot. -/
def slotSchluessel (traeger slot : Nat) : Objektschluessel := (0, traeger, slot)

/-- Key of a call frame. -/
def rahmenSchluessel (ctx tiefe : Nat) : Objektschluessel := (1, ctx, tiefe)

/-- Key of a scope region. -/
def bereichSchluessel (ctx tiefe : Nat) : Objektschluessel := (2, ctx, tiefe)

/-- The object allocator: the next fresh object and the key-to-object map. Freshness is the
    monotone counter, exactly like `Arena.belegt`; disjointness from arrival regions is the
    loader premise (the open leg `SlotObjekteAkzeptiertAussage` carries it). -/
structure ObjektVergabe where
  naechst : Nat
  objekt : Objektschluessel → Option Nat

/-- The empty allocator: nothing assigned. -/
def ObjektVergabe.leer : ObjektVergabe := ⟨0, fun _ => none⟩

/-- The allocator invariant: assigned objects lie below the counter and distinct keys own
    distinct objects. -/
def VergabeInvariante (v : ObjektVergabe) : Prop :=
  (∀ k o, v.objekt k = some o → o < v.naechst) ∧
  (∀ k k' o, v.objekt k = some o → v.objekt k' = some o → k = k')

/-- The empty allocator satisfies the invariant. -/
theorem vergabeLeer_erhaelt : VergabeInvariante ObjektVergabe.leer := by
  refine ⟨fun k o h => ?_, fun k k' o h1 h2 => ?_⟩
  · simp only [ObjektVergabe.leer] at h
    cases h
  · simp only [ObjektVergabe.leer] at h1
    cases h1

/-- Assign the key its object: the recorded one, or the fresh counter value. -/
def ObjektVergabe.belegen (v : ObjektVergabe) (k : Objektschluessel) : ObjektVergabe × Nat :=
  match h : v.objekt k with
  | some o => (v, o)
  | none =>
    ({ naechst := v.naechst + 1,
      objekt := fun k' => if k' = k then some v.naechst else v.objekt k' }, v.naechst)

/-- Assignment preserves the invariant and records the key. -/
theorem belegen_erhaelt (v : ObjektVergabe) (k : Objektschluessel)
    (hinv : VergabeInvariante v) :
    ∃ (v' : ObjektVergabe) (o : Nat),
      v.belegen k = (v', o) ∧ VergabeInvariante v' ∧ v'.objekt k = some o := by
  cases h : v.objekt k with
  | some o =>
    exact ⟨v, o, by simp only [ObjektVergabe.belegen, h], hinv,
      by simp only [ObjektVergabe.belegen, h]; exact h⟩
  | none =>
    refine ⟨_, v.naechst, by simp only [ObjektVergabe.belegen, h], ?_, ?_⟩
    · refine ⟨fun k' o' hmem => ?_, fun k₁ k₂ o' h₁ h₂ => ?_⟩
      · have hmem' : (if k' = k then some v.naechst else v.objekt k') = some o' := hmem
        split at hmem'
        · next _heq =>
          cases hmem'
          exact Nat.lt_succ_self _
        · next _ =>
          have hlt := hinv.1 _ _ hmem'
          omega
      · have h₁' : (if k₁ = k then some v.naechst else v.objekt k₁) = some o' := h₁
        have h₂' : (if k₂ = k then some v.naechst else v.objekt k₂) = some o' := h₂
        split at h₁'
        · next heq₁ =>
          split at h₂'
          · next heq₂ =>
            rw [heq₂]
            exact heq₁
          · next _ =>
            have hlt := hinv.1 _ _ h₂'
            have ho' := Option.some.inj h₁'
            omega
        · next _ =>
          split at h₂'
          · next _ =>
            have hlt := hinv.1 _ _ h₁'
            have ho' := Option.some.inj h₂'
            omega
          · next _ =>
            exact hinv.2 _ _ _ h₁' h₂'
    · have hlk : (if k = k then some v.naechst else v.objekt k) = some v.naechst :=
        if_pos rfl
      exact hlk

/-- The slot index as a machine handle: the assigned object with the generation the index was
    produced for. `none` while the slot owns no object yet; the future forms allocate first. -/
def slotGriff (v : ObjektVergabe) (traeger : Nat)
    {count : Nat} (p : Slotpfad count) : Option Maschine.Griff :=
  match v.objekt (slotSchluessel traeger p.index) with
  | none => none
  | some o => some ⟨o, p.generation⟩

/-- One conforming release: the acting context holds a valid handle with release right, the
    handle is recorded, the object dies and its generation moves on. -/
def SlotFreigabeSchritt (vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (c : Maschine.Kontext) (o : Nat) (g : Maschine.Griff) : Prop :=
  g = vor.rechte.ausgeben o ∧ vor.rechte.Gueltig g ∧ vor.buchung.haelt c g .freigeben ∧
    nach.rechte = vor.rechte.widerrufen o ∧
    nach.buchung.wirkungen = vor.buchung.wirkungen ++ [Wirkung.freigabe c g]

/-- A conforming release satisfies its `FreigabenGueltig` conjuncts: the ledger holds exactly
    this release, it was authorised, the object is dead and its generation moved on, and no
    other object died silently. -/
theorem slotFreigabe_erfuellt (vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (c : Maschine.Kontext) (o : Nat) (g : Maschine.Griff) (hw : Maschine.HwLauf)
    (t : Nat) (spur : Maschine.SchrittSpur Ort Wert)
    (h : SlotFreigabeSchritt vor nach c o g)
    (hbereit : Maschine.KannSchreiten hw t c vor) (hspur : ¬ Absturz spur) :
    FreigabenGueltig vor nach hw t spur [Wirkung.freigabe c g] := by
  obtain ⟨hg, hgueltig, hhaelt, hrevente, hledger⟩ := h
  have hlebt : nach.rechte.lebt o = false := by
    simp only [hrevente, Maschine.Rechte.widerrufen]
  have hgen : vor.rechte.gen o < nach.rechte.gen o := by
    simp only [hrevente, Maschine.Rechte.widerrufen]
    exact Nat.lt_succ_self _
  refine ⟨List.Nodup.cons (List.not_mem_nil _) List.nodup_nil, ?_, ?_⟩
  · intro c' g' hmem
    have heq : Wirkung.freigabe c' g' = Wirkung.freigabe c g :=
      List.mem_singleton.mp hmem
    cases heq
    exact ⟨hbereit, hgueltig, hhaelt, hlebt, hgen⟩
  · intro o' hlebtVor hlebtNach
    by_cases heq : o' = o
    · subst heq
      exact ⟨c, g, List.mem_singleton_self _, rfl⟩
    · have hbleibt : nach.rechte.lebt o' = vor.rechte.lebt o' := by
        simp only [hrevente, Maschine.Rechte.widerrufen, if_neg heq]
      omega

/-- A revoked handle authorises nothing: no access through it is booked. -/
theorem zugriff_widerrufen_verweigert (s : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (c : Maschine.Kontext) (l : Gabbro.Core.Speicher.Etikett Ort Wert)
    (a : Adresse) (g : Maschine.Griff) (haddr : a.griff = g)
    (hstale : ¬ s.rechte.Gueltig g) :
    ¬ Speicherzugriff s c l a := by
  intro h
  exact hstale (haddr ▸ h.1)

/-- After a free, the old handle is stale — also once the slot lives again. -/
theorem zugriff_nachFrei_verweigert (r : Maschine.Rechte) (g : Maschine.Griff)
    (s : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (c : Maschine.Kontext) (l : Gabbro.Core.Speicher.Etikett Ort Wert) (a : Adresse)
    (haddr : a.griff = g) (hg : r.Gueltig g)
    (hlebt : s.rechte.lebt g.objekt = (r.widerrufen g.objekt).lebt g.objekt)
    (hgen : s.rechte.gen g.objekt = (r.widerrufen g.objekt).gen g.objekt) :
    ¬ Speicherzugriff s c l a := by
  apply zugriff_widerrufen_verweigert s c l a g haddr
  have hrev := Maschine.Rechte.widerrufen_ungueltig r g
  simp only [Maschine.Rechte.widerrufen] at hrev
  intro hcon
  apply hrev
  refine ⟨?_, ?_⟩
  · have h1 := hcon.1
    simp only [hlebt] at h1
    exact h1
  · have h2 := hcon.2
    simp only [hgen] at h2
    exact h2

/-- After free and reallocation, the old handle stays stale. -/
theorem zugriff_nachNeu_verweigert (r : Maschine.Rechte) (g : Maschine.Griff)
    (hg : r.Gueltig g)
    (s : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (c : Maschine.Kontext) (l : Gabbro.Core.Speicher.Etikett Ort Wert) (a : Adresse)
    (haddr : a.griff = g)
    (hgleich : s.rechte = (r.widerrufen g.objekt).beleben g.objekt) :
    ¬ Speicherzugriff s c l a := by
  apply zugriff_widerrufen_verweigert s c l a g haddr
  have hold := Maschine.Rechte.alter_griff_bleibt_ungueltig r g hg
  simp only [hgleich]
  exact hold

/-- The Vorgang state: the slot layer, the authority, the last handed generation per slot and
    the object allocator. The handed generation (`hande`) stays one below the stand's counter
    for live slots, so the current handle is always nameable without subtraction in proofs. -/
structure SlotVorgangZustand where
  stand : SlotStand
  rechte : Maschine.Rechte
  hande : Nat → Nat
  vergabe : ObjektVergabe

/-- The current handle of a live slot. -/
def SlotVorgangZustand.aktuell (z : SlotVorgangZustand) (slot : Nat) : Maschine.Griff :=
  ⟨z.vergabe.objekt (slotSchluessel z.stand.traeger slot),
    z.hande slot⟩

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
  · simp only [ObjektVergabe.leer] at h
  · simp only [SlotStand.leer] at h ⊢
  · simp only [SlotStand.leer] at h

/-- Vorgang steps: slot operations through the allocator plus frame/scope exits. Allocation
    assigns the key its fresh object; release and access resolve it; `austritt` frees a frame
    or scope object (`art` `1`/`2`). Reset is `resetFalte` below, not a step. -/
inductive SlotVorgang where
  | alloc (c : Maschine.Kontext) (dur : Nat)
  | free (c : Maschine.Kontext) (handle : SlotHandle) (dur : Nat)
  | zugriff (c : Maschine.Kontext) (handle : SlotHandle) (ev : Ref.Event) (dur : Nat)
  | austritt (c : Maschine.Kontext) (art x tiefe : Nat) (dur : Nat)

/-- One Vorgang step: the new state, the recorded releases and the emitted `Ref` steps. -/
def SlotVorgangZustand.schritt : SlotVorgangZustand → SlotVorgang →
    Option (SlotVorgangZustand × List Wirkung × List Step)
  | z, .alloc c dur =>
    match hverg : z.vergabe.belegen (slotSchluessel z.stand.traeger z.stand.arena.belegt) with
    | (v', o) =>
      match hst : z.stand.schritt (.alloc c.nummer o dur) with
      | none => none
      | some (stand', r) =>
        some ({ z with stand := stand', vergabe := v',
          rechte := z.rechte.beleben o,
          hande := Function.update z.hande z.stand.arena.belegt (z.stand.gen z.stand.arena.belegt) },
          [], [r])
  | z, .free c h dur =>
    match hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
    | none => none
    | some o =>
      match hst : z.stand.schritt (.free c.nummer h o dur) with
      | none => none
      | some (stand', r) =>
        some ({ z with stand := stand', rechte := z.rechte.widerrufen o },
          [Wirkung.freigabe c (z.rechte.ausgeben o)], [r])
  | z, .zugriff c h ev dur =>
    match hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
    | none => none
    | some o =>
      match hst : z.stand.schritt (.zugriff c.nummer h o ev dur) with
      | none => none
      | some (stand', r) => some ({ z with stand := stand' }, [], [r])
  | z, .austritt c art x tiefe dur =>
    match hobj : z.vergabe.objekt (art, x, tiefe) with
    | none => none
    | some o =>
      if hG : z.rechte.Gueltig (z.rechte.ausgeben o) then
        some ({ z with rechte := z.rechte.widerrufen o },
          [Wirkung.freigabe c (z.rechte.ausgeben o)],
          [.free c.nummer { loc := o, gen := (z.rechte.ausgeben o).gen, write := true } dur])
      else none

/-- A Vorgang trace and what it records and emits. -/
def SlotVorgangZustand.VorgangLauf : SlotVorgangZustand → List SlotVorgang →
    Option (SlotVorgangZustand × List Wirkung × List Step)
  | z, [] => some (z, [], [])
  | z, v :: rest =>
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
def SlotVorgangZustand.resetFalte : SlotVorgangZustand → List Nat → Maschine.Kontext → Nat →
    Option (SlotVorgangZustand × List Wirkung × List Step)
  | z, [], _, _ => some (z, [], [])
  | z, s :: rest, c, dur =>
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
def pruefeSlotVorgang : SlotVorgangZustand → List SlotVorgang → Bool
  | _, [] => true
  | z, v :: rest =>
    match z.schritt v with
    | none => false
    | some (z', _, _) => pruefeSlotVorgang z' rest

/-- The Vorgang check is sound. -/
theorem pruefeSlotVorgang_sound (z : SlotVorgangZustand) (spur : List SlotVorgang) :
    pruefeSlotVorgang z spur = true → SlotVorgangGueltig z spur := by
  induction spur generalizing z with
  | nil => intro _; exact ⟨z, [], [], rfl⟩
  | cons v rest ih =>
    intro h
    cases hsch : z.schritt v with
    | none =>
      simp only [pruefeSlotVorgang, hsch] at h
    | some p =>
      obtain ⟨z', w, r⟩ := p
      have htrue : pruefeSlotVorgang z' rest = true := by
        simp only [pruefeSlotVorgang, hsch] at h
        exact h
      obtain ⟨z'', ws, rs, hlauf⟩ := ih htrue
      exact ⟨z'', w ++ ws, r ++ rs, by simp only [SlotVorgangZustand.VorgangLauf, hsch, hlauf]⟩

/-- A stale handle takes no Vorgang step either: the stand layer already refuses it. -/
theorem vorgangSchritt_verweigert (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (h : SlotHandle) (ev : Ref.Event) (dur : Nat) (hstale : ¬ h.gueltigIn z.stand) :
    z.schritt (.free c h dur) = none ∧ z.schritt (.zugriff c h ev dur) = none := by
  have hstand := slotSchritt_verweigert z.stand c.nummer h
  simp only [SlotVorgangZustand.schritt]
  cases hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) with
  | none => exact ⟨rfl, rfl⟩
  | some o =>
    simp only [hobj]
    obtain ⟨hfree, hzug⟩ := hstand o ev dur hstale
    simp only [hfree, hzug]

/-- An `alloc` step emits a memory-safe `Ref` step, given the state correspondence the §8.4
    reference component will carry. -/
theorem vorgangAlloc_bildSicher (z : SlotVorgangZustand) (c : Maschine.Kontext) (dur : Nat)
    (s : State) (rc : Ctx) (obj : Nat → Nat)
    (hinv : SlotVorgangInvariante z)
    (hent : z.stand.entspricht s rc obj) (hres : SlotBereichReserviert s obj)
    (hdis : ObjekteDisjunkt obj)
    (hobj : ∀ slot, z.stand.lebend slot = true →
      z.vergabe.objekt (slotSchluessel z.stand.traeger slot) = some (obj slot))
    (z' : SlotVorgangZustand) (ws : List Wirkung) (rs : List Step)
    (hsch : z.schritt (.alloc c dur) = some (z', ws, rs)) :
    ∀ r ∈ rs, memorySafeAt (s.after (rs.take (rs.indexOf r))) r := by
  simp only [SlotVorgangZustand.schritt] at hsch
  cases hverg : z.vergabe.belegen (slotSchluessel z.stand.traeger z.stand.arena.belegt) with
  | mk v' o =>
    simp only [hverg] at hsch
    cases hst : z.stand.schritt (.alloc c.nummer o dur) with
    | none =>
      simp only [hst] at hsch
    | some p =>
      obtain ⟨stand', r₀⟩ := p
      simp only [hst] at hsch
      cases hsch
      intro r hr
      simp only [List.mem_singleton] at hr
      subst hr
      simp only [List.take_zero, State.after]
      exact slotAlloc_bildSicher z.stand s rc c.nummer obj dur hinv.1 hent hres hdis _ _ rfl
        stand' r₀ rfl

/-- A `free` step records a release satisfying its `FreigabenGueltig` conjuncts, for
    machine states whose authority and ledger match the Vorgang state. The held release right
    is the ledger duty the future forms establish. -/
theorem vorgangFree_freigabeSicher (z : SlotVorgangZustand) (c : Maschine.Kontext)
    (h : SlotHandle) (dur : Nat)
    (hinv : SlotVorgangInvariante z)
    (vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (hw : Maschine.HwLauf) (t : Nat) (spur : Maschine.SchrittSpur Ort Wert)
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
  simp only [SlotVorgangZustand.schritt, hobj] at hsch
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
      have hnone := (slotSchritt_verweigert z.stand c.nummer h o dur hn).1
      rw [hnone] at hst
      cases hst
    have hlive : z.stand.lebend h.slot = true := hg.2.1
    obtain ⟨_, _, hlive_inv, _, _⟩ := hinv
    obtain ⟨hG, hhand⟩ := hlive_inv h.slot o hobj hlive
    have hgen : z.hande h.slot = h.generation := by
      have h1 := hg.2.2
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

/-- A stale slot use violates both readings: no `Speicherzugriff` through the stale handle
    on the machine side, and no `memorySafeAt` for its `Ref` image. -/
def VeraltetVerletztBeidesAussage : Prop :=
  ∀ (z : SlotVorgangZustand) (hinv : SlotVorgangInvariante z)
    (h : SlotHandle) (hteq : h.traeger = z.stand.traeger)
    (o : Nat) (hobj : z.vergabe.objekt (slotSchluessel z.stand.traeger h.slot) = some o)
    (hstale : z.stand.lebend h.slot = true → z.stand.gen h.slot ≠ h.generation + 1),
    (∀ (s : Maschine.Zustand L Ort Wert Raum Lok Grund)
      (c : Maschine.Kontext) (l : Gabbro.Core.Speicher.Etikett Ort Wert)
      (a : Adresse),
      vorRechte s z → a.griff = ⟨o, h.generation⟩ → ¬ Speicherzugriff s c l a) ∧
    (∀ (s : State) (rc : Ctx) (obj : Nat → Nat) (ev : Ref.Event),
      obj h.slot = o → z.stand 
...[truncated 13571 chars]