/-
  File:      core/Core/Ast/Aggregate/Carrier/SlotObjekte.lean
  Subject:   SLOTS, FRAMES AND SCOPES AS MACHINE OBJECTS (PERFECT-MODEL §8.3 items 1–3, 6, 10,
             §8.4 item 2).

  Every releasable slot, call frame and scope region owns a machine object: the allocator
  hands out fresh objects; `free`, `remove`, per-slot `reset` frees and frame/scope exits
  record `Wirkung.freigabe` and `widerrufen` the object (`SlotFreigabeSchritt`, proved to
  satisfy `FreigabenGueltig`). Slot accesses run through the slot's handle (`slotGriff`,
  bound to the ghost `Slotpfad.generation`); a stale handle authorises nothing. The dynamic
  Vorgang layer (steps, check, bridge to `Ref`) lives in `SlotVorgang`; zero-initialised
  contents and the open legs below close the item list. Without touching `Core/Trusted`
  and without new `Ast` constructors.
-/
module

public import Core.Ast.Aggregate.Carrier.SlotZellen
public import Core.Ast.Aggregate.Carrier.SlotDisziplin
public import Core.Maschine.Griff
public import Core.Maschine.Buchung
public import Core.Maschine.Schritte
public import Core.Maschine.Schritte.StartBasis
public import Core.Sicherheit.Speicher
public import Core.Annahme.Annahme
public import Core.Ast.Semantik.Runtime.Befehl
public import Core.Trusted.Machine
public import Core.Trusted.Properties
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core.Ref
open Gabbro.Core.Sicherheit
open Gabbro.Core.Annahme

variable {L Ort Wert Raum Lok Grund : Type}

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
  match v.objekt k with
  | some o => (v, o)
  | none => ({ naechst := v.naechst + 1, objekt := fun k' => if k' = k then some v.naechst else v.objekt k' }, v.naechst)

/-- Assignment preserves the invariant and records the key. -/
theorem belegen_erhaelt (v : ObjektVergabe) (k : Objektschluessel)
    (hinv : VergabeInvariante v) :
    ∃ (v' : ObjektVergabe) (o : Nat),
      v.belegen k = (v', o) ∧ VergabeInvariante v' ∧ v'.objekt k = some o := by
  cases h : v.objekt k with
  | some o =>
    exact ⟨v, o, by simp only [ObjektVergabe.belegen, h], hinv, h⟩
  | none =>
    refine ⟨_, v.naechst, by simp only [ObjektVergabe.belegen, h]; rfl, ?_, ?_⟩
    · refine ⟨fun k' o' hmem => ?_, fun k₁ k₂ o' h₁ h₂ => ?_⟩
      · have hmem' : (if k' = k then some v.naechst else v.objekt k') = some o' := hmem
        split at hmem'
        · next _heq =>
          cases hmem'
          exact Nat.lt_succ_self _
        · next _ =>
          have hlt := hinv.1 _ _ hmem'
          show o' < v.naechst + 1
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
    (c : Maschine.Kontext) (o : Nat) (g : Maschine.Griff) (hw : Katalog.HwLauf)
    (t : Nat) (spur : Maschine.SchrittSpur Ort Wert)
    (h : SlotFreigabeSchritt vor nach c o g)
    (hbereit : Maschine.KannSchreiten hw t c vor) (hspur : ¬ Absturz spur) :
    FreigabenGueltig vor nach hw t spur [Wirkung.freigabe c g] := by
  obtain ⟨hg, hgueltig, hhaelt, hrevente, hledger⟩ := h
  have hobj : g.objekt = o := by simp only [hg, Maschine.Rechte.ausgeben]
  have hlebt : nach.rechte.lebt o = false := by
    simp only [hrevente, Maschine.Rechte.widerrufen, if_pos rfl, if_true]
  have hgen : vor.rechte.gen o < nach.rechte.gen o := by
    simp only [hrevente, Maschine.Rechte.widerrufen, if_pos rfl, if_true]
    exact Nat.lt_succ_self _
  refine ⟨List.nodup_singleton _, ?_, ?_⟩
  · intro c' g' hmem
    have heq : Wirkung.freigabe c' g' = Wirkung.freigabe c g :=
      List.mem_singleton.mp hmem
    cases heq
    rw [hobj]
    exact ⟨hbereit, hgueltig, hhaelt, hlebt, hgen⟩
  · intro _ o' hlebtVor hlebtNach
    by_cases heq : o' = o
    · rw [heq]
      exact ⟨_, _, List.mem_singleton_self _, hobj⟩
    · have hbleibt : nach.rechte.lebt o' = vor.rechte.lebt o' := by
        simp only [hrevente, Maschine.Rechte.widerrufen, if_neg heq]
      rw [hbleibt, hlebtVor] at hlebtNach
      cases hlebtNach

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

/-- The carrier inventory a program declares: each carrier with its slot count. The future
    elaboration exposes this list; until then it is a parameter that keeps the loader duty
    honest. -/
def slotsOf (traeger : List (Nat × Nat)) : List (Nat × Nat) :=
  traeger.flatMap fun p => (List.range p.2).map fun s => (p.1, s)

/-- A map covers the declared carriers: every slot has its object. -/
def VergabeDecktSlotsAb (traeger : List (Nat × Nat)) (verg : ObjektVergabe) : Prop :=
  ∀ t s, (t, s) ∈ slotsOf traeger → ∃ o, verg.objekt (slotSchluessel t s) = some o

/-- Covering is satisfiable: one carrier with one slot, object `0`. -/
theorem vergageDeckt_erfuellbar :
    ∃ (verg : ObjektVergabe) (traeger : List (Nat × Nat)),
      VergabeInvariante verg ∧ VergabeDecktSlotsAb traeger verg := by
  refine ⟨⟨1, fun k => if k = (0, 0, 0) then some 0 else none⟩, [(0, 1)], ?_, ?_⟩
  · refine ⟨fun k o hmem => ?_, fun k₁ k₂ o h₁ h₂ => ?_⟩
    · have hmem' : (if k = (0, 0, 0) then (some 0 : Option Nat) else none) = some o := hmem
      by_cases heq : k = (0, 0, 0)
      · subst heq
        simp only [if_pos rfl] at hmem'
        cases hmem'
        show (0 : Nat) < 1
        omega
      · rw [if_neg heq] at hmem'
        cases hmem'
    · have h₁' : (if k₁ = (0, 0, 0) then (some 0 : Option Nat) else none) = some o := h₁
      have h₂' : (if k₂ = (0, 0, 0) then (some 0 : Option Nat) else none) = some o := h₂
      by_cases heq1 : k₁ = (0, 0, 0)
      · subst heq1
        by_cases heq2 : k₂ = (0, 0, 0)
        · subst heq2
          rfl
        · rw [if_neg heq2] at h₂'
          cases h₂'
      · rw [if_neg heq1] at h₁'
        cases h₁'
  · intro t s hmem
    have hslots : slotsOf [(0, 1)] = [(0, 0)] := rfl
    rw [hslots] at hmem
    cases List.mem_singleton.mp hmem
    exact ⟨0, rfl⟩

/-- Every object born in the run is assigned by the allocator map. -/
def VergabePasstZuLauf (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl)
    (ρ : Maschine.Lauf Em) (verg : ObjektVergabe) : Prop :=
  ∀ (t : Nat) (vor nach : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit)
    (spur : Maschine.SchrittSpur Zelle Int),
    ρ.zeit.zustand t = some vor → (∃ w, ρ.zeit.spur t = some (w, spur)) →
    ρ.zeit.zustand (t + 1) = some nach →
    ∀ o, vor.rechte.lebt o = false → nach.rechte.lebt o = true →
      ∃ k, verg.objekt k = some o

/-- Born objects are fresh: never live before, and no arrival region of any context. -/
def BornFrisch (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl)
    (ρ : Maschine.Lauf Em) : Prop :=
  ∀ (t : Nat) (vor nach : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit)
    (spur : Maschine.SchrittSpur Zelle Int),
    ρ.zeit.zustand t = some vor → (∃ w, ρ.zeit.spur t = some (w, spur)) →
    ρ.zeit.zustand (t + 1) = some nach →
    ∀ o, vor.rechte.lebt o = false → nach.rechte.lebt o = true →
      (∀ (t' : Nat) (s : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit),
        t' < t → ρ.zeit.zustand t' = some s → s.rechte.lebt o = false) ∧
      (∀ c : Maschine.Kontext, (vor.lokal c).arrivalRegions.length ≤ o)

/-- No handle into an exited object survives: no context holds one in the ledger, and no
    local, temporary or continuation slot borrows its region. Lock words and the event
    location never alias regions (`zelle_arten_verschieden`), so only region cells matter.
    Pointer and address payloads beyond `borrowsRegion` are M5 follow-up work (named in the
    report, not worked around). -/
def KeinHandleEntkommen (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl)
    (ρ : Maschine.Lauf Em) (o : Nat) : Prop :=
  ∀ (t : Nat) (vor nach : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit)
    (spur : Maschine.SchrittSpur Zelle Int),
    ρ.zeit.zustand t = some vor → (∃ w, ρ.zeit.spur t = some (w, spur)) →
    ρ.zeit.zustand (t + 1) = some nach → vor.rechte.lebt o = true → nach.rechte.lebt o = false →
    (∀ (c : Maschine.Kontext) (g : Maschine.Griff) (r : Speicherrecht),
      g.objekt = o → ¬ nach.buchung.haelt c g r) ∧
    (∀ (c : Maschine.Kontext) (slot : Nat) (v : Dynamisch),
      (nach.lokal c).temp slot = some v ∨ (∃ x, x ∈ (nach.lokal c).lokale ∧ x = some v) →
        Dynamisch.borrowsRegion o v = false) ∧
    (∀ (c : Maschine.Kontext) (k : Fortsetzung) (v : Dynamisch),
      k ∈ (nach.lokal c).fortsetzungen → (∃ x, x ∈ k.lokale ∧ x = some v) →
        Dynamisch.borrowsRegion o v = false)

/-- The slot discipline on a run: some allocator map explains every born object, every born
    object is fresh, and no handle outlives the exit of its object. -/
def SlotDisziplinEingehalten (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl)
    (ρ : Maschine.Lauf Em) : Prop :=
  ∃ verg : ObjektVergabe, VergabePasstZuLauf Em ρ verg ∧ BornFrisch Em ρ ∧
    ∀ o : Nat, (∃ (t : Nat) (vor nach : Maschine.Zustand Nat Zelle Int Nat Rahmen PUnit)
      (spur : Maschine.SchrittSpur Zelle Int),
      ρ.zeit.zustand t = some vor ∧ (∃ w, ρ.zeit.spur t = some (w, spur)) ∧
        ρ.zeit.zustand (t + 1) = some nach ∧ vor.rechte.lebt o = true ∧
        nach.rechte.lebt o = false) → KeinHandleEntkommen Em ρ o

/-- **The object leg (open, M6F/M7).** Every accepted program's releasable slots, call
    frames and scope regions run as machine objects: the elaboration maps each to a distinct
    object of its namespace with a covering `umfang`; every release records `freigabe` and
    `widerrufen`; every slot access runs through the slot's handle. Until the carrier
    elaboration and the S10 scope regions exist, the elaboration side is future work; this
    states the shape acceptance must deliver (`SlotDisziplinEingehalten`, defined above). -/
def SlotObjekteAkzeptiertAussage : Prop :=
  ∀ (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl),
    Annahme.Akzeptiert Em →
    ∀ (H : Katalog.Umgebung) (ρ : Maschine.Lauf Em),
      Maschine.Laeufe Em H ρ → SlotDisziplinEingehalten Em ρ

/-- Slot locations start with initial `0`. -/
def SlotNullStart (verg : ObjektVergabe) (anfang : Zelle → Int) : Prop :=
  ∀ (t s off o : Nat), verg.objekt (slotSchluessel t s) = some o →
    anfang (.region o off) = 0

/-- **The loader zero duty (open, M6).** The elaborated unit's initial content at every
    assigned slot object is `0`: fresh slots read as zero through `Initialisierung`
    (`SlotNullWortAussage` in `SlotNull`). The loader that grants slot regions establishes
    this; `vergabeDeckt_erfuellbar` shows the premise is satisfiable. -/
def LaderSetztSlotNullAussage : Prop :=
  ∀ (Em : Maschine.Einheit Nat Zelle Int Nat Rahmen PUnit PUnit PUnit Befehl),
    Annahme.Akzeptiert Em → ∀ (verg : ObjektVergabe) (traeger : List (Nat × Nat)),
      VergabeDecktSlotsAb traeger verg → SlotNullStart verg Em.einrichtung.initial

/-- All slot-object statements under one pinned root for the lead's pin measurement. -/
def SlotObjektAussagen : Prop :=
  SlotObjekteAkzeptiertAussage ∧ LaderSetztSlotNullAussage

end Gabbro.Core.Ast.Semantik
