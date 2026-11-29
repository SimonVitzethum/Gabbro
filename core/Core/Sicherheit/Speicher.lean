module

public import Core.Sicherheit.Einheit

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog
open Gabbro.Core.Speicher (Etikett)

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]

/-- A read-modify-write requires both rights. An address is resolved only through the recorded
    capability, and the allocation table is read before the step can change it. -/
def Speicherzugriff (s : Maschine.Zustand L Ort Wert Raum Lok Grund) (c : Kontext)
    (l : Etikett Ort Wert) (a : Adresse) : Prop :=
  s.rechte.Gueltig a.griff ∧
    (s.buchung.umfang a.griff.objekt)[a.offset]? = some l.ort ∧
    (l.art.liest → s.buchung.haelt c a.griff .lesen) ∧
    (l.art.schreibt → s.buchung.haelt c a.griff .schreiben)

/-- The synthetic RC11 initial write is the initial value of the triggering real access.
    Its location must have that access in the same transition. -/
def ZugriffGebucht (vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (spur : SchrittSpur Ort Wert) : Prop :=
  ∀ (i : Nat) (actor : SpeicherAkteur Ort) (l : Etikett Ort Wert), spur.speicher[i]? = some (actor, l) → l.art ≠ .aussen →
    match actor with
    | .kontext c =>
      ∃ a, nach.buchung.adresse (vor.graph.ev.length + i) = some a ∧ Speicherzugriff vor c l a
    | .initial x =>
      x = l.ort ∧
        ((∃ c access, (.kontext c, access) ∈ spur.speicher ∧ access.art ≠ .aussen ∧ access.ort = x) ∨
         (∃ unit requester owner access, (.iommu unit requester owner, access) ∈ spur.speicher ∧
           access.art ≠ .aussen ∧ access.ort = x))
    | .aussen => False
    | .iommu _unit _requester owner =>
      ∃ a, nach.buchung.adresse (vor.graph.ev.length + i) = some a ∧ Speicherzugriff vor owner l a

omit [DecidableEq L] in
theorem iommu_zugriffGebucht {k hw cut offer read}
    {vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund} {spur}
    (step : IommuSchritt k hw cut offer read vor spur nach) : ZugriffGebucht vor nach spur := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := step
  have emptyTrace : spur.speicher = [] → ZugriffGebucht vor nach spur := by
    intro empty i actor label atIndex _
    simp only [empty, List.getElem?_nil] at atIndex
    cases atIndex
  cases kind : offer.activity with
  | attempt request =>
    simp only [kind] at action
    exact emptyTrace action.2.2.1
  | notify id byte core position priority =>
    simp only [kind] at action
    exact emptyTrace action.2.2.2.1
  | complete id byte =>
    simp only [kind] at action
    cases resolves : bus.resolveCompletion vor id byte with
    | none =>
      simp only [resolves] at action
      exact emptyTrace action.2.1
    | some result =>
      rcases result with ⟨position, pending, location⟩
      simp only [resolves] at action
      obtain ⟨label, chosen, append, installed⟩ := action
      obtain ⟨_, _, _, _, _, ⟨_, exactByte⟩, atGrant⟩ := IoTransport.resolveCompletion_exact resolves
      obtain ⟨_, _, _, _, _, _, _, valid, held⟩ := IoVisible.resolveByte_booked exactByte
      have access : Speicherzugriff vor bus.visible.owner label pending.address ∧ label.art ≠ .aussen := by
        cases op : pending.operation <;> cases read <;> simp only [IoPendingByte.label, op] at chosen
        · cases chosen
        · cases Option.some.inj chosen
          exact ⟨⟨valid, atGrant, fun _ => by simpa only [op, ioSpeicherrecht] using held,
            False.elim⟩, fun diff => nomatch diff⟩
        · cases Option.some.inj chosen
          exact ⟨⟨valid, atGrant, False.elim,
            fun _ => by simpa only [op, ioSpeicherrecht] using held⟩, fun diff => nomatch diff⟩
        · cases chosen
      obtain ⟨between, init, prepare, commit, events⟩ := append.einzeln
      have beforeCommit : between.ev.length = vor.graph.ev.length + init.length := by
        rw [prepare.viele.ev, List.length_append, List.length_map]
      have atCommit : nach.buchung.adresse (vor.graph.ev.length + init.length) =
          some pending.address := by
        rw [← beforeCommit]
        have lastIndex : nach.graph.ev.length - 1 = between.ev.length := by
          rw [Speicher.Zustand.laenge_angehaengt commit.ev, Nat.add_sub_cancel]
        rw [← lastIndex, installed]
        exact Function.update_self _ _ _
      intro i actor observed atIndex data
      rw [events] at atIndex
      cases prepare with
      | ohne source =>
        cases i with
        | zero =>
          simp only [List.nil_append, List.getElem?_cons_zero] at atIndex
          cases atIndex
          exact ⟨pending.address, atCommit, access.1⟩
        | succ i =>
          simp only [List.nil_append, List.getElem?_cons_succ, List.getElem?_nil] at atIndex
          cases atIndex
      | erste internal absent initial =>
        cases i with
        | zero =>
          simp only [List.singleton_append, List.getElem?_cons_zero] at atIndex
          cases atIndex
          refine ⟨rfl, Or.inr ⟨offer.unit, pending.issued.ingress, bus.visible.owner,
            label, ?_, access.2, rfl⟩⟩
          rw [events]
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
        | succ i =>
          cases i with
          | zero =>
            simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at atIndex
            cases atIndex
            exact ⟨pending.address, atCommit, access.1⟩
          | succ i =>
            simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_nil] at atIndex
            cases atIndex

def Wirkung.freigabeObjekt : Wirkung → Option Nat
  | .freigabe _ g => some g.objekt
  | .aussen _ => none

/-- The release ledger detects even a denied, repeated or foreign release whose state update
    would otherwise be invisible. It also accounts for all allocations lost by a program step. -/
def FreigabenGueltig (vor nach : Maschine.Zustand L Ort Wert Raum Lok Grund)
    (hw : HwLauf) (t : Nat) (spur : SchrittSpur Ort Wert) (neu : List Wirkung) : Prop :=
  (neu.filterMap Wirkung.freigabeObjekt).Nodup ∧
    (∀ c g, Wirkung.freigabe c g ∈ neu →
      KannSchreiten hw t c vor ∧
      vor.rechte.Gueltig g ∧ vor.buchung.haelt c g .freigeben ∧
        nach.rechte.lebt g.objekt = false ∧ vor.rechte.gen g.objekt < nach.rechte.gen g.objekt) ∧
    (¬ Absturz spur → ∀ o, vor.rechte.lebt o = true → nach.rechte.lebt o = false →
      ∃ c g, Wirkung.freigabe c g ∈ neu ∧ g.objekt = o)

/-- All concrete memory events and releases are safe, including events before a crash.
    A loaded state begins before the first event and with an empty effects ledger. -/
def Speichersicher (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (_H : Umgebung) (ρ : Lauf E) : Prop :=
  (∀ s, ρ.zeit.zustand 0 = some s → s.graph.ev = [] ∧ s.buchung.wirkungen = []) ∧
    ∀ t vor spur nach, Uebergang E ρ t vor spur nach →
      ZugriffGebucht vor nach spur ∧
        ∃ neu, NeueWirkungen vor nach spur neu ∧
          FreigabenGueltig vor nach ρ.hw t spur neu

end Gabbro.Core.Sicherheit
