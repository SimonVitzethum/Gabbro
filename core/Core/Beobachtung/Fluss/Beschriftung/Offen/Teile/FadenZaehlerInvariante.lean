/-
  File:      core/Core/Beobachtung/Fluss/Beschriftung/Offen/Teile/FadenZaehlerInvariante.lean
  Subject:   THE THREAD-COUNTER INVARIANT ALONG FRAGMENT RUNS. The next thread number is the least
             thread number at or above one that still rests: every started thread stays non-resting, and
             only the machine starts a thread, at the counter, which it then advances. The invariant is
             installed by the loader and preserved by every kind of machine step. Consequently two states
             with equal full status have equal counters: the run-level fact a lifecycle step needs to
             transport a start from one coupled run to the other.
-/
module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellVergleich
public import Core.Ast.Semantik.Runtime.Faden.Beweise.Komponierbar

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Zustand Plan)

/-- Every thread at or above one below the counter is non-resting, and every non-resting thread is below
    the counter: the counter is determined by the status function. -/
def FadenZaehlerGut (s : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  1 ≤ s.naechsterFaden ∧
    (∀ n, 1 ≤ n → n < s.naechsterFaden → s.status (.faden n) ≠ .ruht) ∧
    ∀ n, 1 ≤ n → s.status (.faden n) ≠ .ruht → n < s.naechsterFaden

/-- Equal full status determines the counter when both states satisfy the invariant. -/
theorem fadenZaehler_gut_gleich (g₁ : FadenZaehlerGut s₁) (g₂ : FadenZaehlerGut s₂)
    (statusEq : s₁.status = s₂.status) : s₁.naechsterFaden = s₂.naechsterFaden := by
  by_cases hlt : s₁.naechsterFaden < s₂.naechsterFaden
  · have resting : s₁.status (.faden s₁.naechsterFaden) = .ruht := by
      by_contra hnicht
      have hbad := g₁.2.2 s₁.naechsterFaden g₁.1 hnicht
      omega
    have wach : s₂.status (.faden s₁.naechsterFaden) ≠ .ruht :=
      g₂.2.1 s₁.naechsterFaden g₁.1 hlt
    rw [statusEq] at resting
    exact (wach resting).elim
  · by_cases hgt : s₂.naechsterFaden < s₁.naechsterFaden
    · have resting : s₂.status (.faden s₂.naechsterFaden) = .ruht := by
        by_contra hnicht
        have hbad := g₂.2.2 s₂.naechsterFaden g₂.1 hnicht
        omega
      have wach : s₁.status (.faden s₂.naechsterFaden) ≠ .ruht :=
        g₁.2.1 s₂.naechsterFaden g₂.1 hgt
      rw [statusEq] at wach
      exact (wach resting).elim
    · omega

/-- A form step preserves whether a thread rests. Only the acting context's status can change, and it
    runs before the step, so its new outcome is non-resting as well. -/
private theorem befStatus_ruhtGleich (b : Befehl) {c : Kontext} {s u : Zustand}
    {w : PUnit} {plans : List Plan} (laufend : s.status c = .laeuft)
    (step : Befehl.ideal b c s w plans u) :
    ∀ n, (u.status (.faden n) = .ruht) ↔ (s.status (.faden n) = .ruht) := by
  intro n
  obtain ⟨k, o, tr⟩ := b.form
  change Ast.Semantik.Schrittform.ideal ⟨k, o, tr⟩ c s w plans u at step
  cases k with
  | lokale | ruf | maskiere | prioritaet | sendeUnterbrechung | leiteLeitung =>
      rcases step with ⟨_, rfl⟩
      simp only [Ast.Semantik.Schrittform.nach]
  | verbrauche =>
      rcases step with ⟨_, rfl⟩
      unfold Ast.Semantik.Schrittform.verbraucheNach
      dsimp only
      cases h : s.naechsteAntwort c with
      | none => simp only [Ast.Semantik.Schrittform.nach]
      | some a =>
        by_cases hg : AntwortEreignis.gueltigBeiCommit (s.lokal c).platform a
        · cases htr : Antwort.uebersetzt a.question a.reply with
          | none =>
              by_cases hd : Kontext.faden n = c
              · subst hd
                rw [Function.update_self]
                constructor
                · intro h
                  cases h
                · intro h
                  rw [laufend] at h
                  cases h
              · simp only [Zustand.verbrauche, Function.update_of_ne hd]
          | some _ => simp only [Zustand.verbrauche]
        · simp only [hg, ↓reduceIte, Ast.Semantik.Schrittform.nach]
  | lesen _ | schreiben _ | rmw _ | zaun _ | sperre _ | frage =>
      rcases step with h | h
      · rcases h with ⟨_, _, rfl⟩
        simp only [Ast.Semantik.Schrittform.verweigert]
      · rcases h with ⟨_, _, _, _, rfl⟩
        simp only [Ast.Semantik.Schrittform.zugriffNach, Ast.Semantik.Schrittform.nach]
  | starte | verbinde | wechsle =>
      rcases step with h | h
      · rcases h with ⟨_, _, rfl⟩
        simp only [Ast.Semantik.Schrittform.verweigert]
      · rcases h with ⟨_, _, rfl⟩
        simp only [Ast.Semantik.Schrittform.faedenNach]
  | beende =>
      rcases step with h | h
      · rcases h with ⟨_, _, rfl⟩
        simp only [Ast.Semantik.Schrittform.verweigert]
      · rcases h with ⟨_, _, rfl⟩
        unfold Ast.Semantik.Schrittform.faedenNach
        dsimp only
        by_cases hd : Kontext.faden n = c
        · subst hd
          rw [Function.update_self]
          constructor <;> intro h <;> cases h
        · simp only [Function.update_of_ne hd]

/-- A protocol action turns a resting thread non-resting only when it starts the thread at the counter. -/
private theorem fuehrtAus_status_nichtRuht [DecidableEq L] {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u v : Zustand L Ort Wert Raum Lok Grund}
    {a : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis}
    (h : FuehrtAus e t c s u a sperren ereignisse v) :
    ∀ n, v.status (.faden n) ≠ .ruht →
      u.status (.faden n) ≠ .ruht ∨ (a = .starte ∧ n = u.naechsterFaden) := by
  intro n hn
  cases h with
  | starte ruht =>
      by_cases hnd : n = u.naechsterFaden
      · exact Or.inr ⟨rfl, hnd⟩
      · left
        have hcon : Kontext.faden n ≠ .faden u.naechsterFaden := by
          intro hc
          exact hnd (Kontext.faden.inj hc)
        simpa only [Function.update_of_ne hcon] using hn
  | _ => exact Or.inl hn

/-- Every action but a start leaves status and counter exactly as the form produced them. -/
private theorem fuehrtAus_status_erhaelt [DecidableEq L] {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u v : Zustand L Ort Wert Raum Lok Grund}
    {a : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis}
    (h : FuehrtAus e t c s u a sperren ereignisse v) (hnicht : a ≠ .starte) :
    v.status = u.status ∧ v.naechsterFaden = u.naechsterFaden := by
  cases h with
  | starte _ => exact (hnicht rfl).elim
  | _ => exact ⟨rfl, rfl⟩

/-- The loader installs the counter invariant: only the entry thread runs and the counter is one. -/
theorem fadenZaehler_gut_start (p : Fragment) (platform : Plattform) (start : AussenStart) :
    FadenZaehlerGut (I.startzustand (p.einheit platform) start).2 := by
  unfold FadenZaehlerGut
  simp only [I.startzustand, Fragment.einheit, Zustand.start, Ast.Semantik.startdaten]
  refine ⟨rfl, ?_, ?_⟩
  · intro n hn hlt
    omega
  · intro n hn hnicht
    simp only [Ast.Semantik.eintritt] at hnicht
    split at hnicht
    · rename_i heq
      have hne : Kontext.faden n ≠ .faden 0 := by
        intro hh
        exact Nat.one_ne_zero (Kontext.faden.inj hh)
      exact (hne heq).elim
    · cases hnicht

/-- Every machine step of a fragment run preserves the counter invariant. -/
theorem fadenZaehler_gut_schritt (p : Fragment) (platform : Plattform)
    {run : HwLauf} {t : Nat} {s s' : Zustand Nat Ast.Semantik.Zelle Int Nat Ast.Semantik.Rahmen PUnit}
    {spur : SchrittWahl PUnit × SchrittSpur Ast.Semantik.Zelle Int}
    (gut : FadenZaehlerGut s)
    (step : ImplSchritt (p.einheit platform).einrichtung (p.einheit platform).system
      (p.einheit platform).katalog run t s spur s') :
    FadenZaehlerGut s' := by
  cases step with
  | kontext keinAbsturz bereit regel aus =>
      obtain ⟨f, kopf, impl⟩ := regel
      obtain ⟨k, geleg, kern, stat⟩ := bereit
      obtain ⟨rahmen, liest, sperren, v, aktion, folge, next⟩ := aus
      have gleich := befStatus_ruhtGleich f stat impl
      have gutU : FadenZaehlerGut u := by
        refine ⟨rahmen.naechsterFaden ▸ gut.1, ?_, ?_⟩
        · intro n hn hlt
          intro hu
          exact hlt ((gleich n).mp hu)
        · intro n hn hnicht
          intro hs
          exact hnicht ((gleich n).mpr hs)
      rw [next]
      cases aktion with
      | starte ruht =>
          obtain ⟨_, _, zaehler, _, _, _⟩ := FuehrtAus.starte_genau (FuehrtAus.starte ruht)
          refine ⟨by omega, ?_, ?_⟩
          · intro n hn hlt
            rcases fuehrtAus_status_nichtRuht (FuehrtAus.starte ruht) n hlt with hu | ⟨_, hnd⟩
            · exact gutU.2.1 n hn hu
            · subst hnd
              rw [Function.update_self]
              intro hruht
              cases hruht
          · intro n hn hlt
            by_cases hnd : n = u.naechsterFaden
            · subst hnd
              rw [Function.update_self]
              intro hruht
              cases hruht
            · have hnv : v.status (.faden n) = u.status (.faden n) := by
                rw [Function.update_of_ne (by intro hc; exact hnd (Kontext.faden.inj hc))]
              have hnu : u.status (.faden n) ≠ .ruht := by
                rw [← hnv]
                exact hlt
              have hun : n < u.naechsterFaden := gutU.2.2 n hn hnu
              omega
      | intern | verbinde _ | beende | wechsle _ _ | maskiere _ _ | prioritaet _ | sende _ _ _
      | leite _ _ _ | warte _ | sperre _ _ | frage _ | verbrauche _ | rueckkehr
      | ruecknahmeAbschliessen _ =>
          obtain ⟨stEq, counterEq⟩ := fuehrtAus_status_erhaelt (by assumption) rfl
          refine ⟨counterEq ▸ gutU.1, ?_, ?_⟩
          · intro n hn hlt
            rw [stEq]
            exact gutU.2.1 n hn hlt
          · intro n hn hlt
            rw [stEq] at hlt
            exact gutU.2.2 n hn hlt
  | antwort _ h =>
      obtain ⟨_, _, _, next⟩ := h
      rw [next]
      exact gut
  | interrupt _ h =>
      obtain ⟨k, irq, c, nmi, offer, pending, nimmt, ruht, spurEq, folge, next⟩ := h
      rw [next]
      refine ⟨rfl, ?_, ?_⟩
      · intro n hn hlt
        have hne : Kontext.faden n ≠ c := by
          intro hc
          cases nimmt <;> cases hc
        simpa only [Zustellzustand, Zustandseintritt, Function.update_of_ne hne] using gut.2.1 n hn hlt
      · intro n hn hlt
        have hne : Kontext.faden n ≠ c := by
          intro hc
          cases nimmt <;> cases hc
        simpa only [Zustellzustand, Zustandseintritt, Function.update_of_ne hne] using gut.2.2 n hn hlt
  | absturz h =>
      have counter : s'.naechsterFaden = 1 := by
        rw [h.genau.2]
        dsimp only [Zustand.wiederanlauf, Zustand.start]
      have statusN : s'.status = fun c => if c = Ast.Semantik.eintritt then .laeuft else .ruht := by
        rw [h.genau.2]
        dsimp only [Zustand.wiederanlauf, Zustand.start]
      rw [counter, statusN, Ast.Semantik.eintritt]
      refine ⟨rfl, ?_, ?_⟩
      · intro n hn hlt
        omega
      · intro n hn hnicht
        simp only at hnicht
        split at hnicht
        · rename_i heq
          have hne : Kontext.faden n ≠ .faden 0 := by
            intro hh
            exact Nat.one_ne_zero (Kontext.faden.inj hh)
          exact (hne heq).elim
        · cases hnicht

/-- The invariant holds at every cut of an admitted fragment run. -/
theorem fadenZaehler_gut_lauf (p : Fragment) (platform : Plattform) {h : Umgebung}
    {ρ : Lauf (p.einheit platform)} (lauf : Laeufe (p.einheit platform) h ρ) :
    ∀ t, ρ.zeit.zustand t = some s → FadenZaehlerGut s := by
  intro t
  induction t with
  | zero =>
      intro eq
      have gl : (p.einheit platform).laden ρ.start (h.lade (p.einheit platform).bild) = some s := by
        rw [← lauf.anfang]
        exact eq
      have loaded := (Fragment.laden_start p platform .leer gl).1
      rw [loaded]
      exact fadenZaehler_gut_start p platform ρ.start
  | succ t ih =>
      intro eq
      cases hbefore : ρ.zeit.zustand t with
      | none =>
          have takt := ρ.zeit.takt t
          rw [hbefore] at takt
          cases takt with
          | wartet label gleich pause =>
              rw [gleich, hbefore] at eq
              cases eq
          | schritt label step => cases step
      | some s0 =>
          cases hafter : ρ.zeit.zustand (t + 1) with
          | none =>
              have takt := ρ.zeit.takt t
              rw [hbefore, hafter] at takt
              cases takt with
              | wartet label gleich pause => cases gleich
              | schritt label step => cases step
          | some s1 =>
              rw [hafter] at eq
              obtain rfl := Option.some.inj eq
              have gut0 := ih hbefore
              have takt := ρ.zeit.takt t
              rw [hbefore, hafter] at takt
              cases takt with
              | wartet label gleich pause =>
                  cases gleich
                  exact gut0
              | schritt label step =>
                  cases step with
                  | schritt impl =>
                      exact fadenZaehler_gut_schritt p platform gut0 impl

end Gabbro.Core.Beobachtung
