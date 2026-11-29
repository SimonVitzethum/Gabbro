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
theorem fadenZaehler_gut_gleich {L Ort Wert Raum Lok Grund : Type}
    {s₁ s₂ : Zustand L Ort Wert Raum Lok Grund}
    (g₁ : FadenZaehlerGut s₁) (g₂ : FadenZaehlerGut s₂)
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

/-- The invariant only reads the counter and the status of threads. -/
private theorem fadenZaehler_gut_congr {L Ort Wert Raum Lok Grund : Type}
    {s t : Zustand L Ort Wert Raum Lok Grund}
    (hcount : s.naechsterFaden = t.naechsterFaden)
    (hstatus : ∀ n, s.status (.faden n) = t.status (.faden n))
    (g : FadenZaehlerGut s) : FadenZaehlerGut t := by
  unfold FadenZaehlerGut at g ⊢
  refine ⟨?_, ?_, ?_⟩
  · omega
  · intro n hn hlt
    rw [← hstatus n]
    exact g.2.1 n hn (by omega)
  · intro n hn hlt
    rw [← hstatus n] at hlt
    have hsmall := g.2.2 n hn hlt
    omega

/-- A form step preserves whether a thread rests. Only the acting context's status can change, and it
    runs before the step, so its new outcome is non-resting as well. -/
private theorem befStatus_ruhtGleich (b : Befehl) {c : Kontext} {s u : Zustand}
    {w : PUnit} {plans : List Plan} (laufend : s.status c = .laeuft)
    (step : Befehl.ideal b c s w plans u) :
    ∀ n, (u.status (.faden n) = .ruht) ↔ (s.status (.faden n) = .ruht) := by
  intro n
  unfold Befehl.ideal at step
  cases hform : b.form with
  | mk k o tr =>
      rw [hform] at step
      change Ast.Semantik.Schrittform.ideal ⟨k, o, tr⟩ c s w plans u at step
      cases k with
      | lokal | ruf | maskiere | prioritaet | sendeUnterbrechung | leiteLeitung =>
          rcases step with ⟨_, rfl⟩
          simp only [Ast.Semantik.Schrittform.nach]
      | verbrauche =>
          rcases step with ⟨_, rfl⟩
          cases h : s.naechsteAntwort c with
          | none => simp only [Ast.Semantik.Schrittform.verbraucheNach, h,
              Ast.Semantik.Schrittform.nach]
          | some a =>
            by_cases hg : AntwortEreignis.gueltigBeiCommit (s.lokal c).platform a
            · cases htr : Antwort.uebersetzt a.question a.reply with
              | some _ =>
                  simp only [Ast.Semantik.Schrittform.verbraucheNach, h, hg, htr,
                    Zustand.verbrauche, if_true]
              | none =>
                  by_cases hd : c = Kontext.faden n
                  · rw [← hd]
                    simp only [Ast.Semantik.Schrittform.verbraucheNach, h, hg, htr,
                      Zustand.verbrauche, Function.update_self, if_true, laufend]
                    constructor <;> intro hh <;> cases hh
                  · simp only [Ast.Semantik.Schrittform.verbraucheNach, h, hg, htr,
                      Zustand.verbrauche, if_true]
                    rw [Function.update_of_ne (Ne.symm hd)]
            · simp only [Ast.Semantik.Schrittform.verbraucheNach, h, hg, ↓reduceIte,
                Ast.Semantik.Schrittform.nach]
      | lesen _ | schreiben _ | rmw _ | zaun _ | sperre _ | frage =>
          rcases step with h | h
          · rcases h with ⟨_, _, rfl⟩
            simp only [Ast.Semantik.Schrittform.verweigert]
          · rcases h with ⟨_, _, _, _, rfl⟩
            simp only [Ast.Semantik.Schrittform.zugriffNach, Ast.Semantik.Schrittform.nach]
      | verbinde =>
          rcases step with h | h
          · rcases h with ⟨_, _, rfl⟩
            simp only [Ast.Semantik.Schrittform.verweigert]
          · rcases h with ⟨_, _, rfl⟩
            unfold Ast.Semantik.Schrittform.faedenNach
            dsimp only
            split <;> rfl
      | starte | wechsle =>
          rcases step with h | h
          · rcases h with ⟨_, _, rfl⟩
            simp only [Ast.Semantik.Schrittform.verweigert]
          · rcases h with ⟨_, _, rfl⟩
            dsimp only [Ast.Semantik.Schrittform.faedenNach, Ast.Semantik.Schrittform.nach]
            rfl
      | beende =>
          rcases step with h | h
          · rcases h with ⟨_, _, rfl⟩
            simp only [Ast.Semantik.Schrittform.verweigert]
          · rcases h with ⟨_, _, rfl⟩
            unfold Ast.Semantik.Schrittform.faedenNach
            dsimp only
            by_cases hd : c = Kontext.faden n
            · rw [← hd]
              simp only [Function.update_self, if_true]
              constructor
              · intro hh; cases hh
              · intro hh; rw [laufend] at hh; cases hh
            · rw [Function.update_of_ne (Ne.symm hd)]

/-- A protocol action turns a resting thread non-resting only when it starts the thread at the counter. -/
private theorem fuehrtAus_status_nichtRuht [DecidableEq L]
    {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u v : Zustand L Ort Wert Raum Lok Grund}
    {a : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis}
    (h : FuehrtAus e t c s u a sperren ereignisse v) :
    ∀ n, v.status (.faden n) ≠ .ruht →
      u.status (.faden n) ≠ .ruht ∨ (a = .starte ∧ n = s.naechsterFaden) := by
  intro n hn
  cases h with
  | starte ruht =>
      by_cases hnd : n = s.naechsterFaden
      · exact Or.inr ⟨rfl, hnd⟩
      · left
        have hcon : Kontext.faden n ≠ .faden s.naechsterFaden := by
          intro hc
          exact hnd (Kontext.faden.inj hc)
        dsimp only at hn
        rw [Function.update_of_ne hcon] at hn
        exact hn
  | _ => exact Or.inl hn

/-- Every action but a start leaves status and counter exactly as the form produced them. -/
private theorem fuehrtAus_status_erhaelt [DecidableEq L]
    {e : Einrichtung L Ort Wert Raum Lok Grund Bedingung}
    {t : Nat} {c : Kontext} {s u v : Zustand L Ort Wert Raum Lok Grund}
    {a : Aktion L Bedingung} {sperren : List (Speicher.Etikett Ort Wert)}
    {ereignisse : List Ereignis}
    (h : FuehrtAus e t c s u a sperren ereignisse v) (hnicht : a ≠ .starte) :
    v.status = u.status ∧ v.naechsterFaden = u.naechsterFaden := by
  cases a with
  | starte => exact (hnicht rfl).elim
  | intern => cases h; exact ⟨rfl, rfl⟩
  | verbinde _ => cases h; exact ⟨rfl, rfl⟩
  | beende => cases h; exact ⟨rfl, rfl⟩
  | wechsle _ _ => cases h; exact ⟨rfl, rfl⟩
  | maskiere _ _ => cases h; exact ⟨rfl, rfl⟩
  | prioritaet _ => cases h; exact ⟨rfl, rfl⟩
  | sende _ _ _ => cases h; exact ⟨rfl, rfl⟩
  | leite _ _ _ => cases h; exact ⟨rfl, rfl⟩
  | warte _ => cases h; exact ⟨rfl, rfl⟩
  | sperre _ _ => cases h; exact ⟨rfl, rfl⟩
  | frage _ => cases h; exact ⟨rfl, rfl⟩
  | verbrauche _ => cases h; exact ⟨rfl, rfl⟩
  | rueckkehr => cases h; exact ⟨rfl, rfl⟩
  | ruecknahmeAbschliessen _ => cases h; exact ⟨rfl, rfl⟩

/-- The loader installs the counter invariant: only the entry thread runs and the counter is one. -/
theorem fadenZaehler_gut_start (p : Fragment) (platform : Plattform) (start : AussenStart) :
    FadenZaehlerGut (I.startzustand (p.einheit platform) start).2 := by
  unfold FadenZaehlerGut
  simp only [I.startzustand, Fragment.einheit, Zustand.start, Ast.Semantik.startdaten]
  refine ⟨by omega, ?_, ?_⟩
  · intro n hn hlt
    omega
  · intro n hn hnicht
    have hne : Kontext.faden n ≠ Ast.Semantik.eintritt := by
      intro hh
      rw [Ast.Semantik.eintritt] at hh
      have hz := Kontext.faden.inj hh
      omega
    have hruht : (Ast.Semantik.startdaten p.eingang p.eintritte (start.assignment 0)
        platform start.regions).status (.faden n) = .ruht := by
      simp only [Ast.Semantik.startdaten, hne, ↓reduceIte]
    exfalso
    exact hnicht hruht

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
      rename_i u plan spur c w
      obtain ⟨k, geleg, kern, stat⟩ := bereit
      obtain ⟨f, kopf, impl⟩ := regel
      obtain ⟨rahmen, liest, sperren, v, aktion, folge, next⟩ := aus
      have aktionSave := aktion
      have gleich := befStatus_ruhtGleich (b := f) (c := c) (s := s) (u := u) (w := w)
        (plans := [plan]) stat impl
      have gutU : FadenZaehlerGut u := by
        refine ⟨?_, ?_, ?_⟩
        · rw [rahmen.naechsterFaden]
          exact gut.1
        · intro n hn hlt
          rw [rahmen.naechsterFaden] at hlt
          intro hu
          exact (gut.2.1 n hn hlt) ((gleich n).mp hu)
        · intro n hn hu
          have hs : s.status (.faden n) ≠ .ruht := by
            intro hsr
            exact hu ((gleich n).mpr hsr)
          have hnsmall := gut.2.2 n hn hs
          rwa [rahmen.naechsterFaden]
      have gutV : FadenZaehlerGut v := by
        generalize hpa : plan.aktion = a at aktion aktionSave
        generalize hsp : spur.aussen = aus at aktion aktionSave
        cases aktion with
        | starte ruht =>
            obtain ⟨_, _, zaehler, _, _, _⟩ := FuehrtAus.starte_genau aktionSave
            refine ⟨?_, ?_, ?_⟩
            · rw [zaehler]
              omega
            · intro n hn hlt
              rw [zaehler] at hlt
              change Function.update u.status (.faden s.naechsterFaden) Status.laeuft (.faden n) ≠ Status.ruht
              by_cases hnd : n = s.naechsterFaden
              · subst hnd
                rw [Function.update_self]
                intro hruht
                cases hruht
              · rw [Function.update_of_ne (by intro hc; exact hnd (Kontext.faden.inj hc))]
                apply gutU.2.1 n hn
                rw [rahmen.naechsterFaden]
                omega
            · intro n hn hlt
              change Function.update u.status (.faden s.naechsterFaden) Status.laeuft (.faden n) ≠ Status.ruht at hlt
              by_cases hnd : n = s.naechsterFaden
              · subst hnd
                rw [zaehler]
                omega
              · rw [Function.update_of_ne (by intro hc; exact hnd (Kontext.faden.inj hc))] at hlt
                have hun : n < u.naechsterFaden := gutU.2.2 n hn hlt
                rw [rahmen.naechsterFaden] at hun
                rw [zaehler]
                omega
        | intern | verbinde _ | beende | wechsle _ _ | maskiere _ _ | prioritaet _
        | sende _ _ _ | leite _ _ _ | warte _ | sperre _ _ | frage _ | verbrauche _
        | rueckkehr | ruecknahmeAbschliessen _ =>
            obtain ⟨stEq, counterEq⟩ := fuehrtAus_status_erhaelt aktionSave (by intro h; cases h)
            exact fadenZaehler_gut_congr counterEq.symm
              (by intro n; exact (congrFun stEq (.faden n)).symm) gutU
      exact fadenZaehler_gut_congr (by rw [next]) (by intro n; rw [next]) gutV
  | antwort _ h =>
      obtain ⟨_, _, _, next⟩ := h
      exact fadenZaehler_gut_congr (by rw [next]; rfl) (by intro n; rw [next]; rfl) gut
  | interrupt _ h =>
      obtain ⟨k, irq, c, nmi, offer, pending, nimmt, ruht, spurEq, folge, next⟩ := h
      have hs : ∀ n, s'.status (.faden n) = s.status (.faden n) := by
        intro n
        rw [next]
        have hne : Kontext.faden n ≠ c := by
          intro hc
          cases nimmt <;> cases hc
        simp only [Zustellzustand, Zustandseintritt, Function.update_of_ne hne]
      exact fadenZaehler_gut_congr (by rw [next]; rfl) (by intro n; symm; exact hs n) gut
  | absturz h =>
      have counter : s'.naechsterFaden = 1 := by
        rw [h.genau.2]
        rfl
      have statusN : ∀ n, s'.status (.faden n) =
          (if .faden n = Ast.Semantik.eintritt then .laeuft else .ruht) := by
        intro n
        rw [h.genau.2]
        rfl
      unfold FadenZaehlerGut
      simp_rw [statusN]
      rw [counter, Ast.Semantik.eintritt]
      refine ⟨by omega, ?_, ?_⟩
      · intro n hn hlt
        omega
      · intro n hn hnicht
        exfalso
        by_cases heq : Kontext.faden n = .faden 0
        · have hz : n = 0 := Kontext.faden.inj heq
          omega
        · rw [if_neg heq] at hnicht
          exact hnicht rfl
  | iommu _ => exact (Bool.false_ne_true (by assumption)).elim

/-- The invariant holds at every cut of an admitted fragment run. -/
theorem fadenZaehler_gut_lauf (p : Fragment) (platform : Plattform) {h : Umgebung}
    {ρ : Lauf (p.einheit platform)} (lauf : Laeufe (p.einheit platform) h ρ) :
    ∀ t (s : Zustand Nat Ast.Semantik.Zelle Int Nat Ast.Semantik.Rahmen PUnit),
      ρ.zeit.zustand t = some s → FadenZaehlerGut s := by
  intro t
  induction t with
  | zero =>
      intro s eq
      have gl : (p.einheit platform).laden ρ.start (h.lade (p.einheit platform).bild) = some s := by
        rw [← lauf.anfang]
        exact eq
      have loaded := (Fragment.laden_start p platform .leer gl).1
      rw [loaded]
      exact fadenZaehler_gut_start p platform ρ.start
  | succ t ih =>
      intro s eq
      cases hbefore : ρ.zeit.zustand t with
      | none =>
          have takt := ρ.zeit.takt t
          rw [hbefore] at takt
          cases takt with
          | wartet label gleich pause =>
              have contra : none = some s := gleich.symm.trans eq
              cases contra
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
              obtain hs : s1 = s := Option.some.inj eq
              subst s
              have gut0 := ih s0 hbefore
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


/-- Two coupled states of admitted fragment runs have the same thread counter: the coupling carries their
    full status, and the run invariant recovers the counter from it. -/
theorem fadenZaehler_gekoppelt_gleich (p : Fragment) (platform : Plattform)
    {h₁ h₂ : Umgebung} {ρ₁ ρ₂ : Lauf (p.einheit platform)}
    (vergleich : Vergleich (p.einheit platform) h₁ h₂ ρ₁ ρ₂)
    {predictor : Praediktor} {t : Nat}
    {v₁ v₂ : Zustand Nat Ast.Semantik.Zelle Int Nat Ast.Semantik.Rahmen PUnit}
    (kopplung : Kopplung (p.einheit platform) ρ₁ ρ₂ predictor t t)
    (zustand₁ : ρ₁.zeit.zustand t = some v₁) (zustand₂ : ρ₂.zeit.zustand t = some v₂) :
    v₁.naechsterFaden = v₂.naechsterFaden := by
  obtain ⟨_, st, _⟩ := kopplung
  obtain ⟨_, _, _, _, statusEq, _⟩ := st v₁ v₂ zustand₁ zustand₂
  exact fadenZaehler_gut_gleich (fadenZaehler_gut_lauf p platform vergleich.links t v₁ zustand₁)
    (fadenZaehler_gut_lauf p platform vergleich.rechts t v₂ zustand₂) statusEq

end Gabbro.Core.Beobachtung
