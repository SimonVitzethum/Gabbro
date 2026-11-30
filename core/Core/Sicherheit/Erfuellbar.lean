module

public import Core.Sicherheit.SpeicherNichtLeer
public import Core.Sicherheit.InvariantenNichtLeer
public import Core.Sicherheit.AussenNichtLeer

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog Laufkonstruktion

/-- The four refutations at their concrete implementation types. -/
theorem sicherheit_nichtLeer :
    (∃ (E : Modell) (H : Umgebung) (ρ : Lauf E), Maschine.Laeufe E.maschine H ρ ∧ ¬ Speichersicher E H ρ) ∧
    (∃ (E : Modell) (H : Umgebung) (ρ : Lauf E), Maschine.Laeufe E.maschine H ρ ∧ ¬ InvariantenErhalten E H ρ) ∧
    (∃ (E : Modell) (H : Umgebung) (ρ : Lauf E), Maschine.Laeufe E.maschine H ρ ∧ ¬ Rennfrei E H ρ) ∧
    (∃ (E : Modell) (H : Umgebung) (ρ : Lauf E), Maschine.Laeufe E.maschine H ρ ∧ ¬ ToctouFrei E H ρ) :=
  ⟨speichersicher_nichtLeer, invarianten_nichtLeer, rennfrei_nichtLeer, toctoufrei_nichtLeer⟩

/-- A non-degenerate witness: one real context step is recorded, after which every context is at
    rest and the hardware offers nothing. The step is frame-only with an empty trace, so all four
    predicates hold at its cut and across its transition. -/
theorem sicherheit_erfuellbar :
    ∃ (E : Modell) (H : Umgebung) (ρ : Lauf E), Maschine.Laeufe E.maschine H ρ ∧
      Speichersicher E H ρ ∧ InvariantenErhalten E H ρ ∧ Rennfrei E H ρ ∧ ToctouFrei E H ρ := by
  let c := Kontext.faden 0
  let d : Invariante Unit Laufkonstruktion.Zustand := ⟨none, fun _ => True⟩
  let u : Laufkonstruktion.Zustand := { start with status := fun _ => .ruht }
  let form : Formular := fun _ s plans v => plans = [ruhigerPlan] ∧ v = { s with status := fun _ => .ruht }
  let E : Modell := einheit start form [d]
  let H := umgebung leer
  let hw : HwLauf :=
    ⟨fun t => if t = 0 then (hardware leer).angebot 0
      else ⟨none, fun _ => false, [], fun _ => false, false, false, t⟩,
      H.politik, fun _ => false⟩
  have conform : hw.konform katalog H := by
    constructor
    · rfl
    · intro t
      by_cases ht : t = 0
      · subst t
        simpa only [hw, ↓reduceIte] using (konform leer).2 0
      · simp only [hw, ht, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro core h
          cases h
        · intro core h
          exact Bool.false_ne_true h
        · intro signal mem
          exact (List.not_mem_nil mem).elim
        · intro e h
          exact Bool.false_ne_true h
        · intro h
          exact h.elim Bool.false_ne_true Bool.false_ne_true
  have rahmenU : Zustandsrahmen start u :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have execute : FuehrtSchrittAus einrichtung 0 c start u ruhigerPlan (⟨[], []⟩ : Spur) u := by
    refine ⟨rahmenU, fun _ absent => (List.not_mem_nil absent).elim, [], u,
      .intern, Speicherfolge.nil start.graph, rfl⟩
  have first : Lauffolge E.maschine hw 0 (some start)
      (.kontext c (), (⟨[], []⟩ : Spur)) (some u) :=
    .schritt (.kontext rfl ⟨0, by simp only [hw, ↓reduceIte], rfl, rfl⟩
      ⟨(), rfl, (show form c start [ruhigerPlan] u from ⟨rfl, rfl⟩)⟩ execute)
  have stuck (t : Nat) : KeinSchritt (Lauffolge E.maschine hw) t (some u) := by
    intro lab next step
    cases step with
    | schritt step =>
      cases step with
      | kontext _ ready _ _ =>
        obtain ⟨k, _, _, alive⟩ := ready
        exact nomatch alive
      | antwort _ arrived =>
        have delivery := arrived.1.2.1.1
        cases delivery
      | interrupt _ interrupt =>
        obtain ⟨k, _, _, _, offered, _⟩ := interrupt
        cases offered
      | absturz offered =>
        cases offered.1.2
      | iommu dma => exact Bool.false_ne_true dma.1.2.2.2.2.2.2
  obtain ⟨a, zul⟩ := zulStart_erfuellbar (erlaubt leer) bild_gueltig
  obtain ⟨zeit, boot, lab, after⟩ := schritt_erfuellbar first
  let ρ : Lauf E := ⟨a, hw, zeit⟩
  have run : Maschine.Laeufe E.maschine H ρ := ⟨erlaubt leer, conform, zul, boot, rfl⟩
  have zustandU (t : Nat) (ht : 1 ≤ t) : ρ.zeit.zustand t = some u := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst t
        exact after
      · have ht1 : 1 ≤ t := by omega
        have ih' := ih ht1
        have hspNone : ρ.zeit.spur t = none := by
          cases h : ρ.zeit.takt t with
          | schritt label step =>
            rw [ih'] at step
            exact (stuck t _ _ step).elim
          | wartet label _ _ => exact label
        rw [(ρ.zeit.wartet hspNone).1]
        exact ih'
  have keine (t vor spur' nach) (ht : t ≠ 0) : ¬ Uebergang E ρ t vor spur' nach := by
    rintro ⟨hv, ⟨w, hsp⟩, hn⟩
    have ht1 : 1 ≤ t := by omega
    have hz := zustandU t ht1
    rw [hz] at hv
    have vorU : vor = u := Option.some.inj hv.symm
    subst vor
    have hspNone : ρ.zeit.spur t = none := by
      cases h : ρ.zeit.takt t with
      | schritt label step => exact (stuck t _ _ step).elim
      | wartet label _ _ => exact label
    rw [hsp] at hspNone
    cases hspNone
  have leerStart (s : Laufkonstruktion.Zustand) (hs : ρ.zeit.zustand 0 = some s) :
      s = start := (Option.some.inj (boot.trans hs.symm)).symm
  have step0 : Uebergang E ρ 0 start (⟨[], []⟩ : Spur) u := ⟨boot, ⟨_, lab⟩, after⟩
  refine ⟨E, H, ρ, run, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s hs => ?_, ?_⟩
    · rw [leerStart s hs]
      exact ⟨rfl, rfl⟩
    · intro t vor spur' nach h
      by_cases ht : t = 0
      · subst t
        obtain ⟨hv, _, hn⟩ := h
        have : vor = start := (Option.some.inj (boot.trans hv.symm)).symm
        have : nach = u := (Option.some.inj (after.trans hn.symm)).symm
        subst vor
        subst nach
        have spurEq : spur' = (⟨[], []⟩ : Spur) :=
          Option.some.inj (hsp.trans lab.symm) |>.2
        subst spur'
        constructor
        · intro i actor l hidx _
          simp only [List.getElem?_nil] at hidx
          cases hidx
        · refine ⟨[], Or.inr ⟨?_, ?_⟩, ?_⟩
          · simp only [Absturz, List.not_mem_nil]
          · rfl
          · exact ⟨List.nodup_nil, fun _ _ mem => (List.not_mem_nil mem).elim,
              fun _ _ _ _ _ => by simp only [u, start]⟩
      · exact (keine t vor spur' nach ht h).elim
  · refine ⟨fun t s hs => ?_, ?_⟩
    · have ht : t.val = 0 := by
        rcases t with ⟨t, ht⟩
        have hz := zustandU t (by omega)
        rw [hz] at hs
        have : u = s := Option.some.inj hs.symm
        subst s
        -- the invariant is the constant true predicate
        exact ⟨fun _ _ => trivial, fun i d h => by
          change True
          trivial⟩
    · intro t vor spur' nach h _
      by_cases ht : t = 0
      · subst t
        obtain ⟨_, _, hn⟩ := h
        have : nach = u := (Option.some.inj (after.trans hn.symm)).symm
        subst nach
        intro l wechsel
        simp only [u, start] at wechsel
        exact (wechsel rfl).elim
      · exact (keine t vor spur' nach ht h).elim
  · refine ⟨fun t s hs => ?_, ?_⟩
    · have ht : t.val = 0 := by
        rcases t with ⟨t, ht⟩
        have hz := zustandU t (by omega)
        rw [hz] at hs
        have : u = s := Option.some.inj hs.symm
        subst s
        exact fun i j conflict => (Speicher.Zustand.leer_elim i).elim
    · intro t vor spur' nach h
      by_cases ht : t = 0
      · subst t
        refine ⟨fun e mem => (List.not_mem_nil mem).elim, [], ?_, ?_⟩
        · exact Or.inr ⟨by simp only [Absturz, List.not_mem_nil], rfl⟩
        · intro e mem
          cases mem
      · exact (keine t vor spur' nach ht h).elim
  · refine ⟨fun s hs => ?_, ?_⟩
    · rw [leerStart s hs]
      rfl
    · intro t vor spur' nach h
      by_cases ht : t = 0
      · subst t
        refine ⟨fun e mem => (List.not_mem_nil mem).elim, [], ?_, ?_⟩
        · exact Or.inr ⟨by simp only [Absturz, List.not_mem_nil], rfl⟩
        · intro e mem
          cases mem
      · exact (keine t vor spur' nach ht h).elim

end Gabbro.Core.Sicherheit
