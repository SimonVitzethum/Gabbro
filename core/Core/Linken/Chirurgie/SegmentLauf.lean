module

public import Core.Linken.Chirurgie.SegmentStimmt

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine
open Gabbro.Core.Katalog

/-- The open run surgery for an interleaved segment, under the one additional premise that the
    model's liveness map is constant on the segment. The premise is necessary for the step transfer:
    `Befehl.nach` of the private instruction `bindeRegion` reads `s.regionLive`, which the segment
    premise's `StimmtAmKontext` does not carry. Everything else — interleaved ticks, the hardware
    construction and the guard transfer — is proved from `ChirurgieSegment` alone. -/
theorem offeneLaufChirurgie_segment_mitRegion
    (plan : Bauplan)
    (h : ChirurgieSegment plan)
    (hregion : ∀ (frag : Fragment), linke plan = some frag →
      ∀ (ρ : I.Lauf (frag.einheit plan.plattform)) (_ : I.Laeufe _ ρ)
        (t : I.Schnitt _ ρ) (i₀ : Nat), i₀ ≤ t.val →
        ∀ j, i₀ ≤ j → j ≤ t.val →
          Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand j) =
            Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand i₀)) :
    OffeneLaufChirurgieAussage plan := by
  classical
  intro frag hlink ρ hρ t op args need
  obtain ⟨m, hm, off, c, i₀, hle, hentry, hguardm, hschritte⟩ :=
    h frag hlink ρ hρ t op args need
  have hreg := hregion frag hlink ρ hρ t i₀ hle
  let n := t.val - i₀
  have hn : i₀ + n = t.val := by omega
  let sBasis := zustandImModul off c (ρ.zeit.zustand i₀)
  let kernAlt := sBasis.kerne 0
  let kernStart : KernZustand Nat := { kernAlt with laeuft := some c }
  let sStart : Zustand :=
    { sBasis with kerne := Function.update sBasis.kerne 0 kernStart }
  let SchrittBei (k : Nat) : Prop :=
    ∃ b : Befehl, b.Privat ∧
      kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand (i₀ + k))) c = some b ∧
      StimmtAmKontext c (zustandImModul off c (ρ.zeit.zustand (i₀ + k + 1)))
        (b.nach c (zustandImModul off c (ρ.zeit.zustand (i₀ + k))))
  let SchrittBeiM (k : Nat) : Prop := k < n ∧ SchrittBei k
  let schrittB (k : Nat) : Befehl :=
    if hk : SchrittBei k then Classical.choose hk else Befehl.rueckVoid
  let sm : Nat → Zustand := fun k =>
    Nat.rec sStart (fun k prev =>
      if hk : SchrittBeiM k then
        (schrittB k).maschinennach k c prev ((schrittB k).nach c prev)
      else prev) k
  have hinv : ∀ k, k ≤ n →
      StimmtAmKontext c (sm k) (zustandImModul off c (ρ.zeit.zustand (i₀ + k))) ∧
      ((sm k).kerne 0).laeuft = some c ∧
      Gabbro.Core.Ast.Semantik.Zustand.regionLive (sm k) =
        Gabbro.Core.Ast.Semantik.Zustand.regionLive sBasis := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨?_, ?_, rfl⟩
        · change StimmtAmKontext c sStart sBasis
          exact ⟨rfl, rfl⟩
        · change ((sStart.kerne 0).laeuft = some c)
          simp only [sStart, Function.update_self, kernStart]
    | succ k ih =>
        have hklt : k < n := Nat.lt_of_succ_le hk
        have hI := ih (Nat.le_of_lt hklt)
        by_cases hs : SchrittBei k
        · let b : Befehl := Classical.choose hs
          have hbpriv : b.Privat := (Classical.choose_spec hs).1
          have hhead : kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand (i₀ + k))) c = some b :=
            (Classical.choose_spec hs).2.1
          have hstimmt' : StimmtAmKontext c
              (zustandImModul off c (ρ.zeit.zustand (i₀ + k + 1)))
              (b.nach c (zustandImModul off c (ρ.zeit.zustand (i₀ + k)))) :=
            (Classical.choose_spec hs).2.2
          have hb_eq : schrittB k = b := by
            dsimp only [schrittB, b]
            simp only [hs, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
            apply congrArg Classical.choose
            exact Subsingleton.elim _ _
          have hhead_sm : kopf m.fragment.code (sm k) c = some b := by
            rw [kopf_stimmt m.fragment.code c hI.1]
            exact hhead
          have hregion_eq :
              Gabbro.Core.Ast.Semantik.Zustand.regionLive (sm k) =
                Gabbro.Core.Ast.Semantik.Zustand.regionLive
                  (zustandImModul off c (ρ.zeit.zustand (i₀ + k))) := by
            rw [hI.2.2]
            change Gabbro.Core.Ast.Semantik.Zustand.regionLive sBasis =
              Gabbro.Core.Ast.Semantik.Zustand.regionLive (ρ.zeit.zustand (i₀ + k))
            rw [hreg (i₀ + k) (by omega) (by omega)]
            rfl
          have hnach : StimmtAmKontext c (b.nach c (sm k))
              (b.nach c (zustandImModul off c (ρ.zeit.zustand (i₀ + k)))) :=
            nach_stimmt b c hI.1 hregion_eq
          have hM : SchrittBeiM k := ⟨hklt, hs⟩
          have hsm_succ : sm (k + 1) = b.maschinennach k c (sm k) (b.nach c (sm k)) := by
            dsimp only [sm]
            simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
            rw [hb_eq]
          refine ⟨?_, ?_, ?_⟩
          · rw [hsm_succ]
            refine stimmtAmKontext_trans c
              (maschinennach_stimmt b k c (sm k) (b.nach c (sm k))) ?_
            refine stimmtAmKontext_trans c hnach ?_
            exact stimmtAmKontext_symm c hstimmt'
          · rw [hsm_succ]
            exact maschinennach_erhaelt_laeuft b k c (sm k) (b.nach c (sm k)) 0 hI.2.1
          · rw [hsm_succ, maschinennach_regionLive, nach_regionLive]
            exact hI.2.2
        · have hleft : StimmtAmKontext c (ρ.zeit.zustand (i₀ + k + 1))
              (ρ.zeit.zustand (i₀ + k)) := by
            have hsk := hschritte (i₀ + k) (by omega) (by omega)
            rcases hsk with hsk | ⟨b, hb, hbhead, hbstimmt⟩
            · exact hsk
            · exact (hs ⟨b, hb, hbhead, hbstimmt⟩).elim
          have hzm : StimmtAmKontext c (zustandImModul off c (ρ.zeit.zustand (i₀ + k + 1)))
              (zustandImModul off c (ρ.zeit.zustand (i₀ + k))) :=
            stimmtAmKontext_zustandImModul off c hleft
          have hM : ¬ SchrittBeiM k := fun hM => hs hM.2
          have hsm_succ : sm (k + 1) = sm k := by
            dsimp only [sm]
            simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
          refine ⟨?_, ?_, ?_⟩
          · rw [hsm_succ]
            exact stimmtAmKontext_trans c hI.1 (stimmtAmKontext_symm c hzm)
          · rw [hsm_succ]
            exact hI.2.1
          · rw [hsm_succ]
            exact hI.2.2
  let geo : Gelegenheit :=
    { core := some 0, interrupt := fun _ => false, interrupts := [], delivery := fun _ => false,
      medium := false, crash := false, cycles := 0 }
  let hwM : HwLauf :=
    { angebot := fun k => if SchrittBeiM k then geo else ruhigeGelegenheit,
      politik := ruhigerHw.politik, iommuGelegenheit := fun _ => false }
  let spM : Nat → Option (SchrittWahl PUnit × SchrittSpur Zelle Int) := fun k =>
    if SchrittBeiM k then some (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int)) else none
  let E := m.fragment.einheit plan.plattform
  let ρm : Zeitlauf (I.Schritt E.einrichtung E.system E.katalog hwM) :=
    { zustand := sm
      spur := spM
      takt := fun k => by
        by_cases hklt : k < n
        · by_cases hs : SchrittBei k
          · let b : Befehl := Classical.choose hs
            have hbpriv : b.Privat := (Classical.choose_spec hs).1
            have hhead : kopf m.fragment.code (zustandImModul off c (ρ.zeit.zustand (i₀ + k))) c = some b :=
              (Classical.choose_spec hs).2.1
            have hb_eq : schrittB k = b := by
              dsimp only [schrittB, b]
              simp only [hs, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
              apply congrArg Classical.choose
              exact Subsingleton.elim _ _
            have hM : SchrittBeiM k := ⟨hklt, hs⟩
            have hI := hinv k (Nat.le_of_lt hklt)
            have hhead_sm : kopf m.fragment.code (sm k) c = some b := by
              rw [kopf_stimmt m.fragment.code c hI.1]
              exact hhead
            have hsm_succ : sm (k + 1) = b.maschinennach k c (sm k) (b.nach c (sm k)) := by
              dsimp only [sm]
              simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
              rw [hb_eq]
            have hspM : spM k = some (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int)) := by
              dsimp only [spM]
              simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
            refine Takt.schritt hspM ?_
            change I.Schritt E.einrichtung E.system E.katalog hwM k (sm k)
              (.kontext c (), (⟨[], []⟩ : SchrittSpur Zelle Int)) (sm (k + 1))
            rw [hsm_succ]
            refine .kontext ?_ ?_ ?_ ?_
            · change (if SchrittBeiM k then geo else ruhigeGelegenheit).crash = false
              simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
              rfl
            · unfold KannSchreiten
              refine ⟨0, ?_, hI.2.1, ?_⟩
              · change (if SchrittBeiM k then geo else ruhigeGelegenheit).core = some 0
                simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
                rfl
              · exact (kopf_aktiv m.fragment.code (sm k) c b hhead_sm).1
            · refine ⟨b, hhead_sm, ?_⟩
              exact (b.ideal_privat hbpriv c (sm k) ()
                [b.plan ((sm k).lokal c) 0] (b.nach c (sm k))).2 ⟨rfl, rfl⟩
            · exact Befehl.vollzug E.einrichtung b k c (sm k) hbpriv
          · have hM : ¬ SchrittBeiM k := fun hM => hs hM.2
            have hsm_succ : sm (k + 1) = sm k := by
              dsimp only [sm]
              simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
            have hspM : spM k = none := by
              dsimp only [spM]
              simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
            refine Takt.wartet hspM hsm_succ ?_
            apply keinSchritt_ruhig E.einrichtung E.system E.katalog hwM k (sm k)
            · change (if SchrittBeiM k then geo else ruhigeGelegenheit) = ruhigeGelegenheit
              simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
            · rfl
        · have hM : ¬ SchrittBeiM k := fun hM => hklt hM.1
          have hsm_succ : sm (k + 1) = sm k := by
            dsimp only [sm]
            simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
          have hspM : spM k = none := by
            dsimp only [spM]
            simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
          refine Takt.wartet hspM hsm_succ ?_
          apply keinSchritt_ruhig E.einrichtung E.system E.katalog hwM k (sm k)
          · change (if SchrittBeiM k then geo else ruhigeGelegenheit) = ruhigeGelegenheit
            simp only [hM, if_pos, if_neg, dif_pos, dif_neg, ↓reduceIte, ↓reduceDIte]
          · rfl }
  obtain ⟨tm, _htm_le, htm_state⟩ := Zeitlauf.schnitt_deckt ρm n
  refine ⟨m, hm, hwM, ρm, ?_, tm, ?_⟩
  · change Eintrittszustand m sStart
    exact eintrittszustand_mit_kern m sBasis 0 kernStart hentry
  · have hsm_n : StimmtAmKontext c (sm n) (zustandImModul off c (ρ.zeit.zustand t.val)) := by
      rw [← hn]
      exact (hinv n le_rfl).1
    have hguard_sm : zustandsBedarfBei m.fragment c (sm n) op args :=
      zustandsBedarfBei_stimmt m.fragment c (stimmtAmKontext_symm c hsm_n) op args hguardm
    rw [htm_state, tabellen_guard_form]
    change ∃ c b, kopf m.fragment.code (sm n) c = some b ∧
      b.guard ((sm n).lokal c) = some ⟨op, args⟩
    exact ⟨c, by simpa only [zustandsBedarfBei] using hguard_sm⟩

end Gabbro.Core.Linken
