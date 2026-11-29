module

public import Core.Linken.Chirurgie.Ruhig
public import Core.Linken.Chirurgie.RegionInvarianz

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Katalog
open Gabbro.Core.Maschine

/-- The liveness premise of the segment surgery: on every valid run of the linked whole the liveness
    map is constant from any segment start to the guard cut. -/
def regionLiveKonstant (E : Einheit) : Prop :=
  ∀ (ρ : I.Lauf E) (_ : I.Laeufe E ρ) (t : I.Schnitt E ρ) (i₀ : Nat), i₀ ≤ t.val →
    ∀ j, i₀ ≤ j → j ≤ t.val →
      Zustand.regionLive (ρ.zeit.zustand j) = Zustand.regionLive (ρ.zeit.zustand i₀)

/-- The premise is false. A crash installs the restart data, whose region rights are the boot rights
    with an empty grant list, so every liveness slot flips from live to dead. The segment premise of
    the surgery only constrains status and frame, never a crash offer, so no privacy assumption can
    rule this out. The linked unit of an empty plan suffices as a witness. -/
def regionPlanLeer : Bauplan :=
  { module := [], abhaengigkeiten := [], plattform := .x86_64, einstieg := "" }

/-- The linked unit of the empty plan. -/
def regionEinheitLeer : Einheit := (verknuepfteFragmente regionPlanLeer).einheit .x86_64

theorem regionLiveKonstant_widerlegt : ¬ regionLiveKonstant regionEinheitLeer := by
  intro hkonst
  obtain ⟨h, run0, hardware, fair⟩ :=
    katalog_nichtLeer regionEinheitLeer.katalog Plattform.x86_64.katalog_wohlgeformt
  have image : regionEinheitLeer.bild.gueltig regionEinheitLeer.katalog.plattform.ziel := by
    change bild.gueltig Plattform.x86_64.ziel
    refine ⟨List.Mem.head _, ?_, ?_⟩
    · intro a byte present
      change (if a = 0 then some 0 else none) = some byte at present
      split at present
      · rename_i atZero
        subst a
        exact Nat.pow_pos (Nat.zero_lt_succ _)
      · cases present
    · intro a mem
      have ha : a = 0 := List.mem_singleton.mp mem
      subst a
      exact ⟨0, rfl⟩
  let assignment := fun i => if i < regionEinheitLeer.bild.entries.length then some 0 else none
  let start : AussenStart := ⟨0, assignment, [⟨0, 4096⟩], fun _ => none, h.politik.sicht 0 []⟩
  have hzul : regionEinheitLeer.ZulStart h start := by
    refine ⟨image, hardware.kerne, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i hi
      refine ⟨0, ?_⟩
      change (if i < regionEinheitLeer.bild.entries.length then some 0 else none) = some 0
      rw [if_pos hi]
    · intro i c hi
      change (if i < regionEinheitLeer.bild.entries.length then some 0 else none) = some c at hi
      by_cases hsmall : i < regionEinheitLeer.bild.entries.length
      · rw [if_pos hsmall] at hi
        cases hi
        exact ⟨hsmall, hardware.kerne⟩
      · rw [if_neg hsmall] at hi
        cases hi
    · exact List.Pairwise.cons (by intro a ha; cases ha) List.Pairwise.nil
    · intro r hrmem
      obtain hr := List.mem_singleton.mp hrmem
      subst r
      refine ⟨by change 0 < 4096; omega, by change 4096 ≤ 2 ^ (52 : Nat); omega, ?_⟩
      intro endpoint device selected mmio
      cases endpoint <;> cases selected
      · cases mmio
      · exact Or.inl (by change 4096 ≤ 0x10000000; omega)
    · intro a byte present
      cases present
  have hpers : regionEinheitLeer.katalog.enthaelt .persistence := by
    change .persistence ∈ Plattform.x86_64.zeilen
    simp only [Plattform.zeilen, ZielZeilen, List.mem_cons, List.mem_append, true_or, or_true]
  let hw : HwLauf :=
    { angebot := fun i => if i = 0 then { ruhigeGelegenheit with crash := true } else ruhigeGelegenheit,
      politik := h.politik, iommuGelegenheit := fun _ => false }
  have hwkonform : hw.konform regionEinheitLeer.katalog h := by
    refine ⟨rfl, ?_⟩
    intro i
    unfold AngebotGueltig
    by_cases hi : i = 0
    · subst i
      dsimp only [hw]
      rw [if_pos rfl]
      dsimp only [ruhigeGelegenheit]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro core hc
        cases hc
      · intro core hc
        cases hc
      · intro sig mem
        cases mem
      · intro e he
        cases he
      · intro hc
        exact hpers
    · dsimp only [hw]
      rw [if_neg hi]
      dsimp only [ruhigeGelegenheit]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro core hc
        cases hc
      · intro core hc
        cases hc
      · intro sig mem
        cases mem
      · intro e he
        cases he
      · intro hc
        cases hc with
        | inl hm => cases hm
        | inr hc => cases hc
  let s0 := (I.startzustand regionEinheitLeer start).2
  let s1 := s0.wiederanlauf regionEinheitLeer.einrichtung.wiederanlauf 0 (nachAbsturz s0.persistenz)
  have offer : AbsturzAngeboten regionEinheitLeer.katalog hw 0 := by
    refine ⟨hpers, ?_⟩
    dsimp only [hw]
    simp only [↓reduceIte, ruhigeGelegenheit]
  have step0 : I.Schritt regionEinheitLeer.einrichtung regionEinheitLeer.system regionEinheitLeer.katalog hw 0 s0
      (.absturz, absturzSpur) s1 :=
    .absturz (absturz_schritt_erfuellbar _ _ offer s0)
  let zt : Zeitlauf (I.Schritt regionEinheitLeer.einrichtung regionEinheitLeer.system regionEinheitLeer.katalog hw)
      (fun i _ => ¬ AbsturzAngeboten regionEinheitLeer.katalog hw i) :=
    { zustand := fun i => if i = 0 then s0 else s1
      spur := fun i => if i = 0 then some (.absturz, absturzSpur) else none
      takt := by
        intro i
        by_cases hi : i = 0
        · subst i
          simp only [↓reduceIte]
          exact .schritt rfl step0
        · simp only [hi, ↓reduceIte]
          refine .wartet rfl rfl ?_
          intro hoff
          have hcfalse : (hw.angebot i).crash = false := by
            dsimp only [hw]
            simp only [hi, ↓reduceIte, ruhigeGelegenheit]
          obtain ⟨_, hcrash⟩ := hoff
          rw [hcfalse] at hcrash
          cases hcrash }
  let ρ : I.Lauf regionEinheitLeer := ⟨start, h, hw, zt, fun _ => none⟩
  have hρ : I.Laeufe regionEinheitLeer ρ := by
    refine ⟨hardware, hwkonform, hzul, ?_, ?_, ?_, rfl⟩
    · rfl
    · refine ⟨?_, ?_⟩
      · intro i idle frei event next step
        have hi : i ≠ 0 := by
          intro hi
          subst i
          simp only [ρ, zt, ↓reduceIte] at idle
          cases idle
        have hangebot : hw.angebot i = ruhigeGelegenheit := by
          dsimp only [hw]
          simp only [hi, ↓reduceIte]
        exact keinSchritt_ruhig regionEinheitLeer.einrichtung regionEinheitLeer.system regionEinheitLeer.katalog hw i
          (ρ.zeit.zustand i) hangebot rfl event next step
      · intro hendlich
        exact ⟨0, fun i hi => rfl⟩
    · intro i c occupied
      cases occupied
  let cut : I.Schnitt regionEinheitLeer ρ := ⟨1, Or.inr ⟨0, (.absturz, absturzSpur), rfl, rfl⟩⟩
  have hconst := hkonst ρ hρ cut 0 (by omega)
  have hEq := hconst 1 (by omega) (by rfl)
  have hlive0 : Zustand.regionLive (ρ.zeit.zustand 0) 0 = true := by
    dsimp only [ρ, zt]
    simp only [↓reduceIte]
    unfold Zustand.regionLive
    dsimp [s0, I.startzustand, Zustand.start, regionEinheitLeer, Fragment.einheit, startdaten, start]
    rfl
  have hdead1 : Zustand.regionLive (ρ.zeit.zustand 1) 0 = false := by
    dsimp only [ρ, zt]
    unfold Zustand.regionLive
    dsimp [s1, Zustand.wiederanlauf, Zustand.start, startdaten, Fragment.einheit, regionEinheitLeer, einrichtung]
    rfl
  have hfun := congrFun hEq 0
  rw [hlive0, hdead1] at hfun
  cases hfun

end Gabbro.Core.Linken
