/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Lb.lean
  Subject:   LOAD BUFFERING as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018).
             `r1 := x; y := 1 ‖ r2 := y; x := 1` with `r1 = r2 = 1` is ALLOWED on the published
             ARMv8 model (the internal visibility axiom only orders same-location program order);
             with a data dependency from each load to the other thread's write it is FORBIDDEN,
             because `dob` then includes `data`.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

inductive LbEv where
  | ix | iy | rX | wY | rY | wX
  deriving DecidableEq, Repr

open LbEv

def lbLab : LbEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | rX => ⟨.lesen, false, .rlx, 1, 0⟩
  | wY => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rY => ⟨.lesen, true, .rlx, 1, 0⟩
  | wX => ⟨.schreiben, false, .rlx, 0, 1⟩

abbrev lbPo (a b : LbEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = rX ∧ b = wY) ∨ (a = rY ∧ b = wX)

abbrev lbRf (a b : LbEv) : Prop := (a = wX ∧ b = rX) ∨ (a = wY ∧ b = rY)

abbrev lbMo (a b : LbEv) : Prop := (a = ix ∧ b = wX) ∨ (a = iy ∧ b = wY)

def lbGraph : Graph LbEv Bool Nat := ⟨lbLab, lbPo, lbRf, lbMo⟩

/-- Thread 0 reads `x` then writes `y`; thread 1 reads `y` then writes `x`. -/
def lbZ (mitDaten : Bool) : Zusatz LbEv where
  gleich a b :=
    ((a = ix ∨ a = iy) ∧ (b = ix ∨ b = iy)) ∨
      ((a = rX ∨ a = wY) ∧ (b = rX ∨ b = wY)) ∨
      ((a = rY ∨ a = wX) ∧ (b = rY ∨ b = wX))
  addr _ _ := False
  data a b := mitDaten = true ∧ ((a = rX ∧ b = wY) ∨ (a = rY ∧ b = wX))
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False

theorem lb_kein_rmw (u : LbEv) : ¬ lbGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, lbGraph, lbLab, reduceCtorEq] at h

theorem lb_wf : lbGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show lbPo a b → lbPo b c → lbPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ lbPo a a; cases a <;> decide
  rf_schreibt := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show lbMo a b → lbMo b c → lbMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ lbMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show lbMo a b ∨ lbMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, lbGraph, lbLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((lb_kein_rmw a) h)

abbrev lbIntern (a b : LbEv) : Prop :=
  (lbPo a b ∧ (lbLab a).ort = (lbLab b).ort) ∨ lbMo a b ∨ lbRf a b

theorem lb_intern {a b : LbEv} (h : lbGraph.internSchritt a b) : lbIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · obtain ⟨w', hr, hm, _⟩ := h
      revert hr hm
      show lbRf w' a → lbMo w' b → _
      cases w' <;> cases a <;> cases b <;> decide
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem lb_rang_intern_closed (a b : LbEv) (h : lbIntern a b) :
    (match a with | ix | iy => 0 | wX | wY => 1 | rX | rY => 2) <
      (match b with | ix | iy => 0 | wX | wY => 1 | rX | rY => 2) := by
  cases a <;> cases b <;> simp only [lbIntern, lbPo, lbMo, lbRf, lbLab] at h ⊢ <;> tauto

abbrev lbObs (a b : LbEv) : Prop :=
  (a = wX ∧ b = rX) ∨ (a = wY ∧ b = rY) ∨ (a = ix ∧ b = wX) ∨ (a = iy ∧ b = wY)

theorem lb_ob_schritt (mitDaten : Bool) {a b : LbEv} (h : lbGraph.obSchritt (lbZ mitDaten) a b) :
    mitDaten = true ∧ ((a = rX ∧ b = wY) ∨ (a = rY ∧ b = wX)) ∨ lbObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;>
        simp only [lbGraph, lbRf, lbZ, lbObs, Bool.false_eq_true, Bool.true_eq_false] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      obtain ⟨w', hr, hm, _⟩ := hrb
      revert hne hr hm
      cases a <;> cases b <;> cases w' <;>
        simp only [lbRf, lbMo, lbZ, lbObs] <;> decide
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;>
        simp only [lbGraph, lbMo, lbZ, lbObs] at hmo hne ⊢ <;> tauto
  · rcases h with hd | hd | hd | hd | hd | hd | hd
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
    · exact Or.inr (by cases a <;> cases b <;> simp only [lbZ] at hd <;> contradiction)
  · exact False.elim ((lb_kein_rmw a) h.1)
  · rcases h with h | h | h | h | h | h | h
    · obtain ⟨f, _, hf, _⟩ := h
      exact False.elim (by cases f <;> simp only [lbZ] at hf)
    · exact False.elim (by
        cases a <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, lbGraph, lbLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at h <;> decide)
    · exact False.elim (by
        obtain ⟨f, _, hf, _⟩ := h.2
        cases f <;> simp only [lbZ] at hf)
    · exact False.elim (by
        cases a <;> simp only [Graph.istAkquire, Graph.liest, Graph.modus, lbGraph, lbLab,
          Art.liest, Modus.stark, reduceCtorEq] at h <;> decide)
    · exact False.elim (by
        obtain ⟨f, _, hf, _, _⟩ := h.2
        cases f <;> simp only [lbZ] at hf)
    · exact False.elim (by
        cases b <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, lbGraph, lbLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at h <;> decide)
    · exact False.elim (by
        obtain ⟨x, _, hx, _⟩ := h
        cases x <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, lbGraph, lbLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at hx <;> decide)

def lbRang (a : LbEv) : Nat :=
  match a with | ix | iy => 0 | wX | wY => 1 | rX | rY => 2

theorem lb_rang_ob_closed (a b : LbEv) (h : lbObs a b) : lbRang a < lbRang b := by
  cases a <;> cases b <;> simp only [lbRang, lbObs] at h ⊢ <;> tauto

theorem lb_konsistent : (lbGraph.AArch64Konsistent (lbZ false)) where
  wf := lb_wf
  intern := azyklisch_von_rang lbRang (fun a b h => by
    exact (by cases a <;> cases b <;>
      simp only [lbRang, lbIntern, lbPo, lbMo, lbRf, lbLab] at h ⊢ <;> tauto) (lb_intern h))
  extern := azyklisch_von_rang lbRang (fun a b h => by
    exact (by cases a <;> cases b <;> simp only [lbRang, lbObs] at h ⊢ <;> tauto)
      (Or.resolve_right (lb_ob_schritt false h) (by decide)))
  atomar := by intro w u w' hrf hu; exact False.elim ((lb_kein_rmw u) hu)
  liest_vorher := by intro w u hrf hu; exact False.elim ((lb_kein_rmw u) hu)

theorem lb_vollstaendig : lbGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wX | wY => exact (hr : False).elim
  | rX => exact ⟨wX, Or.inl ⟨rfl, rfl⟩⟩
  | rY => exact ⟨wY, Or.inr ⟨rfl, rfl⟩⟩

/-- **LB is allowed on the published ARMv8 model.** -/
def LbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ rX wY rY wX : E, G.po rX wY ∧ G.rf wX rX ∧ G.po rY wX ∧ G.rf wY rY

theorem lb_erlaubt : LbErlaubtAussage := by
  refine ⟨LbEv, Bool, Nat, lbGraph, lbZ false, lb_konsistent, lb_vollstaendig, rX, wY, rY, wX, ?_, ?_, ?_, ?_⟩
  · show lbPo rX wY
    decide
  · show lbRf wX rX
    decide
  · show lbPo rY wX
    decide
  · show lbRf wY rY
    decide

/-- **LB with data dependencies from both loads to the other write is forbidden.** -/
def LbDatenVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ rX wY rY wX : E,
      Z.data rX wY ∧ Z.data rY wX ∧ G.rf wX rX ∧ G.rf wY rY ∧
        ¬ Z.gleich wX rX ∧ ¬ Z.gleich wY rY

theorem lb_daten_verboten : LbDatenVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, rX, wY, rY, wX, d₁, d₂, f₁, f₂, e₁, e₂⟩
  have o₁ : G.ob Z wX rX := ob_von_schritt (obs_von_rfe ⟨f₁, e₁⟩)
  have o₂ : G.ob Z rX wY := ob_von_schritt (dob_von_data d₁)
  have o₃ : G.ob Z wY rY := ob_von_schritt (obs_von_rfe ⟨f₂, e₂⟩)
  have o₄ : G.ob Z rY wX := ob_von_schritt (dob_von_data d₂)
  exact hk.extern wX (ob_trans (ob_trans (ob_trans o₁ o₂) o₃) o₄)

end Gabbro.Core.Speicher
