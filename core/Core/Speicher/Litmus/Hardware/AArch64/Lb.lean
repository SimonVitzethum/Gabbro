/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Lb.lean
  Subject:   LOAD BUFFERING as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018).
             `r1 := x; y := 1 ‖ r2 := y; x := 1` with `r1 = r2 = 1` is ALLOWED on the published
             ARMv8 model (the internal visibility axiom only orders same-location program order);
             with a data dependency from each load to the other thread's write it is FORBIDDEN,
             because `a64dob` then includes `data`.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

inductive a64LbEv where
  | ix | iy | rX | wY | rY | wX
  deriving DecidableEq, Repr

open a64LbEv

def a64lbLab : a64LbEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | rX => ⟨.lesen, false, .rlx, 1, 0⟩
  | wY => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rY => ⟨.lesen, true, .rlx, 1, 0⟩
  | wX => ⟨.schreiben, false, .rlx, 0, 1⟩

abbrev a64lbPo (a b : a64LbEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = rX ∧ b = wY) ∨ (a = rY ∧ b = wX)

abbrev a64lbRf (a b : a64LbEv) : Prop := (a = wX ∧ b = rX) ∨ (a = wY ∧ b = rY)

abbrev a64lbMo (a b : a64LbEv) : Prop := (a = ix ∧ b = wX) ∨ (a = iy ∧ b = wY)

def a64lbGraph : Graph a64LbEv Bool Nat := ⟨a64lbLab, a64lbPo, a64lbRf, a64lbMo⟩

/-- Thread 0 reads `x` then writes `y`; thread 1 reads `y` then writes `x`. -/
def a64lbZ (mitDaten : Bool) : a64Zusatz a64LbEv where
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
  q _ := False

theorem a64lb_kein_rmw (u : a64LbEv) : ¬ a64lbGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, a64lbGraph, a64lbLab, reduceCtorEq] at h

theorem a64lb_wf : a64lbGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show a64lbPo a b → a64lbPo b c → a64lbPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ a64lbPo a a; cases a <;> decide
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
    show a64lbMo a b → a64lbMo b c → a64lbMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ a64lbMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show a64lbMo a b ∨ a64lbMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, a64lbGraph, a64lbLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((a64lb_kein_rmw a) h)

abbrev a64lbIntern (a b : a64LbEv) : Prop :=
  (a64lbPo a b ∧ (a64lbLab a).ort = (a64lbLab b).ort) ∨ a64lbMo a b ∨ a64lbRf a b

theorem a64lb_intern {a b : a64LbEv} (h : a64lbGraph.a64internSchritt a b) : a64lbIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · obtain ⟨w', hr, hm, _⟩ := h
      revert hr hm
      show a64lbRf w' a → a64lbMo w' b → _
      cases w' <;> cases a <;> cases b <;> decide
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

abbrev a64lbObs (a b : a64LbEv) : Prop :=
  (a = wX ∧ b = rX) ∨ (a = wY ∧ b = rY) ∨ (a = ix ∧ b = wX) ∨ (a = iy ∧ b = wY)

def a64lbRang (a : a64LbEv) : Nat :=
  match a with | ix | iy => 0 | wX | wY => 1 | rX | rY => 2

theorem a64lb_kein_rb (r w : a64LbEv) : ¬ a64lbGraph.rb r w := by
  rintro ⟨w', hr, hm, _⟩
  revert hr hm
  show a64lbRf w' r → a64lbMo w' w → False
  cases w' <;> cases r <;> cases w <;> decide

theorem a64lb_kein_freigabe (a : a64LbEv) : ¬ a64lbGraph.a64istFreigabe a := by
  cases a <;> simp only [Graph.a64istFreigabe, Graph.schreibt, Graph.modus, a64lbGraph, a64lbLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem a64lb_kein_akquire (a : a64LbEv) : ¬ a64lbGraph.a64istAkquire a := by
  cases a <;> simp only [Graph.a64istAkquire, Graph.liest, Graph.modus, a64lbGraph, a64lbLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem a64lb_data_false (a b : a64LbEv) : ¬ (a64lbZ false).data a b := by
  simp only [a64lbZ, Bool.false_eq_true, false_and]
  decide

theorem a64lb_kein_dob_false (a b : a64LbEv) : ¬ a64lbGraph.a64dob (a64lbZ false) a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · exact h
  · exact (a64lb_data_false a b) h
  · exact h.1
  · obtain ⟨x, hx, _, _, _⟩ := h
    rcases hx with hx | ⟨y, hy, _⟩
    · exact hx
    · exact hy
  · obtain ⟨x, hx, _, _⟩ := h
    exact hx
  · obtain ⟨x, hx, _⟩ := h
    rcases hx with hx | hx
    · exact hx
    · exact (a64lb_data_false a x) hx
  · obtain ⟨x, hx, _⟩ := h
    rcases hx with hx | hx
    · exact hx
    · exact (a64lb_data_false a x) hx

theorem a64lb_kein_bob_false (a b : a64LbEv) : ¬ a64lbGraph.a64bob (a64lbZ false) a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64lb_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64lb_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64lb_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64lb_kein_freigabe x) hx

theorem a64lb_ob_schritt_false {a b : a64LbEv} (h : a64lbGraph.a64obSchritt (a64lbZ false) a b) : a64lbObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;> simp only [a64lbGraph, a64lbRf, a64lbZ, a64lbObs] at hrf hne ⊢ <;> tauto
    · exact False.elim ((a64lb_kein_rb a b) h.1)
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;> simp only [a64lbGraph, a64lbMo, a64lbZ, a64lbObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((a64lb_kein_dob_false a b) h)
  · exact False.elim ((a64lb_kein_rmw a) h.1)
  · exact False.elim ((a64lb_kein_bob_false a b) h)

theorem a64lb_rang_intern_closed (a b : a64LbEv) (h : a64lbIntern a b) : a64lbRang a < a64lbRang b := by
  cases a <;> cases b <;> simp only [a64lbRang, a64lbIntern, a64lbPo, a64lbMo, a64lbRf, a64lbLab] at h ⊢ <;> tauto

theorem a64lb_rang_intern (a b : a64LbEv) (h : a64lbGraph.a64internSchritt a b) : a64lbRang a < a64lbRang b :=
  a64lb_rang_intern_closed a b (a64lb_intern h)

theorem a64lb_rang_ob_closed (a b : a64LbEv) (h : a64lbObs a b) : a64lbRang a < a64lbRang b := by
  cases a <;> cases b <;> simp only [a64lbRang, a64lbObs] at h ⊢ <;> tauto

theorem a64lb_rang_ob (a b : a64LbEv) (h : a64lbGraph.a64obSchritt (a64lbZ false) a b) : a64lbRang a < a64lbRang b :=
  a64lb_rang_ob_closed a b (a64lb_ob_schritt_false h)

theorem a64lb_konsistent : a64lbGraph.a64AArch64Konsistent (a64lbZ false) :=
  a64aarch64_konsistent_von_rang a64lb_wf a64lbRang a64lb_rang_intern a64lbRang a64lb_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64lb_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64lb_kein_rmw u) hu))

theorem a64lb_vollstaendig : a64lbGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wX | wY => exact (hr : False).elim
  | rX => exact ⟨wX, Or.inl ⟨rfl, rfl⟩⟩
  | rY => exact ⟨wY, Or.inr ⟨rfl, rfl⟩⟩

/-- **LB is allowed on the published ARMv8 model.** -/
def a64LbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ rX wY rY wX : E, G.po rX wY ∧ G.rf wX rX ∧ G.po rY wX ∧ G.rf wY rY

theorem a64lb_erlaubt : a64LbErlaubtAussage := by
  refine ⟨a64LbEv, Bool, Nat, a64lbGraph, a64lbZ false, a64lb_konsistent, a64lb_vollstaendig, rX, wY, rY, wX, ?_, ?_, ?_, ?_⟩
  · show a64lbPo rX wY
    decide
  · show a64lbRf wX rX
    decide
  · show a64lbPo rY wX
    decide
  · show a64lbRf wY rY
    decide

/-- **LB with data dependencies from both loads to the other write is forbidden.** -/
def a64LbDatenVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ rX wY rY wX : E,
      Z.data rX wY ∧ Z.data rY wX ∧ G.rf wX rX ∧ G.rf wY rY ∧
        ¬ Z.gleich wX rX ∧ ¬ Z.gleich wY rY

theorem a64lb_daten_verboten : a64LbDatenVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, rX, wY, rY, wX, d₁, d₂, f₁, f₂, e₁, e₂⟩
  have o₁ : G.a64ob Z wX rX := a64ob_von_schritt (a64obs_von_rfe ⟨f₁, e₁⟩)
  have o₂ : G.a64ob Z rX wY := a64ob_von_schritt (a64dob_von_data d₁)
  have o₃ : G.a64ob Z wY rY := a64ob_von_schritt (a64obs_von_rfe ⟨f₂, e₂⟩)
  have o₄ : G.a64ob Z rY wX := a64ob_von_schritt (a64dob_von_data d₂)
  exact hk.extern wX (a64ob_trans (a64ob_trans (a64ob_trans o₁ o₂) o₃) o₄)

end Gabbro.Core.Speicher
