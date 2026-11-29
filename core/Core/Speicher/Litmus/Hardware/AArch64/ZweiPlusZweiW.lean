/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/ZweiPlusZweiW.lean
  Subject:   2+2W as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018).
             `x := 1; y := 2 ‖ y := 1; x := 2` with final x = 1 and y = 1 is ALLOWED with plain
             stores and FORBIDDEN with dmb ishst between the two stores of each thread.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

inductive Zp2wEv where
  | ix | iy | wx1 | wy2 | wy1 | wx2
  deriving DecidableEq, Repr

open Zp2wEv

def zp2wLab : Zp2wEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy2 => ⟨.schreiben, true, .rlx, 0, 2⟩
  | wy1 => ⟨.schreiben, true, .rlx, 0, 1⟩
  | wx2 => ⟨.schreiben, false, .rlx, 0, 2⟩

abbrev zp2wPo (a b : Zp2wEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = wx1 ∧ b = wy2) ∨ (a = wy1 ∧ b = wx2)

abbrev zp2wMo (a b : Zp2wEv) : Prop :=
  (a = ix ∧ (b = wx2 ∨ b = wx1)) ∨ (a = wx2 ∧ b = wx1) ∨
    (a = iy ∧ (b = wy2 ∨ b = wy1)) ∨ (a = wy2 ∧ b = wy1)

def zp2wGraph : Graph Zp2wEv Bool Nat :=
  ⟨zp2wLab, zp2wPo, fun _ _ => False, zp2wMo⟩

def zp2wZ : Zusatz Zp2wEv where
  gleich a b :=
    ((a = ix ∨ a = iy ∨ a = wx1 ∨ a = wy2) ∧ (b = ix ∨ b = iy ∨ b = wx1 ∨ b = wy2)) ∨
      ((a = wy1 ∨ a = wx2) ∧ (b = wy1 ∨ b = wx2))
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False

theorem zp2w_kein_rmw (u : Zp2wEv) : ¬ zp2wGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, zp2wGraph, zp2wLab, reduceCtorEq] at h

theorem zp2w_wf : zp2wGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show zp2wPo a b → zp2wPo b c → zp2wPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ zp2wPo a a; cases a <;> decide
  rf_schreibt := by intro w r h; exact False.elim h
  rf_liest := by intro w r h; exact False.elim h
  rf_ort := by intro w r h; exact False.elim h
  rf_wert := by intro w r h; exact False.elim h
  rf_eindeutig := by intro w w' r h; exact False.elim h
  mo_schreibt := by
    rintro a b (⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩)
    · rcases h with rfl | rfl <;> exact ⟨trivial, trivial⟩
    all_goals exact ⟨trivial, trivial⟩
  mo_ort := by
    rintro a b (⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩)
    · rcases h with rfl | rfl <;> rfl
    all_goals rfl
  mo_trans := by
    intro a b c
    show zp2wMo a b → zp2wMo b c → zp2wMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ zp2wMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show zp2wMo a b ∨ zp2wMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, zp2wGraph, zp2wLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((zp2w_kein_rmw a) h)

abbrev zp2wIntern (a b : Zp2wEv) : Prop := (zp2wPo a b ∧ (zp2wLab a).ort = (zp2wLab b).ort) ∨ zp2wMo a b

theorem zp2w_intern {a b : Zp2wEv} (h : zp2wGraph.internSchritt a b) : zp2wIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exfalso
      obtain ⟨w', hr, hm, _⟩ := h
      exact hr
    · exact Or.inr h
  · exfalso
    exact h

abbrev zp2wObs (a b : Zp2wEv) : Prop :=
  (a = ix ∧ b = wx2) ∨ (a = wx2 ∧ b = wx1) ∨ (a = ix ∧ b = wx1) ∨
    (a = iy ∧ b = wy2) ∨ (a = wy2 ∧ b = wy1) ∨ (a = iy ∧ b = wy1)

theorem zp2w_obs_coe {a b : Zp2wEv} (h : zp2wGraph.coe zp2wZ a b) : zp2wObs a b := by
  rcases h with ⟨hmo, _⟩
  rcases hmo with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · rcases h with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rcases h with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

theorem zp2w_ob_schritt {a b : Zp2wEv} (h : zp2wGraph.obSchritt zp2wZ a b) : zp2wObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, _⟩
      exact False.elim hrf
    · rcases h with ⟨hrb, _⟩
      obtain ⟨w', hr, hm, _⟩ := hrb
      exact False.elim hr
    · exact zp2w_obs_coe h
  · rcases h with h | h | h | h | h | h | h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h.1
    · obtain ⟨x, hx, _, _, _⟩ := h
      rcases hx with hx | ⟨y, hy, _⟩
      · exact False.elim hx
      · exact False.elim hy
    · obtain ⟨x, hx, _, _⟩ := h
      exact False.elim hx
    · obtain ⟨x, hx, _⟩ := h
      rcases hx with hx | hx <;> exact False.elim hx
    · obtain ⟨x, hx, _⟩ := h
      rcases hx with hx | hx <;> exact False.elim hx
  · exact False.elim ((zp2w_kein_rmw a) h.1)
  · rcases h with h | h | h | h | h | h | h
    · obtain ⟨f, _, hf, _⟩ := h
      exact False.elim hf
    · exact False.elim (by
        cases a <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, zp2wGraph, zp2wLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at h ⊢ <;> decide)
    · obtain ⟨f, _, hf, _⟩ := h.2
      exact False.elim hf
    · exact False.elim (by
        cases a <;> simp only [Graph.istAkquire, Graph.liest, Graph.modus, zp2wGraph, zp2wLab,
          Art.liest, Modus.stark, reduceCtorEq] at h ⊢ <;> decide)
    · obtain ⟨f, _, hf, _, _⟩ := h.2
      exact False.elim hf
    · exact False.elim (by
        cases b <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, zp2wGraph, zp2wLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at h ⊢ <;> decide)
    · obtain ⟨x, _, hx, _⟩ := h
      exact False.elim (by
        cases x <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, zp2wGraph, zp2wLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at hx ⊢ <;> decide)

def zp2wRang (a : Zp2wEv) : Nat :=
  match a with | ix | iy => 0 | wx2 | wy2 => 1 | wx1 | wy1 => 2

theorem zp2w_rang_intern_closed (a b : Zp2wEv) (h : zp2wIntern a b) : zp2wRang a < zp2wRang b := by
  cases a <;> cases b <;>
    simp only [zp2wRang, zp2wIntern, zp2wPo, zp2wMo, zp2wLab] at h ⊢ <;> tauto

theorem zp2w_rang_intern (a b : Zp2wEv) (h : zp2wGraph.internSchritt a b) : zp2wRang a < zp2wRang b :=
  zp2w_rang_intern_closed a b (zp2w_intern h)

theorem zp2w_rang_ob_closed (a b : Zp2wEv) (h : zp2wObs a b) : zp2wRang a < zp2wRang b := by
  cases a <;> cases b <;> simp only [zp2wRang, zp2wObs] at h ⊢ <;> tauto

theorem zp2w_rang_ob (a b : Zp2wEv) (h : zp2wGraph.obSchritt zp2wZ a b) : zp2wRang a < zp2wRang b :=
  zp2w_rang_ob_closed a b (zp2w_ob_schritt h)

theorem zp2w_konsistent : zp2wGraph.AArch64Konsistent zp2wZ :=
  aarch64_konsistent_von_rang zp2w_wf zp2wRang zp2w_rang_intern zp2wRang zp2w_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((zp2w_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((zp2w_kein_rmw u) hu))

/-- **2+2W is allowed with plain stores.** -/
def Zp2wErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧
      ∃ wx1 wy2 wy1 wx2 : E,
        G.po wx1 wy2 ∧ G.po wy1 wx2 ∧ G.mo wx2 wx1 ∧ G.mo wy2 wy1

theorem zp2w_erlaubt : Zp2wErlaubtAussage := by
  refine ⟨Zp2wEv, Bool, Nat, zp2wGraph, zp2wZ, zp2w_konsistent, wx1, wy2, wy1, wx2, ?_, ?_, ?_, ?_⟩
  · show zp2wPo wx1 wy2
    decide
  · show zp2wPo wy1 wx2
    decide
  · show zp2wMo wx2 wx1
    decide
  · show zp2wMo wy2 wy1
    decide

/-- **2+2W with dmb ishst between the two stores of each thread is forbidden.** -/
def Zp2wDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wx1 wy2 wy1 wx2 f₁ f₂ : E,
      G.schreibt wx1 ∧ G.po wx1 f₁ ∧ Z.dmbSchreibe f₁ ∧ G.po f₁ wy2 ∧ G.schreibt wy2 ∧
        G.schreibt wy1 ∧ G.po wy1 f₂ ∧ Z.dmbSchreibe f₂ ∧ G.po f₂ wx2 ∧ G.schreibt wx2 ∧
        G.mo wx2 wx1 ∧ G.mo wy2 wy1 ∧
        ¬ Z.gleich wx2 wx1 ∧ ¬ Z.gleich wy2 wy1

theorem zp2w_dmb_verboten : Zp2wDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx1, wy2, wy1, wx2, f₁, f₂,
    sw1, p₁, hd₁, p₁', sw2, swy1, p₂, hd₂, p₂', swx2, m₁, m₂, e₁, e₂⟩
  have o₁ : G.ob Z wx2 wx1 := ob_von_schritt (obs_von_coe ⟨m₁, e₁⟩)
  have o₂ : G.ob Z wx1 wy2 := ob_von_schritt (bob_von_dmb_st ⟨sw1, f₁, p₁, hd₁, p₁', sw2⟩)
  have o₃ : G.ob Z wy2 wy1 := ob_von_schritt (obs_von_coe ⟨m₂, e₂⟩)
  have o₄ : G.ob Z wy1 wx2 := ob_von_schritt (bob_von_dmb_st ⟨swy1, f₂, p₂, hd₂, p₂', swx2⟩)
  exact hk.extern wx2 (ob_trans (ob_trans (ob_trans o₁ o₂) o₃) o₄)

end Gabbro.Core.Speicher
