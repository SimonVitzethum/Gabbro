/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Iriw.lean
  Subject:   IRIW as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018). Independent
             reads of independent writes may disagree on the order of the writes (ALLOWED); with
             a full dmb between the two reads of each reader the disagreement is FORBIDDEN.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

inductive a64IriwEv where
  | ix | iy | wx | wy | r1x | r1y | r2y | r2x
  deriving DecidableEq, Repr

open a64IriwEv

def a64irLab : a64IriwEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | r1x => ⟨.lesen, false, .rlx, 1, 0⟩
  | r1y => ⟨.lesen, true, .rlx, 0, 0⟩
  | r2y => ⟨.lesen, true, .rlx, 1, 0⟩
  | r2x => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev a64irPo (a b : a64IriwEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = r1x ∧ b = r1y) ∨ (a = r2y ∧ b = r2x)

abbrev a64irRf (a b : a64IriwEv) : Prop :=
  (a = wx ∧ b = r1x) ∨ (a = iy ∧ b = r1y) ∨ (a = wy ∧ b = r2y) ∨ (a = ix ∧ b = r2x)

abbrev a64irMo (a b : a64IriwEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

def a64irGraph : Graph a64IriwEv Bool Nat := ⟨a64irLab, a64irPo, a64irRf, a64irMo⟩

def a64irZ : a64Zusatz a64IriwEv where
  gleich a b :=
    ((a = ix ∨ a = iy) ∧ (b = ix ∨ b = iy)) ∨
      ((a = wx) ∧ (b = wx)) ∨ ((a = wy) ∧ (b = wy)) ∨
      ((a = r1x ∨ a = r1y) ∧ (b = r1x ∨ b = r1y)) ∨
      ((a = r2y ∨ a = r2x) ∧ (b = r2y ∨ b = r2x))
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False
  q _ := False

theorem a64ir_kein_rmw (u : a64IriwEv) : ¬ a64irGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, a64irGraph, a64irLab, reduceCtorEq] at h

theorem a64ir_wf : a64irGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show a64irPo a b → a64irPo b c → a64irPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ a64irPo a a; cases a <;> decide
  rf_schreibt := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
      first | exact h1.symm | exact absurd h2 (by decide)
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show a64irMo a b → a64irMo b c → a64irMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ a64irMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show a64irMo a b ∨ a64irMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, a64irGraph, a64irLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((a64ir_kein_rmw a) h)

abbrev a64irRbClosed (r w : a64IriwEv) : Prop := (r = r1y ∧ w = wy) ∨ (r = r2x ∧ w = wx)

theorem a64ir_rb {r w : a64IriwEv} (h : a64irGraph.rb r w) : a64irRbClosed r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show a64irRf w' r → a64irMo w' w → _
  cases w' <;> cases r <;> cases w <;> simp only [a64irRf, a64irMo] <;> decide

abbrev a64irIntern (a b : a64IriwEv) : Prop :=
  (a64irPo a b ∧ (a64irLab a).ort = (a64irLab b).ort) ∨ a64irRbClosed a b ∨ a64irMo a b ∨ a64irRf a b

theorem a64ir_intern {a b : a64IriwEv} (h : a64irGraph.a64internSchritt a b) : a64irIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (a64ir_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev a64irObs (a b : a64IriwEv) : Prop :=
  (a = wx ∧ b = r1x) ∨ (a = iy ∧ b = r1y) ∨ (a = wy ∧ b = r2y) ∨ (a = ix ∧ b = r2x) ∨
    (a = r1y ∧ b = wy) ∨ (a = r2x ∧ b = wx) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

theorem a64ir_kein_freigabe (a : a64IriwEv) : ¬ a64irGraph.a64istFreigabe a := by
  cases a <;> simp only [Graph.a64istFreigabe, Graph.schreibt, Graph.modus, a64irGraph, a64irLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem a64ir_kein_akquire (a : a64IriwEv) : ¬ a64irGraph.a64istAkquire a := by
  cases a <;> simp only [Graph.a64istAkquire, Graph.liest, Graph.modus, a64irGraph, a64irLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem a64ir_kein_dob (a b : a64IriwEv) : ¬ a64irGraph.a64dob a64irZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · exact h
  · exact h
  · exact h.1
  · obtain ⟨x, hx, _, _, _⟩ := h
    rcases hx with hx | ⟨y, hy, _⟩
    · exact hx
    · exact hy
  · obtain ⟨x, hx, _, _⟩ := h
    exact hx
  · obtain ⟨x, hx, _⟩ := h
    rcases hx with hx | hx <;> exact hx
  · obtain ⟨x, hx, _⟩ := h
    rcases hx with hx | hx <;> exact hx

theorem a64ir_kein_bob (a b : a64IriwEv) : ¬ a64irGraph.a64bob a64irZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64ir_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64ir_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64ir_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64ir_kein_freigabe x) hx

theorem a64ir_obs_rfe {a b : a64IriwEv} (h : a64irGraph.a64rfe a64irZ a b) : a64irObs a b := by
  rcases h with ⟨hrf, _⟩
  rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem a64ir_obs_fre {a b : a64IriwEv} (h : a64irGraph.a64fre a64irZ a b) : a64irObs a b := by
  rcases h with ⟨hrb, _⟩
  have hb := a64ir_rb hrb
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

theorem a64ir_obs_coe {a b : a64IriwEv} (h : a64irGraph.a64coe a64irZ a b) : a64irObs a b := by
  rcases h with ⟨hmo, _⟩
  rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))

theorem a64ir_obs_schritt {a b : a64IriwEv} (h : a64irGraph.a64obs a64irZ a b) : a64irObs a b := by
  rcases h with h | h | h
  · exact a64ir_obs_rfe h
  · exact a64ir_obs_fre h
  · exact a64ir_obs_coe h

theorem a64ir_ob_schritt {a b : a64IriwEv} (h : a64irGraph.a64obSchritt a64irZ a b) : a64irObs a b := by
  rcases h with h | h | h | h
  · exact a64ir_obs_schritt h
  · exact False.elim ((a64ir_kein_dob a b) h)
  · exact False.elim ((a64ir_kein_rmw a) h.1)
  · exact False.elim ((a64ir_kein_bob a b) h)

def a64irRang (a : a64IriwEv) : Nat :=
  match a with
  | ix | iy => 0 | r2x | r1y => 1 | wx | wy => 2 | r2y | r1x => 3

theorem a64ir_rang_intern_closed (a b : a64IriwEv) (h : a64irIntern a b) : a64irRang a < a64irRang b := by
  cases a <;> cases b <;> simp only [a64irRang, a64irIntern, a64irPo, a64irRbClosed, a64irMo, a64irRf, a64irLab] at h ⊢ <;> tauto

theorem a64ir_rang_intern (a b : a64IriwEv) (h : a64irGraph.a64internSchritt a b) : a64irRang a < a64irRang b :=
  a64ir_rang_intern_closed a b (a64ir_intern h)

theorem a64ir_rang_ob_closed (a b : a64IriwEv) (h : a64irObs a b) : a64irRang a < a64irRang b := by
  cases a <;> cases b <;> simp only [a64irRang, a64irObs] at h ⊢ <;> tauto

theorem a64ir_rang_ob (a b : a64IriwEv) (h : a64irGraph.a64obSchritt a64irZ a b) : a64irRang a < a64irRang b :=
  a64ir_rang_ob_closed a b (a64ir_ob_schritt h)

theorem a64ir_konsistent : a64irGraph.a64AArch64Konsistent a64irZ :=
  a64aarch64_konsistent_von_rang a64ir_wf a64irRang a64ir_rang_intern a64irRang a64ir_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64ir_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64ir_kein_rmw u) hu))

theorem a64ir_vollstaendig : a64irGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wx | wy => exact (hr : False).elim
  | r1x => exact ⟨wx, Or.inl ⟨rfl, rfl⟩⟩
  | r1y => exact ⟨iy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | r2y => exact ⟨wy, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | r2x => exact ⟨ix, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- **IRIW is allowed on the published ARMv8 model.** -/
def a64IriwErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wx wy r1x r1y r2y r2x : E,
        G.rf wx r1x ∧ G.po r1x r1y ∧ G.rb r1y wy ∧
          G.rf wy r2y ∧ G.po r2y r2x ∧ G.rb r2x wx

theorem a64iriw_erlaubt : a64IriwErlaubtAussage := by
  refine ⟨a64IriwEv, Bool, Nat, a64irGraph, a64irZ, a64ir_konsistent, a64ir_vollstaendig,
    wx, wy, r1x, r1y, r2y, r2x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show a64irRf wx r1x
    decide
  · show a64irPo r1x r1y
    decide
  · exact ⟨iy, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨rfl, rfl⟩, by decide⟩
  · show a64irRf wy r2y
    decide
  · show a64irPo r2y r2x
    decide
  · exact ⟨ix, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **IRIW with a full dmb between the two reads of each reader is forbidden.** -/
def a64IriwDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wx wy r1x r1y r2y r2x d₁ d₂ : E,
      G.rf wx r1x ∧ ∃ f₁, G.po r1x f₁ ∧ Z.dmbVoll f₁ ∧ G.po f₁ r1y ∧
      G.rf wy r2y ∧ ∃ f₂, G.po r2y f₂ ∧ Z.dmbVoll f₂ ∧ G.po f₂ r2x ∧
      G.rb r1y wy ∧ G.rb r2x wx ∧
      ¬ Z.gleich wx r1x ∧ ¬ Z.gleich wy r2y ∧
      ¬ Z.gleich r1y wy ∧ ¬ Z.gleich r2x wx

theorem a64iriw_dmb_verboten : a64IriwDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, wy, r1x, r1y, r2y, r2x, d₁, d₂,
    f₁x, f₁, p₁, hd₁, p₁', f₂y, f₂, p₂, hd₂, p₂', rb₁, rb₂, e₁, e₂, e₃, e₄⟩
  have o₁ : G.a64ob Z wx r1x := a64ob_von_schritt (a64obs_von_rfe ⟨f₁x, e₁⟩)
  have o₂ : G.a64ob Z r1x r1y := a64ob_von_schritt (a64bob_von_dmb_voll ⟨f₁, p₁, hd₁, p₁'⟩)
  have o₃ : G.a64ob Z r1y wy := a64ob_von_schritt (a64obs_von_fre ⟨rb₁, e₃⟩)
  have o₄ : G.a64ob Z wy r2y := a64ob_von_schritt (a64obs_von_rfe ⟨f₂y, e₂⟩)
  have o₅ : G.a64ob Z r2y r2x := a64ob_von_schritt (a64bob_von_dmb_voll ⟨f₂, p₂, hd₂, p₂'⟩)
  have o₆ : G.a64ob Z r2x wx := a64ob_von_schritt (a64obs_von_fre ⟨rb₂, e₄⟩)
  exact hk.extern wx (a64ob_trans (a64ob_trans (a64ob_trans (a64ob_trans (a64ob_trans o₁ o₂) o₃) o₄) o₅) o₆)

end Gabbro.Core.Speicher
