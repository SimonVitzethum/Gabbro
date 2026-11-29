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

inductive IriwEv where
  | ix | iy | wx | wy | r1x | r1y | r2y | r2x
  deriving DecidableEq, Repr

open IriwEv

def irLab : IriwEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | r1x => ⟨.lesen, false, .rlx, 1, 0⟩
  | r1y => ⟨.lesen, true, .rlx, 0, 0⟩
  | r2y => ⟨.lesen, true, .rlx, 1, 0⟩
  | r2x => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev irPo (a b : IriwEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = r1x ∧ b = r1y) ∨ (a = r2y ∧ b = r2x)

def irRf (a b : IriwEv) : Prop :=
  match b with
  | r1x => a = wx
  | r1y => a = iy
  | r2y => a = wy
  | r2x => a = ix
  | _ => False

def irMo (a b : IriwEv) : Prop :=
  match a with
  | ix => b = wx
  | iy => b = wy
  | _ => False

def irGraph : Graph IriwEv Bool Nat := ⟨irLab, irPo, irRf, irMo⟩

def irZ : Zusatz IriwEv where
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

theorem ir_kein_rmw (u : IriwEv) : ¬ irGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, irGraph, irLab, reduceCtorEq] at h

theorem ir_wf : irGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show irPo a b → irPo b c → irPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ irPo a a; cases a <;> decide
  rf_schreibt := by
    intro w r h
    cases r <;> simp only [irGraph, irRf, Graph.schreibt, irLab, Art.schreibt] at h ⊢
    · subst w; exact trivial
    · subst w; exact trivial
    · subst w; exact trivial
    · subst w; exact trivial
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  rf_liest := by
    intro w r h
    cases r <;> simp only [irGraph, irRf, Graph.liest, irLab, Art.liest] at h ⊢
    · subst w; exact trivial
    · subst w; exact trivial
    · subst w; exact trivial
    · subst w; exact trivial
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  rf_ort := by
    intro w r h
    cases r <;> simp only [irGraph, irRf, Graph.ort, irLab] at h ⊢
    · subst w; rfl
    · subst w; rfl
    · subst w; rfl
    · subst w; rfl
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  rf_wert := by
    intro w r h
    cases r <;> simp only [irGraph, irRf, irLab] at h ⊢
    · subst w; rfl
    · subst w; rfl
    · subst w; rfl
    · subst w; rfl
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  rf_eindeutig := by
    intro w w' r h h'
    cases r <;> simp only [irGraph, irRf] at h h' ⊢
    · exact h.trans h'.symm
    · exact h.trans h'.symm
    · exact h.trans h'.symm
    · exact h.trans h'.symm
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  mo_schreibt := by
    intro a b h
    cases a <;> simp only [irGraph, irMo, Graph.schreibt, irLab, Art.schreibt] at h ⊢
    · subst b; exact ⟨trivial, trivial⟩
    · subst b; exact ⟨trivial, trivial⟩
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  mo_ort := by
    intro a b h
    cases a <;> simp only [irGraph, irMo, Graph.ort, irLab] at h ⊢
    · subst b; rfl
    · subst b; rfl
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h
  mo_trans := by
    intro a b c
    show irMo a b → irMo b c → irMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ irMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show irMo a b ∨ irMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, irGraph, irLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((ir_kein_rmw a) h)

abbrev irRbClosed (r w : IriwEv) : Prop := (r = r1y ∧ w = wy) ∨ (r = r2x ∧ w = wx)

theorem ir_rb {r w : IriwEv} (h : irGraph.rb r w) : irRbClosed r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show irRf w' r → irMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev irIntern (a b : IriwEv) : Prop :=
  (irPo a b ∧ (irLab a).ort = (irLab b).ort) ∨ irRbClosed a b ∨ irMo a b ∨ irRf a b

theorem ir_intern {a b : IriwEv} (h : irGraph.internSchritt a b) : irIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (ir_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev irObs (a b : IriwEv) : Prop :=
  (a = wx ∧ b = r1x) ∨ (a = iy ∧ b = r1y) ∨ (a = wy ∧ b = r2y) ∨ (a = ix ∧ b = r2x) ∨
    (a = r1y ∧ b = wy) ∨ (a = r2x ∧ b = wx) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

theorem ir_kein_freigabe (a : IriwEv) : ¬ irGraph.istFreigabe a := by
  cases a <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, irGraph, irLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem ir_kein_akquire (a : IriwEv) : ¬ irGraph.istAkquire a := by
  cases a <;> simp only [Graph.istAkquire, Graph.liest, Graph.modus, irGraph, irLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem ir_kein_dob (a b : IriwEv) : ¬ irGraph.dob irZ a b := by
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

theorem ir_kein_bob (a b : IriwEv) : ¬ irGraph.bob irZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (ir_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · exact (ir_kein_akquire a) h.1
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (ir_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (ir_kein_freigabe x) hx

theorem ir_ob_schritt {a b : IriwEv} (h : irGraph.obSchritt irZ a b) : irObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;> simp only [irGraph, irRf, irZ, irObs] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      have hb := ir_rb hrb
      cases a <;> cases b <;> simp only [irRbClosed, irZ, irObs] at hb hne ⊢ <;> tauto
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;> simp only [irGraph, irMo, irZ, irObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((ir_kein_dob a b) h)
  · exact False.elim ((ir_kein_rmw a) h.1)
  · exact False.elim ((ir_kein_bob a b) h)

def irRang (a : IriwEv) : Nat :=
  match a with
  | ix | iy => 0 | r2x | r1y => 1 | wx | wy => 2 | r2y | r1x => 3

theorem ir_rang_intern_closed (a b : IriwEv) (h : irIntern a b) : irRang a < irRang b := by
  cases a <;> cases b <;> simp only [irRang, irIntern, irPo, irRbClosed, irMo, irRf, irLab] at h ⊢ <;> tauto

theorem ir_rang_intern (a b : IriwEv) (h : irGraph.internSchritt a b) : irRang a < irRang b :=
  ir_rang_intern_closed a b (ir_intern h)

theorem ir_rang_ob_closed (a b : IriwEv) (h : irObs a b) : irRang a < irRang b := by
  cases a <;> cases b <;> simp only [irRang, irObs] at h ⊢ <;> tauto

theorem ir_rang_ob (a b : IriwEv) (h : irGraph.obSchritt irZ a b) : irRang a < irRang b :=
  ir_rang_ob_closed a b (ir_ob_schritt h)

theorem ir_konsistent : irGraph.AArch64Konsistent irZ :=
  aarch64_konsistent_von_rang ir_wf irRang ir_rang_intern irRang ir_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((ir_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((ir_kein_rmw u) hu))

theorem ir_vollstaendig : irGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wx | wy => exact (hr : False).elim
  | r1x => exact ⟨wx, Or.inl ⟨rfl, rfl⟩⟩
  | r1y => exact ⟨iy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | r2y => exact ⟨wy, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  | r2x => exact ⟨ix, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

/-- **IRIW is allowed on the published ARMv8 model.** -/
def IriwErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wx wy r1x r1y r2y r2x : E,
        G.rf wx r1x ∧ G.po r1x r1y ∧ G.rb r1y wy ∧
          G.rf wy r2y ∧ G.po r2y r2x ∧ G.rb r2x wx

theorem iriw_erlaubt : IriwErlaubtAussage := by
  refine ⟨IriwEv, Bool, Nat, irGraph, irZ, ir_konsistent, ir_vollstaendig,
    wx, wy, r1x, r1y, r2y, r2x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show irRf wx r1x
    decide
  · show irPo r1x r1y
    decide
  · exact ⟨iy, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr ⟨rfl, rfl⟩, by decide⟩
  · show irRf wy r2y
    decide
  · show irPo r2y r2x
    decide
  · exact ⟨ix, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **IRIW with a full dmb between the two reads of each reader is forbidden.** -/
def IriwDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wx wy r1x r1y r2y r2x d₁ d₂ : E,
      G.rf wx r1x ∧ ∃ f₁, G.po r1x f₁ ∧ Z.dmbVoll f₁ ∧ G.po f₁ r1y ∧
      G.rf wy r2y ∧ ∃ f₂, G.po r2y f₂ ∧ Z.dmbVoll f₂ ∧ G.po f₂ r2x ∧
      G.rb r1y wy ∧ G.rb r2x wx ∧
      ¬ Z.gleich wx r1x ∧ ¬ Z.gleich wy r2y ∧
      ¬ Z.gleich r1y wy ∧ ¬ Z.gleich r2x wx

theorem iriw_dmb_verboten : IriwDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, wy, r1x, r1y, r2y, r2x, d₁, d₂,
    f₁x, f₁, p₁, hd₁, p₁', f₂y, f₂, p₂, hd₂, p₂', rb₁, rb₂, e₁, e₂, e₃, e₄⟩
  have o₁ : G.ob Z wx r1x := ob_von_schritt (obs_von_rfe ⟨f₁x, e₁⟩)
  have o₂ : G.ob Z r1x r1y := ob_von_schritt (bob_von_dmb_voll ⟨f₁, p₁, hd₁, p₁'⟩)
  have o₃ : G.ob Z r1y wy := ob_von_schritt (obs_von_fre ⟨rb₁, e₃⟩)
  have o₄ : G.ob Z wy r2y := ob_von_schritt (obs_von_rfe ⟨f₂y, e₂⟩)
  have o₅ : G.ob Z r2y r2x := ob_von_schritt (bob_von_dmb_voll ⟨f₂, p₂, hd₂, p₂'⟩)
  have o₆ : G.ob Z r2x wx := ob_von_schritt (obs_von_fre ⟨rb₂, e₄⟩)
  exact hk.extern wx (ob_trans (ob_trans (ob_trans (ob_trans (ob_trans o₁ o₂) o₃) o₄) o₅) o₆)

end Gabbro.Core.Speicher
