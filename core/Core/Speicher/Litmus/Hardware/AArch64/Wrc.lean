/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Wrc.lean
  Subject:   WRITE-READ CAUSALITY as an AArch64 hardware-row catalogue entry (Pulte et al., POPL
             2018). `x := 1 ‖ r1 := x; y := 1 ‖ r2 := y; r3 := x` with 1,1,0 is ALLOWED with plain
             accesses, and FORBIDDEN when the flag write is a release and its read an acquire.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

inductive WrcEv where
  | ix | iy | wx | r1 | wy | r2 | r3
  deriving DecidableEq, Repr

open WrcEv

def wrcLab : WrcEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | r1 => ⟨.lesen, false, .rlx, 1, 0⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | r2 => ⟨.lesen, true, .rlx, 1, 0⟩
  | r3 => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev wrcPo (a b : WrcEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = r1 ∧ b = wy) ∨ (a = r2 ∧ b = r3)

abbrev wrcRf (a b : WrcEv) : Prop :=
  (a = wx ∧ b = r1) ∨ (a = wy ∧ b = r2) ∨ (a = ix ∧ b = r3)

abbrev wrcMo (a b : WrcEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

def wrcGraph : Graph WrcEv Bool Nat := ⟨wrcLab, wrcPo, wrcRf, wrcMo⟩

def wrcZ : Zusatz WrcEv where
  gleich a b :=
    ((a = ix ∨ a = iy ∨ a = wx) ∧ (b = ix ∨ b = iy ∨ b = wx)) ∨
      ((a = r1 ∨ a = wy) ∧ (b = r1 ∨ b = wy)) ∨
      ((a = r2 ∨ a = r3) ∧ (b = r2 ∨ b = r3))
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False

theorem wrc_kein_rmw (u : WrcEv) : ¬ wrcGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, wrcGraph, wrcLab, reduceCtorEq] at h

theorem wrc_wf : wrcGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show wrcPo a b → wrcPo b c → wrcPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ wrcPo a a; cases a <;> decide
  rf_schreibt := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_liest := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact trivial
  rf_ort := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_wert := by
    rintro w r (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  rf_eindeutig := by
    rintro w w' r h h'
    revert h h'
    show wrcRf w r → wrcRf w' r → w = w'
    cases w <;> cases w' <;> cases r <;> decide
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show wrcMo a b → wrcMo b c → wrcMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ wrcMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show wrcMo a b ∨ wrcMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, wrcGraph, wrcLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((wrc_kein_rmw a) h)

abbrev wrcRbClosed (r w : WrcEv) : Prop := r = r3 ∧ w = wx

theorem wrc_rb {r w : WrcEv} (h : wrcGraph.rb r w) : wrcRbClosed r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show wrcRf w' r → wrcMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev wrcIntern (a b : WrcEv) : Prop :=
  (wrcPo a b ∧ (wrcLab a).ort = (wrcLab b).ort) ∨ wrcRbClosed a b ∨ wrcMo a b ∨ wrcRf a b

theorem wrc_intern {a b : WrcEv} (h : wrcGraph.internSchritt a b) : wrcIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (wrc_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev wrcObs (a b : WrcEv) : Prop :=
  (a = wx ∧ b = r1) ∨ (a = wy ∧ b = r2) ∨ (a = ix ∧ b = r3) ∨
    (a = r3 ∧ b = wx) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

theorem wrc_obs_rfe {a b : WrcEv} (h : wrcGraph.rfe wrcZ a b) : wrcObs a b := by
  rcases h with ⟨hrf, _⟩
  rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

theorem wrc_obs_fre {a b : WrcEv} (h : wrcGraph.fre wrcZ a b) : wrcObs a b := by
  rcases h with ⟨hrb, _⟩
  have hb := wrc_rb hrb
  rcases hb with ⟨rfl, rfl⟩
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

theorem wrc_obs_coe {a b : WrcEv} (h : wrcGraph.coe wrcZ a b) : wrcObs a b := by
  rcases h with ⟨hmo, _⟩
  rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))

theorem wrc_ob_schritt {a b : WrcEv} (h : wrcGraph.obSchritt wrcZ a b) : wrcObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · exact wrc_obs_rfe h
    · exact wrc_obs_fre h
    · exact wrc_obs_coe h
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
  · exact False.elim ((wrc_kein_rmw a) h.1)
  · rcases h with h | h | h | h | h | h | h
    · obtain ⟨f, _, hf, _⟩ := h
      exact False.elim hf
    · exact False.elim (by
        cases a <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, wrcGraph, wrcLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at h ⊢ <;> decide)
    · obtain ⟨f, _, hf, _⟩ := h.2
      exact False.elim hf
    · exact False.elim (by
        cases a <;> simp only [Graph.istAkquire, Graph.liest, Graph.modus, wrcGraph, wrcLab,
          Art.liest, Modus.stark, reduceCtorEq] at h ⊢ <;> decide)
    · obtain ⟨f, _, hf, _, _⟩ := h.2
      exact False.elim hf
    · exact False.elim (by
        cases b <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, wrcGraph, wrcLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at h ⊢ <;> decide)
    · obtain ⟨x, _, hx, _⟩ := h
      exact False.elim (by
        cases x <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, wrcGraph, wrcLab,
          Art.schreibt, Modus.stark, reduceCtorEq] at hx ⊢ <;> decide)

def wrcRang (a : WrcEv) : Nat :=
  match a with | ix | iy => 0 | wy | r3 => 1 | wx | r2 => 2 | r1 => 3

theorem wrc_rang_intern_closed (a b : WrcEv) (h : wrcIntern a b) : wrcRang a < wrcRang b := by
  cases a <;> cases b <;> simp only [wrcRang, wrcIntern, wrcPo, wrcRbClosed, wrcMo, wrcRf, wrcLab] at h ⊢ <;> tauto

theorem wrc_rang_intern (a b : WrcEv) (h : wrcGraph.internSchritt a b) : wrcRang a < wrcRang b :=
  wrc_rang_intern_closed a b (wrc_intern h)

theorem wrc_rang_ob_closed (a b : WrcEv) (h : wrcObs a b) : wrcRang a < wrcRang b := by
  cases a <;> cases b <;> simp only [wrcRang, wrcObs] at h ⊢ <;> tauto

theorem wrc_rang_ob (a b : WrcEv) (h : wrcGraph.obSchritt wrcZ a b) : wrcRang a < wrcRang b :=
  wrc_rang_ob_closed a b (wrc_ob_schritt h)

theorem wrc_konsistent : wrcGraph.AArch64Konsistent wrcZ :=
  aarch64_konsistent_von_rang wrc_wf wrcRang wrc_rang_intern wrcRang wrc_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((wrc_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((wrc_kein_rmw u) hu))

theorem wrc_vollstaendig : wrcGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wx | wy => exact (hr : False).elim
  | r1 => exact ⟨wx, Or.inl ⟨rfl, rfl⟩⟩
  | r2 => exact ⟨wy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | r3 => exact ⟨ix, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **WRC is allowed with plain accesses.** -/
def WrcErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wx r1 wy r2 r3 : E,
        G.rf wx r1 ∧ G.po r1 wy ∧ G.rf wy r2 ∧ G.po r2 r3 ∧ G.rb r3 wx

theorem wrc_erlaubt : WrcErlaubtAussage := by
  refine ⟨WrcEv, Bool, Nat, wrcGraph, wrcZ, wrc_konsistent, wrc_vollstaendig,
    wx, r1, wy, r2, r3, ?_, ?_, ?_, ?_, ?_⟩
  · show wrcRf wx r1
    decide
  · show wrcPo r1 wy
    decide
  · show wrcRf wy r2
    decide
  · show wrcPo r2 r3
    decide
  · exact ⟨ix, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **WRC with a release flag and an acquire flag read is forbidden.** -/
def WrcArVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wx r1 wy r2 r3 : E,
      G.rf wx r1 ∧ G.po r1 wy ∧ G.istFreigabe wy ∧
        G.istAkquire r2 ∧ G.rf wy r2 ∧ G.po r2 r3 ∧ G.rb r3 wx ∧
        ¬ Z.gleich wx r1 ∧ ¬ Z.gleich wy r2 ∧ ¬ Z.gleich r3 wx

theorem wrc_ar_verboten : WrcArVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, r1, wy, r2, r3,
    f₁, p₁, fw, ar, f₂, p₂, rb, e₁, e₂, e₃⟩
  have o₁ : G.ob Z wx r1 := ob_von_schritt (obs_von_rfe ⟨f₁, e₁⟩)
  have o₂ : G.ob Z r1 wy := ob_von_schritt (bob_von_freigabe ⟨p₁, fw⟩)
  have o₃ : G.ob Z wy r2 := ob_von_schritt (obs_von_rfe ⟨f₂, e₂⟩)
  have o₄ : G.ob Z r2 r3 := ob_von_schritt (bob_von_akquire ⟨ar, p₂⟩)
  have o₅ : G.ob Z r3 wx := ob_von_schritt (obs_von_fre ⟨rb, e₃⟩)
  exact hk.extern wx (ob_trans (ob_trans (ob_trans (ob_trans o₁ o₂) o₃) o₄) o₅)

end Gabbro.Core.Speicher
