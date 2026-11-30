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

inductive a64WrcEv where
  | ix | iy | wx | r1 | wy | r2 | r3
  deriving DecidableEq, Repr

open a64WrcEv

def a64wrcLab : a64WrcEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | r1 => ⟨.lesen, false, .rlx, 1, 0⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | r2 => ⟨.lesen, true, .rlx, 1, 0⟩
  | r3 => ⟨.lesen, false, .rlx, 0, 0⟩

abbrev a64wrcPo (a b : a64WrcEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = r1 ∧ b = wy) ∨ (a = r2 ∧ b = r3)

abbrev a64wrcRf (a b : a64WrcEv) : Prop :=
  (a = wx ∧ b = r1) ∨ (a = wy ∧ b = r2) ∨ (a = ix ∧ b = r3)

abbrev a64wrcMo (a b : a64WrcEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

def a64wrcGraph : Graph a64WrcEv Bool Nat := ⟨a64wrcLab, a64wrcPo, a64wrcRf, a64wrcMo⟩

def a64wrcZ : a64Zusatz a64WrcEv where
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
  q _ := False

theorem a64wrc_kein_rmw (u : a64WrcEv) : ¬ a64wrcGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, a64wrcGraph, a64wrcLab, reduceCtorEq] at h

theorem a64wrc_wf : a64wrcGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show a64wrcPo a b → a64wrcPo b c → a64wrcPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ a64wrcPo a a; cases a <;> decide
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
    show a64wrcRf w r → a64wrcRf w' r → w = w'
    cases w <;> cases w' <;> cases r <;> decide
  mo_schreibt := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact ⟨trivial, trivial⟩
  mo_ort := by rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> rfl
  mo_trans := by
    intro a b c
    show a64wrcMo a b → a64wrcMo b c → a64wrcMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ a64wrcMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show a64wrcMo a b ∨ a64wrcMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, a64wrcGraph, a64wrcLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((a64wrc_kein_rmw a) h)

abbrev a64wrcRbClosed (r w : a64WrcEv) : Prop := r = r3 ∧ w = wx

theorem a64wrc_rb {r w : a64WrcEv} (h : a64wrcGraph.rb r w) : a64wrcRbClosed r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show a64wrcRf w' r → a64wrcMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev a64wrcIntern (a b : a64WrcEv) : Prop :=
  (a64wrcPo a b ∧ (a64wrcLab a).ort = (a64wrcLab b).ort) ∨ a64wrcRbClosed a b ∨ a64wrcMo a b ∨ a64wrcRf a b

theorem a64wrc_intern {a b : a64WrcEv} (h : a64wrcGraph.a64internSchritt a b) : a64wrcIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (a64wrc_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev a64wrcObs (a b : a64WrcEv) : Prop :=
  (a = wx ∧ b = r1) ∨ (a = wy ∧ b = r2) ∨ (a = ix ∧ b = r3) ∨
    (a = r3 ∧ b = wx) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

theorem a64wrc_obs_rfe {a b : a64WrcEv} (h : a64wrcGraph.a64rfe a64wrcZ a b) : a64wrcObs a b := by
  rcases h with ⟨hrf, _⟩
  rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [a64wrcObs]
    tauto
  · simp only [a64wrcObs]
    tauto
  · simp only [a64wrcObs]
    tauto

theorem a64wrc_obs_fre {a b : a64WrcEv} (h : a64wrcGraph.a64fre a64wrcZ a b) : a64wrcObs a b := by
  rcases h with ⟨hrb, _⟩
  have hb := a64wrc_rb hrb
  rcases hb with ⟨rfl, rfl⟩
  simp only [a64wrcObs]
  tauto

theorem a64wrc_obs_coe {a b : a64WrcEv} (h : a64wrcGraph.a64coe a64wrcZ a b) : a64wrcObs a b := by
  rcases h with ⟨hmo, _⟩
  rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [a64wrcObs]
    tauto
  · simp only [a64wrcObs]
    tauto

theorem a64wrc_kein_freigabe (a : a64WrcEv) : ¬ a64wrcGraph.a64istFreigabe a := by
  cases a <;> simp only [Graph.a64istFreigabe, Graph.schreibt, Graph.modus, a64wrcGraph, a64wrcLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem a64wrc_kein_akquire (a : a64WrcEv) : ¬ a64wrcGraph.a64istAkquire a := by
  cases a <;> simp only [Graph.a64istAkquire, Graph.liest, Graph.modus, a64wrcGraph, a64wrcLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem a64wrc_kein_dob (a b : a64WrcEv) : ¬ a64wrcGraph.a64dob a64wrcZ a b := by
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

theorem a64wrc_kein_bob (a b : a64WrcEv) : ¬ a64wrcGraph.a64bob a64wrcZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64wrc_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64wrc_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64wrc_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64wrc_kein_freigabe x) hx

theorem a64wrc_ob_schritt {a b : a64WrcEv} (h : a64wrcGraph.a64obSchritt a64wrcZ a b) : a64wrcObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · exact a64wrc_obs_rfe h
    · exact a64wrc_obs_fre h
    · exact a64wrc_obs_coe h
  · exact False.elim ((a64wrc_kein_dob a b) h)
  · exact False.elim ((a64wrc_kein_rmw a) h.1)
  · exact False.elim ((a64wrc_kein_bob a b) h)

def a64wrcRang (a : a64WrcEv) : Nat :=
  match a with | ix | iy => 0 | wy | r3 => 1 | wx | r2 => 2 | r1 => 3

theorem a64wrc_rang_intern_closed (a b : a64WrcEv) (h : a64wrcIntern a b) : a64wrcRang a < a64wrcRang b := by
  cases a <;> cases b <;> simp only [a64wrcRang, a64wrcIntern, a64wrcPo, a64wrcRbClosed, a64wrcMo, a64wrcRf, a64wrcLab] at h ⊢ <;> tauto

theorem a64wrc_rang_intern (a b : a64WrcEv) (h : a64wrcGraph.a64internSchritt a b) : a64wrcRang a < a64wrcRang b :=
  a64wrc_rang_intern_closed a b (a64wrc_intern h)

theorem a64wrc_rang_ob_closed (a b : a64WrcEv) (h : a64wrcObs a b) : a64wrcRang a < a64wrcRang b := by
  cases a <;> cases b <;> simp only [a64wrcRang, a64wrcObs] at h ⊢ <;> tauto

theorem a64wrc_rang_ob (a b : a64WrcEv) (h : a64wrcGraph.a64obSchritt a64wrcZ a b) : a64wrcRang a < a64wrcRang b :=
  a64wrc_rang_ob_closed a b (a64wrc_ob_schritt h)

theorem a64wrc_konsistent : a64wrcGraph.a64AArch64Konsistent a64wrcZ :=
  a64aarch64_konsistent_von_rang a64wrc_wf a64wrcRang a64wrc_rang_intern a64wrcRang a64wrc_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64wrc_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64wrc_kein_rmw u) hu))

theorem a64wrc_vollstaendig : a64wrcGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wx | wy => exact (hr : False).elim
  | r1 => exact ⟨wx, Or.inl ⟨rfl, rfl⟩⟩
  | r2 => exact ⟨wy, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  | r3 => exact ⟨ix, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

/-- **WRC is allowed with plain accesses.** -/
def a64WrcErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wx r1 wy r2 r3 : E,
        G.rf wx r1 ∧ G.po r1 wy ∧ G.rf wy r2 ∧ G.po r2 r3 ∧ G.rb r3 wx

theorem a64wrc_erlaubt : a64WrcErlaubtAussage := by
  refine ⟨a64WrcEv, Bool, Nat, a64wrcGraph, a64wrcZ, a64wrc_konsistent, a64wrc_vollstaendig,
    wx, r1, wy, r2, r3, ?_, ?_, ?_, ?_, ?_⟩
  · show a64wrcRf wx r1
    decide
  · show a64wrcPo r1 wy
    decide
  · show a64wrcRf wy r2
    decide
  · show a64wrcPo r2 r3
    decide
  · exact ⟨ix, Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **WRC with a release flag and an acquire flag read is forbidden.** -/
def a64WrcArVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wx r1 wy r2 r3 : E,
      G.rf wx r1 ∧ G.po r1 wy ∧ G.a64istFreigabe wy ∧
        G.a64istAkquire r2 ∧ G.rf wy r2 ∧ G.po r2 r3 ∧ G.rb r3 wx ∧
        ¬ Z.gleich wx r1 ∧ ¬ Z.gleich wy r2 ∧ ¬ Z.gleich r3 wx

theorem a64wrc_ar_verboten : a64WrcArVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, r1, wy, r2, r3,
    f₁, p₁, fw, ar, f₂, p₂, rb, e₁, e₂, e₃⟩
  have o₁ : G.a64ob Z wx r1 := a64ob_von_schritt (a64obs_von_rfe ⟨f₁, e₁⟩)
  have o₂ : G.a64ob Z r1 wy := a64ob_von_schritt (a64bob_von_freigabe ⟨p₁, fw⟩)
  have o₃ : G.a64ob Z wy r2 := a64ob_von_schritt (a64obs_von_rfe ⟨f₂, e₂⟩)
  have o₄ : G.a64ob Z r2 r3 := a64ob_von_schritt (a64bob_von_akquire ⟨ar, p₂⟩)
  have o₅ : G.a64ob Z r3 wx := a64ob_von_schritt (a64obs_von_fre ⟨rb, e₃⟩)
  exact hk.extern wx (a64ob_trans (a64ob_trans (a64ob_trans (a64ob_trans o₁ o₂) o₃) o₄) o₅)

end Gabbro.Core.Speicher
