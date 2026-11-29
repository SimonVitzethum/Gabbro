/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Sb.lean
  Subject:   STORE BUFFERING as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018).
             `x := 1; r1 := y ‖ y := 1; r2 := x` with both reads seeing the initial value is
             ALLOWED without ordering, and FORBIDDEN with dmb ish between each store and load
             or with STLR/LDAR on the two accesses. The forbidden half is generic: any
             consistent graph containing the shape has an ob cycle.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

/-- The six memory events plus one barrier per thread. The barriers are unused in the plain
    variant; all three statements use the same event type. -/
inductive SbEv where
  | ix | iy | wx | wy | rx | ry | d1 | d2
  deriving DecidableEq, Repr

open SbEv

def sbLab : SbEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rx => ⟨.lesen, false, .rlx, 0, 0⟩
  | ry => ⟨.lesen, true, .rlx, 0, 0⟩
  | d1 => ⟨.zaun, false, .rlx, 0, 0⟩
  | d2 => ⟨.zaun, false, .rlx, 0, 0⟩

abbrev sbPo (a b : SbEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = wx ∧ b = ry) ∨ (a = wy ∧ b = rx)

abbrev sbRf (a b : SbEv) : Prop := (a = iy ∧ b = ry) ∨ (a = ix ∧ b = rx)

abbrev sbMo (a b : SbEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

def sbGraph : Graph SbEv Bool Nat := ⟨sbLab, sbPo, sbRf, sbMo⟩

/-- Thread 0 owns the initial writes, thread 1 owns `wx; ry`, thread 2 owns `wy; rx`. -/
def sbZ : Zusatz SbEv where
  gleich a b :=
    ((a = ix ∨ a = iy) ∧ (b = ix ∨ b = iy)) ∨
      ((a = wx ∨ a = ry ∨ a = d1) ∧ (b = wx ∨ b = ry ∨ b = d1)) ∨
      ((a = wy ∨ a = rx ∨ a = d2) ∧ (b = wy ∨ b = rx ∨ b = d2))
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False

theorem sb_kein_rmw (u : SbEv) : ¬ sbGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, sbGraph, sbLab, reduceCtorEq] at h

theorem sb_wf : sbGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show sbPo a b → sbPo b c → sbPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ sbPo a a; cases a <;> decide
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
    show sbMo a b → sbMo b c → sbMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ sbMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show sbMo a b ∨ sbMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, sbGraph, sbLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((sb_kein_rmw a) h)

abbrev sbRb (r w : SbEv) : Prop := (r = ry ∧ w = wy) ∨ (r = rx ∧ w = wx)

theorem sb_rb {r w : SbEv} (h : sbGraph.rb r w) : sbRb r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show sbRf w' r → sbMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev sbIntern (a b : SbEv) : Prop :=
  (sbPo a b ∧ (sbLab a).ort = (sbLab b).ort) ∨ sbRb a b ∨ sbMo a b ∨ sbRf a b

theorem sb_intern {a b : SbEv} (h : sbGraph.internSchritt a b) : sbIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (sb_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev sbObs (a b : SbEv) : Prop :=
  (a = iy ∧ b = ry) ∨ (a = ix ∧ b = rx) ∨ (a = ry ∧ b = wy) ∨
    (a = rx ∧ b = wx) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

theorem sb_kein_freigabe (a : SbEv) : ¬ sbGraph.istFreigabe a := by
  cases a <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, sbGraph, sbLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem sb_kein_akquire (a : SbEv) : ¬ sbGraph.istAkquire a := by
  cases a <;> simp only [Graph.istAkquire, Graph.liest, Graph.modus, sbGraph, sbLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem sb_kein_dob (a b : SbEv) : ¬ sbGraph.dob sbZ a b := by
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

theorem sb_kein_bob (a b : SbEv) : ¬ sbGraph.bob sbZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (sb_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · exact (sb_kein_akquire a) h.1
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (sb_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (sb_kein_freigabe x) hx

theorem sb_ob_schritt {a b : SbEv} (h : sbGraph.obSchritt sbZ a b) : sbObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;>
        simp only [sbGraph, sbRf, sbZ, sbObs] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      have hb := sb_rb hrb
      cases a <;> cases b <;>
        simp only [sbRb, sbZ, sbObs] at hb hne ⊢ <;> tauto
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;>
        simp only [sbGraph, sbMo, sbZ, sbObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((sb_kein_dob a b) h)
  · exact False.elim ((sb_kein_rmw a) h.1)
  · exact False.elim ((sb_kein_bob a b) h)

def sbRang (a : SbEv) : Nat :=
  match a with | ix => 0 | iy => 0 | rx => 1 | ry => 1 | wx => 2 | wy => 2 | d1 => 0 | d2 => 0

theorem sb_rang_intern_closed (a b : SbEv) (h : sbIntern a b) : sbRang a < sbRang b := by
  cases a <;> cases b <;>
    simp only [sbRang, sbIntern, sbPo, sbRb, sbMo, sbRf, sbLab] at h ⊢ <;> tauto

theorem sb_rang_intern (a b : SbEv) (h : sbGraph.internSchritt a b) : sbRang a < sbRang b :=
  sb_rang_intern_closed a b (sb_intern h)

theorem sb_rang_ob_closed (a b : SbEv) (h : sbObs a b) : sbRang a < sbRang b := by
  cases a <;> cases b <;> simp only [sbRang, sbObs] at h ⊢ <;> tauto

theorem sb_rang_ob (a b : SbEv) (h : sbGraph.obSchritt sbZ a b) : sbRang a < sbRang b :=
  sb_rang_ob_closed a b (sb_ob_schritt h)

theorem sb_konsistent : sbGraph.AArch64Konsistent sbZ :=
  aarch64_konsistent_von_rang sb_wf sbRang sb_rang_intern sbRang sb_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((sb_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((sb_kein_rmw u) hu))

theorem sb_vollstaendig : sbGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix => exact (hr : False).elim
  | iy => exact (hr : False).elim
  | wx => exact (hr : False).elim
  | wy => exact (hr : False).elim
  | d1 => exact (hr : False).elim
  | d2 => exact (hr : False).elim
  | rx => exact ⟨ix, Or.inr ⟨rfl, rfl⟩⟩
  | ry => exact ⟨iy, Or.inl ⟨rfl, rfl⟩⟩

/-- **SB is allowed without ordering.** -/
def SbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wx ry wy rx : E, G.po wx ry ∧ G.po wy rx ∧ G.rb ry wy ∧ G.rb rx wx

theorem sb_erlaubt : SbErlaubtAussage := by
  refine ⟨SbEv, Bool, Nat, sbGraph, sbZ, sb_konsistent, sb_vollstaendig, wx, ry, wy, rx, ?_, ?_, ?_, ?_⟩
  · show sbPo wx ry
    decide
  · show sbPo wy rx
    decide
  · exact ⟨iy, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **SB with each store ordered before the load is forbidden.** The premise `s₁`/`s₂` is the
    ordering step, supplied by dmb ish or by STLR/LDAR. -/
theorem sb_geordnet_verboten {E Ort Wert : Type} {G : Graph E Ort Wert} {Z : Zusatz E}
    (hk : G.AArch64Konsistent Z) {wx ry wy rx : E}
    (s₁ : G.obSchritt Z wx ry) (s₂ : G.obSchritt Z wy rx)
    (r₁ : G.rb ry wy) (r₂ : G.rb rx wx)
    (e₁ : ¬ Z.gleich ry wy) (e₂ : ¬ Z.gleich rx wx) : False := by
  have o₁ : G.ob Z wx ry := ob_von_schritt s₁
  have o₂ : G.ob Z ry wy := ob_von_schritt (obs_von_fre ⟨r₁, e₁⟩)
  have o₃ : G.ob Z wy rx := ob_von_schritt s₂
  have o₄ : G.ob Z rx wx := ob_von_schritt (obs_von_fre ⟨r₂, e₂⟩)
  exact hk.extern wx (ob_trans (ob_trans (ob_trans o₁ o₂) o₃) o₄)

/-- SB with `dmb ish` between store and load in both threads is forbidden. -/
def SbDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wx ry wy rx d₁ d₂ : E,
      G.po wx d₁ ∧ Z.dmbVoll d₁ ∧ G.po d₁ ry ∧
        G.po wy d₂ ∧ Z.dmbVoll d₂ ∧ G.po d₂ rx ∧
        G.rb ry wy ∧ G.rb rx wx ∧ ¬ Z.gleich ry wy ∧ ¬ Z.gleich rx wx

theorem sb_dmb_verboten : SbDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, ry, wy, rx, d₁, d₂,
    p₁, hd₁, p₁', p₂, hd₂, p₂', r₁, r₂, e₁, e₂⟩
  exact sb_geordnet_verboten hk
    (bob_von_dmb_voll ⟨d₁, p₁, hd₁, p₁'⟩) (bob_von_dmb_voll ⟨d₂, p₂, hd₂, p₂'⟩)
    r₁ r₂ e₁ e₂

/-- SB with a release store and an acquire load in both threads is forbidden. -/
def SbArVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wx ry wy rx : E,
      G.istFreigabe wx ∧ G.po wx ry ∧ G.istAkquire ry ∧
        G.istFreigabe wy ∧ G.po wy rx ∧ G.istAkquire rx ∧
        G.rb ry wy ∧ G.rb rx wx ∧ ¬ Z.gleich ry wy ∧ ¬ Z.gleich rx wx

theorem sb_ar_verboten : SbArVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, ry, wy, rx,
    fw, p₁, ar, fy, p₂, ax, r₁, r₂, e₁, e₂⟩
  exact sb_geordnet_verboten hk
    (bob_von_ar ⟨fw, p₁, ar⟩) (bob_von_ar ⟨fy, p₂, ax⟩) r₁ r₂ e₁ e₂

end Gabbro.Core.Speicher
