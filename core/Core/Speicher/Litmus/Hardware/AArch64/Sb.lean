/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Sb.lean
  Subject:   STORE BUFFERING as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018).
             `x := 1; r1 := y ‖ y := 1; r2 := x` with both reads seeing the initial value is
             ALLOWED without ordering, and FORBIDDEN with dmb ish between each store and load
             or with STLR/LDAR on the two accesses. The forbidden half is generic: any
             consistent graph containing the shape has an a64ob cycle.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

/-- The six memory events plus one barrier per thread. The barriers are unused in the plain
    variant; all three statements use the same event type. -/
inductive a64SbEv where
  | ix | iy | wx | wy | rx | ry | d1 | d2
  deriving DecidableEq, Repr

open a64SbEv

def a64sbLab : a64SbEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rx => ⟨.lesen, false, .rlx, 0, 0⟩
  | ry => ⟨.lesen, true, .rlx, 0, 0⟩
  | d1 => ⟨.zaun, false, .rlx, 0, 0⟩
  | d2 => ⟨.zaun, false, .rlx, 0, 0⟩

abbrev a64sbPo (a b : a64SbEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = wx ∧ b = ry) ∨ (a = wy ∧ b = rx)

abbrev a64sbRf (a b : a64SbEv) : Prop := (a = iy ∧ b = ry) ∨ (a = ix ∧ b = rx)

abbrev a64sbMo (a b : a64SbEv) : Prop := (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

def a64sbGraph : Graph a64SbEv Bool Nat := ⟨a64sbLab, a64sbPo, a64sbRf, a64sbMo⟩

/-- Thread 0 owns the initial writes, thread 1 owns `wx; ry`, thread 2 owns `wy; rx`. -/
def a64sbZ : a64Zusatz a64SbEv where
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
  q _ := False

theorem a64sb_kein_rmw (u : a64SbEv) : ¬ a64sbGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, a64sbGraph, a64sbLab, reduceCtorEq] at h

theorem a64sb_wf : a64sbGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show a64sbPo a b → a64sbPo b c → a64sbPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ a64sbPo a a; cases a <;> decide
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
    show a64sbMo a b → a64sbMo b c → a64sbMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ a64sbMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show a64sbMo a b ∨ a64sbMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, a64sbGraph, a64sbLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((a64sb_kein_rmw a) h)

abbrev a64sbRb (r w : a64SbEv) : Prop := (r = ry ∧ w = wy) ∨ (r = rx ∧ w = wx)

theorem a64sb_rb {r w : a64SbEv} (h : a64sbGraph.rb r w) : a64sbRb r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show a64sbRf w' r → a64sbMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev a64sbIntern (a b : a64SbEv) : Prop :=
  (a64sbPo a b ∧ (a64sbLab a).ort = (a64sbLab b).ort) ∨ a64sbRb a b ∨ a64sbMo a b ∨ a64sbRf a b

theorem a64sb_intern {a b : a64SbEv} (h : a64sbGraph.a64internSchritt a b) : a64sbIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (a64sb_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev a64sbObs (a b : a64SbEv) : Prop :=
  (a = iy ∧ b = ry) ∨ (a = ix ∧ b = rx) ∨ (a = ry ∧ b = wy) ∨
    (a = rx ∧ b = wx) ∨ (a = ix ∧ b = wx) ∨ (a = iy ∧ b = wy)

theorem a64sb_kein_freigabe (a : a64SbEv) : ¬ a64sbGraph.a64istFreigabe a := by
  cases a <;> simp only [Graph.a64istFreigabe, Graph.schreibt, Graph.modus, a64sbGraph, a64sbLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem a64sb_kein_akquire (a : a64SbEv) : ¬ a64sbGraph.a64istAkquire a := by
  cases a <;> simp only [Graph.a64istAkquire, Graph.liest, Graph.modus, a64sbGraph, a64sbLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem a64sb_kein_dob (a b : a64SbEv) : ¬ a64sbGraph.a64dob a64sbZ a b := by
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

theorem a64sb_kein_bob (a b : a64SbEv) : ¬ a64sbGraph.a64bob a64sbZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64sb_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64sb_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64sb_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64sb_kein_freigabe x) hx

theorem a64sb_ob_schritt {a b : a64SbEv} (h : a64sbGraph.a64obSchritt a64sbZ a b) : a64sbObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;>
        simp only [a64sbGraph, a64sbRf, a64sbZ, a64sbObs] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      have hb := a64sb_rb hrb
      cases a <;> cases b <;>
        simp only [a64sbRb, a64sbZ, a64sbObs] at hb hne ⊢ <;> tauto
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;>
        simp only [a64sbGraph, a64sbMo, a64sbZ, a64sbObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((a64sb_kein_dob a b) h)
  · exact False.elim ((a64sb_kein_rmw a) h.1)
  · exact False.elim ((a64sb_kein_bob a b) h)

def a64sbRang (a : a64SbEv) : Nat :=
  match a with | ix => 0 | iy => 0 | rx => 1 | ry => 1 | wx => 2 | wy => 2 | d1 => 1 | d2 => 1

theorem a64sb_rang_intern_closed (a b : a64SbEv) (h : a64sbIntern a b) : a64sbRang a < a64sbRang b := by
  cases a <;> cases b <;>
    simp only [a64sbRang, a64sbIntern, a64sbPo, a64sbRb, a64sbMo, a64sbRf, a64sbLab] at h ⊢ <;> tauto

theorem a64sb_rang_intern (a b : a64SbEv) (h : a64sbGraph.a64internSchritt a b) : a64sbRang a < a64sbRang b :=
  a64sb_rang_intern_closed a b (a64sb_intern h)

theorem a64sb_rang_ob_closed (a b : a64SbEv) (h : a64sbObs a b) : a64sbRang a < a64sbRang b := by
  cases a <;> cases b <;> simp only [a64sbRang, a64sbObs] at h ⊢ <;> tauto

theorem a64sb_rang_ob (a b : a64SbEv) (h : a64sbGraph.a64obSchritt a64sbZ a b) : a64sbRang a < a64sbRang b :=
  a64sb_rang_ob_closed a b (a64sb_ob_schritt h)

theorem a64sb_konsistent : a64sbGraph.a64AArch64Konsistent a64sbZ :=
  a64aarch64_konsistent_von_rang a64sb_wf a64sbRang a64sb_rang_intern a64sbRang a64sb_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64sb_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64sb_kein_rmw u) hu))

theorem a64sb_vollstaendig : a64sbGraph.Vollstaendig := by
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
def a64SbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wx ry wy rx : E, G.po wx ry ∧ G.po wy rx ∧ G.rb ry wy ∧ G.rb rx wx

theorem a64sb_erlaubt : a64SbErlaubtAussage := by
  refine ⟨a64SbEv, Bool, Nat, a64sbGraph, a64sbZ, a64sb_konsistent, a64sb_vollstaendig, wx, ry, wy, rx, ?_, ?_, ?_, ?_⟩
  · show a64sbPo wx ry
    decide
  · show a64sbPo wy rx
    decide
  · exact ⟨iy, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, by decide⟩
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **SB with each store ordered before the load is forbidden.** The premise `s₁`/`s₂` is the
    ordering step, supplied by dmb ish or by STLR/LDAR. -/
theorem a64sb_geordnet_verboten {E Ort Wert : Type} {G : Graph E Ort Wert} {Z : a64Zusatz E}
    (hk : G.a64AArch64Konsistent Z) {wx ry wy rx : E}
    (s₁ : G.a64obSchritt Z wx ry) (s₂ : G.a64obSchritt Z wy rx)
    (r₁ : G.rb ry wy) (r₂ : G.rb rx wx)
    (e₁ : ¬ Z.gleich ry wy) (e₂ : ¬ Z.gleich rx wx) : False := by
  have o₁ : G.a64ob Z wx ry := a64ob_von_schritt s₁
  have o₂ : G.a64ob Z ry wy := a64ob_von_schritt (a64obs_von_fre ⟨r₁, e₁⟩)
  have o₃ : G.a64ob Z wy rx := a64ob_von_schritt s₂
  have o₄ : G.a64ob Z rx wx := a64ob_von_schritt (a64obs_von_fre ⟨r₂, e₂⟩)
  exact hk.extern wx (a64ob_trans (a64ob_trans (a64ob_trans o₁ o₂) o₃) o₄)

/-- SB with `dmb ish` between store and load in both threads is forbidden. -/
def a64SbDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wx ry wy rx d₁ d₂ : E,
      G.po wx d₁ ∧ Z.dmbVoll d₁ ∧ G.po d₁ ry ∧
        G.po wy d₂ ∧ Z.dmbVoll d₂ ∧ G.po d₂ rx ∧
        G.rb ry wy ∧ G.rb rx wx ∧ ¬ Z.gleich ry wy ∧ ¬ Z.gleich rx wx

theorem a64sb_dmb_verboten : a64SbDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, ry, wy, rx, d₁, d₂,
    p₁, hd₁, p₁', p₂, hd₂, p₂', r₁, r₂, e₁, e₂⟩
  exact a64sb_geordnet_verboten hk
    (a64bob_von_dmb_voll ⟨d₁, p₁, hd₁, p₁'⟩) (a64bob_von_dmb_voll ⟨d₂, p₂, hd₂, p₂'⟩)
    r₁ r₂ e₁ e₂

/-- SB with a release store and an acquire load in both threads is forbidden. -/
def a64SbArVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wx ry wy rx : E,
      G.a64istFreigabe wx ∧ G.po wx ry ∧ G.a64istAkquire ry ∧
        G.a64istFreigabe wy ∧ G.po wy rx ∧ G.a64istAkquire rx ∧
        G.rb ry wy ∧ G.rb rx wx ∧ ¬ Z.gleich ry wy ∧ ¬ Z.gleich rx wx

theorem a64sb_ar_verboten : a64SbArVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx, ry, wy, rx,
    fw, p₁, ar, fy, p₂, ax, r₁, r₂, e₁, e₂⟩
  exact a64sb_geordnet_verboten hk
    (a64bob_von_ar ⟨fw, p₁, ar⟩) (a64bob_von_ar ⟨fy, p₂, ax⟩) r₁ r₂ e₁ e₂

end Gabbro.Core.Speicher
