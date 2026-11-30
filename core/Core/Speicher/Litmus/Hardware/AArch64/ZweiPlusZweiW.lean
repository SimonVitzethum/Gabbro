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

inductive a64Zp2wEv where
  | ix | iy | wx1 | wy2 | wy1 | wx2
  deriving DecidableEq, Repr

open a64Zp2wEv

def a64zp2wLab : a64Zp2wEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wx1 => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wy2 => ⟨.schreiben, true, .rlx, 0, 2⟩
  | wy1 => ⟨.schreiben, true, .rlx, 0, 1⟩
  | wx2 => ⟨.schreiben, false, .rlx, 0, 2⟩

abbrev a64zp2wPo (a b : a64Zp2wEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = wx1 ∧ b = wy2) ∨ (a = wy1 ∧ b = wx2)

abbrev a64zp2wMo (a b : a64Zp2wEv) : Prop :=
  (a = ix ∧ (b = wx2 ∨ b = wx1)) ∨ (a = wx2 ∧ b = wx1) ∨
    (a = iy ∧ (b = wy2 ∨ b = wy1)) ∨ (a = wy2 ∧ b = wy1)

def a64zp2wGraph : Graph a64Zp2wEv Bool Nat :=
  ⟨a64zp2wLab, a64zp2wPo, fun _ _ => False, a64zp2wMo⟩

def a64zp2wZ : a64Zusatz a64Zp2wEv where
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
  q _ := False

theorem a64zp2w_kein_rmw (u : a64Zp2wEv) : ¬ a64zp2wGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, a64zp2wGraph, a64zp2wLab, reduceCtorEq] at h

theorem a64zp2w_wf : a64zp2wGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show a64zp2wPo a b → a64zp2wPo b c → a64zp2wPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ a64zp2wPo a a; cases a <;> decide
  rf_schreibt := by intro w r h; exact False.elim h
  rf_liest := by intro w r h; exact False.elim h
  rf_ort := by intro w r h; exact False.elim h
  rf_wert := by intro w r h; exact False.elim h
  rf_eindeutig := by intro w w' r h; exact False.elim h
  mo_schreibt := by
    intro a b h
    revert h
    show a64zp2wMo a b → a64zp2wGraph.schreibt a ∧ a64zp2wGraph.schreibt b
    cases a <;> cases b <;>
      simp only [a64zp2wMo, a64zp2wGraph, Graph.schreibt, a64zp2wLab, Art.schreibt] <;> decide
  mo_ort := by
    intro a b h
    revert h
    show a64zp2wMo a b → a64zp2wGraph.ort a = a64zp2wGraph.ort b
    cases a <;> cases b <;>
      simp only [a64zp2wMo, a64zp2wGraph, Graph.ort, a64zp2wLab] <;> decide
  mo_trans := by
    intro a b c
    show a64zp2wMo a b → a64zp2wMo b c → a64zp2wMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ a64zp2wMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show a64zp2wMo a b ∨ a64zp2wMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, a64zp2wGraph, a64zp2wLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((a64zp2w_kein_rmw a) h)

abbrev a64zp2wIntern (a b : a64Zp2wEv) : Prop := (a64zp2wPo a b ∧ (a64zp2wLab a).ort = (a64zp2wLab b).ort) ∨ a64zp2wMo a b

theorem a64zp2w_intern {a b : a64Zp2wEv} (h : a64zp2wGraph.a64internSchritt a b) : a64zp2wIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exfalso
      obtain ⟨w', hr, hm, _⟩ := h
      exact hr
    · exact Or.inr h
  · exfalso
    exact h

abbrev a64zp2wObs (a b : a64Zp2wEv) : Prop :=
  (a = ix ∧ b = wx2) ∨ (a = wx2 ∧ b = wx1) ∨ (a = ix ∧ b = wx1) ∨
    (a = iy ∧ b = wy2) ∨ (a = wy2 ∧ b = wy1) ∨ (a = iy ∧ b = wy1)

theorem a64zp2w_obs_coe {a b : a64Zp2wEv} (h : a64zp2wGraph.a64coe a64zp2wZ a b) : a64zp2wObs a b := by
  rcases h with ⟨hmo, _⟩
  rcases hmo with ⟨rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h⟩ | ⟨rfl, rfl⟩
  · rcases h with rfl | rfl <;> simp only [a64zp2wObs] <;> tauto
  · simp only [a64zp2wObs]
    tauto
  · rcases h with rfl | rfl <;> simp only [a64zp2wObs] <;> tauto
  · simp only [a64zp2wObs]
    tauto

theorem a64zp2w_kein_freigabe (a : a64Zp2wEv) : ¬ a64zp2wGraph.a64istFreigabe a := by
  cases a <;> simp only [Graph.a64istFreigabe, Graph.schreibt, Graph.modus, a64zp2wGraph, a64zp2wLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem a64zp2w_kein_akquire (a : a64Zp2wEv) : ¬ a64zp2wGraph.a64istAkquire a := by
  cases a <;> simp only [Graph.a64istAkquire, Graph.liest, Graph.modus, a64zp2wGraph, a64zp2wLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem a64zp2w_kein_dob (a b : a64Zp2wEv) : ¬ a64zp2wGraph.a64dob a64zp2wZ a b := by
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

theorem a64zp2w_kein_bob (a b : a64Zp2wEv) : ¬ a64zp2wGraph.a64bob a64zp2wZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64zp2w_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64zp2w_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64zp2w_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64zp2w_kein_freigabe x) hx

theorem a64zp2w_ob_schritt {a b : a64Zp2wEv} (h : a64zp2wGraph.a64obSchritt a64zp2wZ a b) : a64zp2wObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, _⟩
      exact False.elim hrf
    · rcases h with ⟨hrb, _⟩
      obtain ⟨w', hr, hm, _⟩ := hrb
      exact False.elim hr
    · exact a64zp2w_obs_coe h
  · exact False.elim ((a64zp2w_kein_dob a b) h)
  · exact False.elim ((a64zp2w_kein_rmw a) h.1)
  · exact False.elim ((a64zp2w_kein_bob a b) h)

def a64zp2wRang (a : a64Zp2wEv) : Nat :=
  match a with | ix | iy => 0 | wx2 | wy2 => 1 | wx1 | wy1 => 2

theorem a64zp2w_rang_intern_closed (a b : a64Zp2wEv) (h : a64zp2wIntern a b) : a64zp2wRang a < a64zp2wRang b := by
  cases a <;> cases b <;>
    simp only [a64zp2wRang, a64zp2wIntern, a64zp2wPo, a64zp2wMo, a64zp2wLab] at h ⊢ <;> tauto

theorem a64zp2w_rang_intern (a b : a64Zp2wEv) (h : a64zp2wGraph.a64internSchritt a b) : a64zp2wRang a < a64zp2wRang b :=
  a64zp2w_rang_intern_closed a b (a64zp2w_intern h)

theorem a64zp2w_rang_ob_closed (a b : a64Zp2wEv) (h : a64zp2wObs a b) : a64zp2wRang a < a64zp2wRang b := by
  cases a <;> cases b <;> simp only [a64zp2wRang, a64zp2wObs] at h ⊢ <;> tauto

theorem a64zp2w_rang_ob (a b : a64Zp2wEv) (h : a64zp2wGraph.a64obSchritt a64zp2wZ a b) : a64zp2wRang a < a64zp2wRang b :=
  a64zp2w_rang_ob_closed a b (a64zp2w_ob_schritt h)

theorem a64zp2w_konsistent : a64zp2wGraph.a64AArch64Konsistent a64zp2wZ :=
  a64aarch64_konsistent_von_rang a64zp2w_wf a64zp2wRang a64zp2w_rang_intern a64zp2wRang a64zp2w_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64zp2w_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64zp2w_kein_rmw u) hu))

/-- **2+2W is allowed with plain stores.** -/
def a64Zp2wErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧
      ∃ wx1 wy2 wy1 wx2 : E,
        G.po wx1 wy2 ∧ G.po wy1 wx2 ∧ G.mo wx2 wx1 ∧ G.mo wy2 wy1

theorem a64zp2w_erlaubt : a64Zp2wErlaubtAussage := by
  refine ⟨a64Zp2wEv, Bool, Nat, a64zp2wGraph, a64zp2wZ, a64zp2w_konsistent, wx1, wy2, wy1, wx2, ?_, ?_, ?_, ?_⟩
  · show a64zp2wPo wx1 wy2
    decide
  · show a64zp2wPo wy1 wx2
    decide
  · show a64zp2wMo wx2 wx1
    decide
  · show a64zp2wMo wy2 wy1
    decide

/-- **2+2W with dmb ishst between the two stores of each thread is forbidden.** -/
def a64Zp2wDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wx1 wy2 wy1 wx2 f₁ f₂ : E,
      G.schreibt wx1 ∧ G.po wx1 f₁ ∧ Z.dmbSchreibe f₁ ∧ G.po f₁ wy2 ∧ G.schreibt wy2 ∧
        G.schreibt wy1 ∧ G.po wy1 f₂ ∧ Z.dmbSchreibe f₂ ∧ G.po f₂ wx2 ∧ G.schreibt wx2 ∧
        G.mo wx2 wx1 ∧ G.mo wy2 wy1 ∧
        ¬ Z.gleich wx2 wx1 ∧ ¬ Z.gleich wy2 wy1

theorem a64zp2w_dmb_verboten : a64Zp2wDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wx1, wy2, wy1, wx2, f₁, f₂,
    sw1, p₁, hd₁, p₁', sw2, swy1, p₂, hd₂, p₂', swx2, m₁, m₂, e₁, e₂⟩
  have o₁ : G.a64ob Z wx2 wx1 := a64ob_von_schritt (a64obs_von_coe ⟨m₁, e₁⟩)
  have o₂ : G.a64ob Z wx1 wy2 := a64ob_von_schritt (a64bob_von_dmb_st ⟨sw1, f₁, p₁, hd₁, p₁', sw2⟩)
  have o₃ : G.a64ob Z wy2 wy1 := a64ob_von_schritt (a64obs_von_coe ⟨m₂, e₂⟩)
  have o₄ : G.a64ob Z wy1 wx2 := a64ob_von_schritt (a64bob_von_dmb_st ⟨swy1, f₂, p₂, hd₂, p₂', swx2⟩)
  exact hk.extern wx2 (a64ob_trans (a64ob_trans (a64ob_trans o₁ o₂) o₃) o₄)

end Gabbro.Core.Speicher
