/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Mp.lean
  Subject:   MESSAGE PASSING as an AArch64 hardware-row catalogue entry (Pulte et al., POPL 2018).
             `x := 1; y := 1 ‖ rF := y; rD := x` with `rF = 1` and `rD = 0` is ALLOWED without
             ordering, and FORBIDDEN with dmb st / dmb ishld, or with STLR on the flag and LDAR
             on its read.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

inductive a64MpEv where
  | ix | iy | wd | wf | rF | rD | f1 | f2
  deriving DecidableEq, Repr

open a64MpEv

def a64mpLab : a64MpEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wd => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wf => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rF => ⟨.lesen, true, .rlx, 1, 0⟩
  | rD => ⟨.lesen, false, .rlx, 0, 0⟩
  | f1 => ⟨.zaun, false, .rlx, 0, 0⟩
  | f2 => ⟨.zaun, false, .rlx, 0, 0⟩

abbrev a64mpPo (a b : a64MpEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = wd ∧ b = wf) ∨ (a = rF ∧ b = rD)

abbrev a64mpRf (a b : a64MpEv) : Prop := (a = wf ∧ b = rF) ∨ (a = ix ∧ b = rD)

abbrev a64mpMo (a b : a64MpEv) : Prop := (a = ix ∧ b = wd) ∨ (a = iy ∧ b = wf)

def a64mpGraph : Graph a64MpEv Bool Nat := ⟨a64mpLab, a64mpPo, a64mpRf, a64mpMo⟩

def a64mpZ : a64Zusatz a64MpEv where
  gleich a b :=
    ((a = ix ∨ a = iy) ∧ (b = ix ∨ b = iy)) ∨
      ((a = wd ∨ a = wf ∨ a = f1) ∧ (b = wd ∨ b = wf ∨ b = f1)) ∨
      ((a = rF ∨ a = rD ∨ a = f2) ∧ (b = rF ∨ b = rD ∨ b = f2))
  addr _ _ := False
  data _ _ := False
  ctrl _ _ := False
  isb _ := False
  dmbVoll _ := False
  dmbLese _ := False
  dmbSchreibe _ := False
  q _ := False

theorem a64mp_kein_rmw (u : a64MpEv) : ¬ a64mpGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, a64mpGraph, a64mpLab, reduceCtorEq] at h

theorem a64mp_wf : a64mpGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show a64mpPo a b → a64mpPo b c → a64mpPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ a64mpPo a a; cases a <;> decide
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
    show a64mpMo a b → a64mpMo b c → a64mpMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ a64mpMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show a64mpMo a b ∨ a64mpMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, a64mpGraph, a64mpLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((a64mp_kein_rmw a) h)

abbrev a64mpRb (r w : a64MpEv) : Prop := r = rD ∧ w = wd

theorem a64mp_rb {r w : a64MpEv} (h : a64mpGraph.rb r w) : a64mpRb r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show a64mpRf w' r → a64mpMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev a64mpIntern (a b : a64MpEv) : Prop :=
  (a64mpPo a b ∧ (a64mpLab a).ort = (a64mpLab b).ort) ∨ a64mpRb a b ∨ a64mpMo a b ∨ a64mpRf a b

theorem a64mp_intern {a b : a64MpEv} (h : a64mpGraph.a64internSchritt a b) : a64mpIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (a64mp_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev a64mpObs (a b : a64MpEv) : Prop :=
  (a = wf ∧ b = rF) ∨ (a = rD ∧ b = wd) ∨ (a = ix ∧ b = rD) ∨
    (a = ix ∧ b = wd) ∨ (a = iy ∧ b = wf)

theorem a64mp_kein_freigabe (a : a64MpEv) : ¬ a64mpGraph.a64istFreigabe a := by
  cases a <;> simp only [Graph.a64istFreigabe, Graph.schreibt, Graph.modus, a64mpGraph, a64mpLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem a64mp_kein_akquire (a : a64MpEv) : ¬ a64mpGraph.a64istAkquire a := by
  cases a <;> simp only [Graph.a64istAkquire, Graph.liest, Graph.modus, a64mpGraph, a64mpLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem a64mp_kein_dob (a b : a64MpEv) : ¬ a64mpGraph.a64dob a64mpZ a b := by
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

theorem a64mp_kein_bob (a b : a64MpEv) : ¬ a64mpGraph.a64bob a64mpZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (a64mp_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · rcases h.1 with ha | hq
    · exact (a64mp_kein_akquire a) ha
    · exact hq.2
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (a64mp_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (a64mp_kein_freigabe x) hx

theorem a64mp_ob_schritt {a b : a64MpEv} (h : a64mpGraph.a64obSchritt a64mpZ a b) : a64mpObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;> simp only [a64mpGraph, a64mpRf, a64mpZ, a64mpObs] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      have hb := a64mp_rb hrb
      cases a <;> cases b <;> simp only [a64mpRb, a64mpZ, a64mpObs] at hb hne ⊢ <;> tauto
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;> simp only [a64mpGraph, a64mpMo, a64mpZ, a64mpObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((a64mp_kein_dob a b) h)
  · exact False.elim ((a64mp_kein_rmw a) h.1)
  · exact False.elim ((a64mp_kein_bob a b) h)

def a64mpRang (a : a64MpEv) : Nat :=
  match a with | ix => 0 | iy => 0 | wf => 1 | f1 => 1 | rF => 2 | f2 => 2 | rD => 3 | wd => 4

theorem a64mp_rang_intern_closed (a b : a64MpEv) (h : a64mpIntern a b) : a64mpRang a < a64mpRang b := by
  cases a <;> cases b <;>
    simp only [a64mpRang, a64mpIntern, a64mpPo, a64mpRb, a64mpMo, a64mpRf, a64mpLab] at h ⊢ <;> tauto

theorem a64mp_rang_intern (a b : a64MpEv) (h : a64mpGraph.a64internSchritt a b) : a64mpRang a < a64mpRang b :=
  a64mp_rang_intern_closed a b (a64mp_intern h)

theorem a64mp_rang_ob_closed (a b : a64MpEv) (h : a64mpObs a b) : a64mpRang a < a64mpRang b := by
  cases a <;> cases b <;> simp only [a64mpRang, a64mpObs] at h ⊢ <;> tauto

theorem a64mp_rang_ob (a b : a64MpEv) (h : a64mpGraph.a64obSchritt a64mpZ a b) : a64mpRang a < a64mpRang b :=
  a64mp_rang_ob_closed a b (a64mp_ob_schritt h)

theorem a64mp_konsistent : a64mpGraph.a64AArch64Konsistent a64mpZ :=
  a64aarch64_konsistent_von_rang a64mp_wf a64mpRang a64mp_rang_intern a64mpRang a64mp_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((a64mp_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((a64mp_kein_rmw u) hu))

theorem a64mp_vollstaendig : a64mpGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wd | wf | f1 | f2 => exact (hr : False).elim
  | rF => exact ⟨wf, Or.inl ⟨rfl, rfl⟩⟩
  | rD => exact ⟨ix, Or.inr ⟨rfl, rfl⟩⟩

/-- **MP is allowed without ordering.** -/
def a64MpErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wd wf rF rD : E, G.po wd wf ∧ G.rf wf rF ∧ G.po rF rD ∧ G.rb rD wd

theorem a64mp_erlaubt : a64MpErlaubtAussage := by
  refine ⟨a64MpEv, Bool, Nat, a64mpGraph, a64mpZ, a64mp_konsistent, a64mp_vollstaendig, wd, wf, rF, rD, ?_, ?_, ?_, ?_⟩
  · show a64mpPo wd wf
    decide
  · show a64mpRf wf rF
    decide
  · show a64mpPo rF rD
    decide
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **MP with the flag/data pair ordered is forbidden.** `s₁` orders the writes, `s₂` orders the
    reads; the flag read takes its value from the flag write by external `rf`, and the data read
    is older than the data write. -/
theorem a64mp_geordnet_verboten {E Ort Wert : Type} {G : Graph E Ort Wert} {Z : a64Zusatz E}
    (hk : G.a64AArch64Konsistent Z) {wd wf rF rD : E}
    (s₁ : G.a64obSchritt Z wd wf) (s₂ : G.a64obSchritt Z rF rD)
    (f : G.rf wf rF) (e₁ : ¬ Z.gleich wf rF) (rb : G.rb rD wd) (e₂ : ¬ Z.gleich rD wd) : False := by
  have o₁ : G.a64ob Z wd wf := a64ob_von_schritt s₁
  have o₂ : G.a64ob Z wf rF := a64ob_von_schritt (a64obs_von_rfe ⟨f, e₁⟩)
  have o₃ : G.a64ob Z rF rD := a64ob_von_schritt s₂
  have o₄ : G.a64ob Z rD wd := a64ob_von_schritt (a64obs_von_fre ⟨rb, e₂⟩)
  exact hk.extern wd (a64ob_trans (a64ob_trans (a64ob_trans o₁ o₂) o₃) o₄)

/-- MP with dmb st on the writer and dmb ishld on the reader is forbidden. -/
def a64MpDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wd wf rF rD f₁ f₂ : E,
      G.schreibt wd ∧ G.po wd f₁ ∧ Z.dmbSchreibe f₁ ∧ G.po f₁ wf ∧ G.schreibt wf ∧
        G.liest rF ∧ G.po rF f₂ ∧ Z.dmbLese f₂ ∧ G.po f₂ rD ∧ G.liest rD ∧
        G.rf wf rF ∧ G.rb rD wd ∧ ¬ Z.gleich wf rF ∧ ¬ Z.gleich rD wd

theorem a64mp_dmb_verboten : a64MpDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wd, wf, rF, rD, f₁, f₂,
    swd, p₁, hd₁, p₁', swf, lF, p₂, hd₂, p₂', lD, f, rb, e₁, e₂⟩
  exact a64mp_geordnet_verboten hk
    (a64bob_von_dmb_st ⟨swd, f₁, p₁, hd₁, p₁', swf⟩)
    (a64bob_von_dmb_ld ⟨lF, f₂, p₂, hd₂, p₂'⟩) f e₁ rb e₂

/-- MP with a release flag and an acquire flag read is forbidden. -/
def a64MpArVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wd wf rF rD : E,
      G.a64istFreigabe wf ∧ G.po wd wf ∧ G.a64istAkquire rF ∧ G.po rF rD ∧
        G.rf wf rF ∧ G.rb rD wd ∧ ¬ Z.gleich wf rF ∧ ¬ Z.gleich rD wd

theorem a64mp_ar_verboten : a64MpArVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wd, wf, rF, rD, fw, p₁, ar, p₂, f, rb, e₁, e₂⟩
  exact a64mp_geordnet_verboten hk (a64bob_von_freigabe ⟨p₁, fw⟩) (a64bob_von_akquire ⟨ar, p₂⟩)
    f e₁ rb e₂

/-- **MP with a control dependency through an ISB to the data read is forbidden.** This is the
    `[ISB]` clause of `a64dob`: `ctrl; [ISB]; po; [R]`. -/
def a64MpCtrlIsbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wd wf rF i rD f₁ : E,
      G.schreibt wd ∧ G.po wd f₁ ∧ Z.dmbSchreibe f₁ ∧ G.po f₁ wf ∧ G.schreibt wf ∧
        G.liest rF ∧ Z.ctrl rF i ∧ Z.isb i ∧ G.po i rD ∧ G.liest rD ∧
        G.rf wf rF ∧ G.rb rD wd ∧ ¬ Z.gleich wf rF ∧ ¬ Z.gleich rD wd

theorem a64mp_ctrl_isb_verboten : a64MpCtrlIsbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wd, wf, rF, i, rD, f₁,
    swd, p₁, hd₁, p₁', swf, lF, hc, hi, pi, lD, f, rb, e₁, e₂⟩
  exact a64mp_geordnet_verboten hk
    (a64bob_von_dmb_st ⟨swd, f₁, p₁, hd₁, p₁', swf⟩)
    (a64dob_von_isb ⟨i, Or.inl hc, hi, pi, lD⟩) f e₁ rb e₂

/-- **MP with an acquirePC (Q) flag read is forbidden.** The reader's `[A | Q]; po` clause of
    `a64bob` closes the cycle; `[L]; po; [A]` alone would not, since a Q event is not an acquire. -/
def a64MpQVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ wd wf rF rD f₁ : E,
      G.schreibt wd ∧ G.po wd f₁ ∧ Z.dmbSchreibe f₁ ∧ G.po f₁ wf ∧ G.schreibt wf ∧
        G.liest rF ∧ Z.q rF ∧ G.po rF rD ∧
        G.rf wf rF ∧ G.rb rD wd ∧ ¬ Z.gleich wf rF ∧ ¬ Z.gleich rD wd

theorem a64mp_q_verboten : a64MpQVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wd, wf, rF, rD, f₁,
    swd, p₁, hd₁, p₁', swf, lF, hq, p₂, f, rb, e₁, e₂⟩
  exact a64mp_geordnet_verboten hk
    (a64bob_von_dmb_st ⟨swd, f₁, p₁, hd₁, p₁', swf⟩)
    (a64bob_von_q ⟨⟨lF, hq⟩, p₂⟩) f e₁ rb e₂

end Gabbro.Core.Speicher
