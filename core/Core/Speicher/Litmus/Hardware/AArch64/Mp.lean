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

inductive MpEv where
  | ix | iy | wd | wf | rF | rD | f1 | f2
  deriving DecidableEq, Repr

open MpEv

def mpLab : MpEv → Etikett Bool Nat
  | ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | wd => ⟨.schreiben, false, .rlx, 0, 1⟩
  | wf => ⟨.schreiben, true, .rlx, 0, 1⟩
  | rF => ⟨.lesen, true, .rlx, 1, 0⟩
  | rD => ⟨.lesen, false, .rlx, 0, 0⟩
  | f1 => ⟨.zaun, false, .rlx, 0, 0⟩
  | f2 => ⟨.zaun, false, .rlx, 0, 0⟩

abbrev mpPo (a b : MpEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ b ≠ ix ∧ b ≠ iy) ∨
    (a = wd ∧ b = wf) ∨ (a = rF ∧ b = rD)

abbrev mpRf (a b : MpEv) : Prop := (a = wf ∧ b = rF) ∨ (a = ix ∧ b = rD)

abbrev mpMo (a b : MpEv) : Prop := (a = ix ∧ b = wd) ∨ (a = iy ∧ b = wf)

def mpGraph : Graph MpEv Bool Nat := ⟨mpLab, mpPo, mpRf, mpMo⟩

def mpZ : Zusatz MpEv where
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

theorem mp_kein_rmw (u : MpEv) : ¬ mpGraph.istRmw u := by
  intro h
  cases u <;> simp only [Graph.istRmw, mpGraph, mpLab, reduceCtorEq] at h

theorem mp_wf : mpGraph.Wohlgeformt where
  po_trans := by
    intro a b c
    show mpPo a b → mpPo b c → mpPo a c
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by intro a; show ¬ mpPo a a; cases a <;> decide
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
    show mpMo a b → mpMo b c → mpMo a c
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by intro a; show ¬ mpMo a a; cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    show mpMo a b ∨ mpMo b a
    cases a <;> cases b <;>
      first
        | decide
        | exact False.elim ha
        | exact False.elim hb
        | exact absurd rfl hne
        | (simp only [Graph.ort, mpGraph, mpLab, Bool.false_eq_true, Bool.true_eq_false] at ho; done)
  rmw_nicht_na := by
    intro a h
    exact False.elim ((mp_kein_rmw a) h)

abbrev mpRb (r w : MpEv) : Prop := r = rD ∧ w = wd

theorem mp_rb {r w : MpEv} (h : mpGraph.rb r w) : mpRb r w := by
  obtain ⟨w', h1, h2, _⟩ := h
  revert h1 h2
  show mpRf w' r → mpMo w' w → _
  cases w' <;> cases r <;> cases w <;> decide

abbrev mpIntern (a b : MpEv) : Prop :=
  (mpPo a b ∧ (mpLab a).ort = (mpLab b).ort) ∨ mpRb a b ∨ mpMo a b ∨ mpRf a b

theorem mp_intern {a b : MpEv} (h : mpGraph.internSchritt a b) : mpIntern a b := by
  rcases h with h | h | h
  · exact Or.inl h
  · rcases h with h | h
    · exact Or.inr (Or.inl (mp_rb h))
    · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

abbrev mpObs (a b : MpEv) : Prop :=
  (a = wf ∧ b = rF) ∨ (a = rD ∧ b = wd) ∨ (a = ix ∧ b = rD) ∨
    (a = ix ∧ b = wd) ∨ (a = iy ∧ b = wf)

theorem mp_kein_freigabe (a : MpEv) : ¬ mpGraph.istFreigabe a := by
  cases a <;> simp only [Graph.istFreigabe, Graph.schreibt, Graph.modus, mpGraph, mpLab,
    Art.schreibt, Modus.stark, reduceCtorEq] <;> decide

theorem mp_kein_akquire (a : MpEv) : ¬ mpGraph.istAkquire a := by
  cases a <;> simp only [Graph.istAkquire, Graph.liest, Graph.modus, mpGraph, mpLab,
    Art.liest, Modus.stark, reduceCtorEq] <;> decide

theorem mp_kein_dob (a b : MpEv) : ¬ mpGraph.dob mpZ a b := by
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

theorem mp_kein_bob (a b : MpEv) : ¬ mpGraph.bob mpZ a b := by
  intro h
  rcases h with h | h | h | h | h | h | h
  · obtain ⟨f, _, hf, _⟩ := h
    exact hf
  · exact (mp_kein_freigabe a) h.1
  · obtain ⟨f, _, hf, _⟩ := h.2
    exact hf
  · exact (mp_kein_akquire a) h.1
  · obtain ⟨f, _, hf, _, _⟩ := h.2
    exact hf
  · exact (mp_kein_freigabe b) h.2
  · obtain ⟨x, _, hx, _⟩ := h
    exact (mp_kein_freigabe x) hx

theorem mp_ob_schritt {a b : MpEv} (h : mpGraph.obSchritt mpZ a b) : mpObs a b := by
  rcases h with h | h | h | h
  · rcases h with h | h | h
    · rcases h with ⟨hrf, hne⟩
      cases a <;> cases b <;> simp only [mpGraph, mpRf, mpZ, mpObs] at hrf hne ⊢ <;> tauto
    · rcases h with ⟨hrb, hne⟩
      have hb := mp_rb hrb
      cases a <;> cases b <;> simp only [mpRb, mpZ, mpObs] at hb hne ⊢ <;> tauto
    · rcases h with ⟨hmo, hne⟩
      cases a <;> cases b <;> simp only [mpGraph, mpMo, mpZ, mpObs] at hmo hne ⊢ <;> tauto
  · exact False.elim ((mp_kein_dob a b) h)
  · exact False.elim ((mp_kein_rmw a) h.1)
  · exact False.elim ((mp_kein_bob a b) h)

def mpRang (a : MpEv) : Nat :=
  match a with | ix => 0 | iy => 0 | wf => 1 | f1 => 1 | rF => 2 | f2 => 2 | rD => 3 | wd => 4

theorem mp_rang_intern_closed (a b : MpEv) (h : mpIntern a b) : mpRang a < mpRang b := by
  cases a <;> cases b <;>
    simp only [mpRang, mpIntern, mpPo, mpRb, mpMo, mpRf, mpLab] at h ⊢ <;> tauto

theorem mp_rang_intern (a b : MpEv) (h : mpGraph.internSchritt a b) : mpRang a < mpRang b :=
  mp_rang_intern_closed a b (mp_intern h)

theorem mp_rang_ob_closed (a b : MpEv) (h : mpObs a b) : mpRang a < mpRang b := by
  cases a <;> cases b <;> simp only [mpRang, mpObs] at h ⊢ <;> tauto

theorem mp_rang_ob (a b : MpEv) (h : mpGraph.obSchritt mpZ a b) : mpRang a < mpRang b :=
  mp_rang_ob_closed a b (mp_ob_schritt h)

theorem mp_konsistent : mpGraph.AArch64Konsistent mpZ :=
  aarch64_konsistent_von_rang mp_wf mpRang mp_rang_intern mpRang mp_rang_ob
    (by intro w u w' hrf hu; exact False.elim ((mp_kein_rmw u) hu))
    (by intro w u hrf hu; exact False.elim ((mp_kein_rmw u) hu))

theorem mp_vollstaendig : mpGraph.Vollstaendig := by
  intro r hr
  cases r with
  | ix | iy | wd | wf | f1 | f2 => exact (hr : False).elim
  | rF => exact ⟨wf, Or.inl ⟨rfl, rfl⟩⟩
  | rD => exact ⟨ix, Or.inr ⟨rfl, rfl⟩⟩

/-- **MP is allowed without ordering.** -/
def MpErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ G.Vollstaendig ∧
      ∃ wd wf rF rD : E, G.po wd wf ∧ G.rf wf rF ∧ G.po rF rD ∧ G.rb rD wd

theorem mp_erlaubt : MpErlaubtAussage := by
  refine ⟨MpEv, Bool, Nat, mpGraph, mpZ, mp_konsistent, mp_vollstaendig, wd, wf, rF, rD, ?_, ?_, ?_, ?_⟩
  · show mpPo wd wf
    decide
  · show mpRf wf rF
    decide
  · show mpPo rF rD
    decide
  · exact ⟨ix, Or.inr ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, by decide⟩

/-- **MP with the flag/data pair ordered is forbidden.** `s₁` orders the writes, `s₂` orders the
    reads; the flag read takes its value from the flag write by external `rf`, and the data read
    is older than the data write. -/
theorem mp_geordnet_verboten {E Ort Wert : Type} {G : Graph E Ort Wert} {Z : Zusatz E}
    (hk : G.AArch64Konsistent Z) {wd wf rF rD : E}
    (s₁ : G.obSchritt Z wd wf) (s₂ : G.obSchritt Z rF rD)
    (f : G.rf wf rF) (e₁ : ¬ Z.gleich wf rF) (rb : G.rb rD wd) (e₂ : ¬ Z.gleich rD wd) : False := by
  have o₁ : G.ob Z wd wf := ob_von_schritt s₁
  have o₂ : G.ob Z wf rF := ob_von_schritt (obs_von_rfe ⟨f, e₁⟩)
  have o₃ : G.ob Z rF rD := ob_von_schritt s₂
  have o₄ : G.ob Z rD wd := ob_von_schritt (obs_von_fre ⟨rb, e₂⟩)
  exact hk.extern wd (ob_trans (ob_trans (ob_trans o₁ o₂) o₃) o₄)

/-- MP with dmb st on the writer and dmb ishld on the reader is forbidden. -/
def MpDmbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wd wf rF rD f₁ f₂ : E,
      G.schreibt wd ∧ G.po wd f₁ ∧ Z.dmbSchreibe f₁ ∧ G.po f₁ wf ∧ G.schreibt wf ∧
        G.liest rF ∧ G.po rF f₂ ∧ Z.dmbLese f₂ ∧ G.po f₂ rD ∧ G.liest rD ∧
        G.rf wf rF ∧ G.rb rD wd ∧ ¬ Z.gleich wf rF ∧ ¬ Z.gleich rD wd

theorem mp_dmb_verboten : MpDmbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wd, wf, rF, rD, f₁, f₂,
    swd, p₁, hd₁, p₁', swf, lF, p₂, hd₂, p₂', lD, f, rb, e₁, e₂⟩
  exact mp_geordnet_verboten hk
    (bob_von_dmb_st ⟨swd, f₁, p₁, hd₁, p₁', swf⟩)
    (bob_von_dmb_ld ⟨lF, f₂, p₂, hd₂, p₂'⟩) f e₁ rb e₂

/-- MP with a release flag and an acquire flag read is forbidden. -/
def MpArVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : Zusatz E),
    G.AArch64Konsistent Z ∧ ∃ wd wf rF rD : E,
      G.istFreigabe wf ∧ G.po wd wf ∧ G.istAkquire rF ∧ G.po rF rD ∧
        G.rf wf rF ∧ G.rb rD wd ∧ ¬ Z.gleich wf rF ∧ ¬ Z.gleich rD wd

theorem mp_ar_verboten : MpArVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, wd, wf, rF, rD, fw, p₁, ar, p₂, f, rb, e₁, e₂⟩
  exact mp_geordnet_verboten hk (bob_von_freigabe ⟨p₁, fw⟩) (bob_von_akquire ⟨ar, p₂⟩)
    f e₁ rb e₂

end Gabbro.Core.Speicher
