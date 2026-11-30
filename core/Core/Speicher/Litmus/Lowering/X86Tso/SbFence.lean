/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/SbFence.lean
  Subject:   Store buffering with `seq_cst` fences as a satisfiable x86-TSO execution. Each thread
             writes, executes MFENCE, then reads; both reads see the other thread's write. The
             fence preserves the write-to-read order, so the execution is TSO consistent and the
             lowering with SC fences is not vacuous on the SB shape.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.ZeugeAussagen

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- The two initial writes and the two fenced threads `write; MFENCE; read`. -/
inductive SbFEv where
  | ix | iy | aw | af | ar | bw | bf | br
  deriving DecidableEq, Repr

def sbfLab : SbFEv → Etikett Bool Nat
  | .ix => ⟨.schreiben, false, .rlx, 0, 0⟩
  | .iy => ⟨.schreiben, true, .rlx, 0, 0⟩
  | .aw => ⟨.schreiben, false, .rlx, 0, 1⟩
  | .af => ⟨.zaun, false, .sc, 0, 0⟩
  | .ar => ⟨.lesen, true, .rlx, 1, 0⟩
  | .bw => ⟨.schreiben, true, .rlx, 0, 1⟩
  | .bf => ⟨.zaun, false, .sc, 0, 0⟩
  | .br => ⟨.lesen, false, .rlx, 1, 0⟩

abbrev sbfPo (a b : SbFEv) : Prop :=
  (a = .ix ∧ b ≠ .ix) ∨
    (a = .iy ∧ (b = .aw ∨ b = .af ∨ b = .ar ∨ b = .bw ∨ b = .bf ∨ b = .br)) ∨
    (a = .aw ∧ (b = .af ∨ b = .ar)) ∨ (a = .af ∧ b = .ar) ∨
    (a = .bw ∧ (b = .bf ∨ b = .br)) ∨ (a = .bf ∧ b = .br)

abbrev sbfRf (a b : SbFEv) : Prop := (a = .aw ∧ b = .br) ∨ (a = .bw ∧ b = .ar)

abbrev sbfMo (a b : SbFEv) : Prop := (a = .ix ∧ b = .aw) ∨ (a = .iy ∧ b = .bw)

def sbfGraph : Graph SbFEv Bool Nat := ⟨sbfLab, sbfPo, sbfRf, sbfMo⟩

def sbfRang : SbFEv → Nat
  | .ix => 0
  | .iy => 1
  | .aw => 2
  | .bw => 3
  | .af => 4
  | .bf => 5
  | .ar => 6
  | .br => 7

theorem sbf_po_rang {a b : SbFEv} (h : sbfPo a b) : sbfRang a < sbfRang b := by
  revert h
  cases a <;> cases b <;> decide

theorem sbf_mo_rang {a b : SbFEv} (h : sbfMo a b) : sbfRang a < sbfRang b := by
  revert h
  cases a <;> cases b <;> decide

theorem sbf_rf_rang {a b : SbFEv} (h : sbfRf a b) : sbfRang a < sbfRang b := by
  revert h
  cases a <;> cases b <;> decide

theorem sbf_rb_leer {r w : SbFEv} (h : sbfGraph.rb r w) : False := by
  change ∃ w', sbfRf w' r ∧ sbfMo w' w ∧ r ≠ w at h
  rcases h with ⟨w', hrf, hmo, hne⟩
  revert hrf hmo hne
  cases w' <;> cases r <;> cases w <;> decide

theorem sbf_eco_schritt_rang {a b : SbFEv} (h : sbfGraph.ecoSchritt a b) :
    sbfRang a < sbfRang b := by
  rcases h with hrf | hmo | hrb
  · exact sbf_rf_rang hrf
  · exact sbf_mo_rang hmo
  · exact False.elim (sbf_rb_leer hrb)

theorem sbf_eco_rang {a b : SbFEv} (h : sbfGraph.eco a b) : sbfRang a < sbfRang b := by
  induction h with
  | single h => exact sbf_eco_schritt_rang h
  | tail _ h2 ih => exact Nat.lt_trans ih (sbf_eco_schritt_rang h2)

theorem sbf_ghb_schritt_rang {a b : SbFEv} (h : sbfGraph.ghbSchritt a b) :
    sbfRang a < sbfRang b := by
  rcases h with hppo | hrfe | hfre | hcoe
  · exact sbf_po_rang hppo.1
  · exact sbf_rf_rang hrfe.1
  · exact False.elim (sbf_rb_leer hfre.1)
  · exact sbf_mo_rang hcoe.1

theorem sbf_ghb_rang {a b : SbFEv} (h : sbfGraph.ghb a b) : sbfRang a < sbfRang b := by
  induction h with
  | single h => exact sbf_ghb_schritt_rang h
  | tail _ h2 ih => exact Nat.lt_trans ih (sbf_ghb_schritt_rang h2)

theorem sbf_ghb_azyklisch : Azyklisch sbfGraph.ghb :=
  azyklisch_von_rang sbfRang (fun a b h => sbf_ghb_rang h)

theorem sbf_wf : sbfGraph.Wohlgeformt where
  po_trans := by
    intro a b c hp hq
    change sbfPo a b at hp
    change sbfPo b c at hq
    change sbfPo a c
    revert hp hq
    cases a <;> cases b <;> cases c <;> decide
  po_irrefl := by
    intro a
    change ¬ sbfPo a a
    cases a <;> decide
  rf_schreibt := by
    intro w r h
    change sbfRf w r at h
    change (sbfLab w).art.schreibt
    revert h
    cases w <;> cases r <;> decide
  rf_liest := by
    intro w r h
    change sbfRf w r at h
    change (sbfLab r).art.liest
    revert h
    cases w <;> cases r <;> decide
  rf_ort := by
    intro w r h
    cases w <;> cases r <;> simp only [sbfLab]
  rf_wert := by
    intro w r h
    change sbfRf w r at h
    revert h
    cases w <;> cases r <;> decide
  rf_eindeutig := by
    intro w w' r h h' hne
    change sbfRf w r at h
    change sbfRf w' r at h'
    revert h h'
    cases w <;> cases w' <;> cases r <;> decide
  mo_schreibt := by
    intro a b h
    change sbfMo a b at h
    change (sbfLab a).art.schreibt ∧ (sbfLab b).art.schreibt
    revert h
    cases a <;> cases b <;> decide
  mo_ort := by
    intro a b h
    cases a <;> cases b <;> simp only [sbfLab]
  mo_trans := by
    intro a b c h h'
    change sbfMo a b at h
    change sbfMo b c at h'
    change sbfMo a c
    revert h h'
    cases a <;> cases b <;> cases c <;> decide
  mo_irrefl := by
    intro a
    change ¬ sbfMo a a
    cases a <;> decide
  mo_total := by
    intro a b ha hb ho hne
    change (sbfLab a).art.schreibt at ha
    change (sbfLab b).art.schreibt at hb
    change sbfMo a b ∨ sbfMo b a
    revert ha hb hne
    cases a <;> cases b <;> decide
  rmw_nicht_na := by
    intro a h
    change (sbfLab a).art = .rmw at h
    cases a <;> decide

theorem sbfXtsoKonsistent : sbfGraph.XtsoKonsistent where
  wf := sbf_wf
  ghb := sbf_ghb_azyklisch
  kohaerent := by
    intro a b hp ho he
    exact Nat.lt_asymm (sbf_po_rang hp) (sbf_eco_rang he)
  fifo := by
    intro a b hp ha hb ho
    change sbfPo a b at hp
    change (sbfLab a).art.schreibt at ha
    change (sbfLab b).art.schreibt at hb
    change sbfMo a b
    revert hp ha hb
    cases a <;> cases b <;> decide
  atomar := by
    intro w u w' hrf hu hmo hmo'
    exact hmo'
  liest_vorher := by
    intro w u hrf hu
    change sbfRf w u at hrf
    change (sbfLab u).art = .rmw at hu
    change sbfMo w u
    revert hrf hu
    cases w <;> cases u <;> decide

/-- **SB with SC fences is x86-TSO consistent.** The lowering to itself is valid, both threads
    have an `seq_cst` fence between their write and their read, and the two writes are in different
    contexts. -/
def XLowerSbScFenceKonsistentAussage : Prop :=
  ∃ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g ∧ G.XtsoKonsistent ∧
    ∃ wx₁ f₁ r₁ wx₂ f₂ r₂ : F,
      H.schreibt wx₁ ∧ H.istSCZaun f₁ ∧ H.liest r₁ ∧ H.po wx₁ f₁ ∧ H.po f₁ r₁ ∧
      H.schreibt wx₂ ∧ H.istSCZaun f₂ ∧ H.liest r₂ ∧ H.po wx₂ f₂ ∧ H.po f₂ r₂ ∧
      ¬ H.po wx₁ wx₂ ∧ ¬ H.po wx₂ wx₁

theorem xlower_sb_scFence_konsistent : XLowerSbScFenceKonsistentAussage := by
  refine ⟨SbFEv, SbFEv, Bool, Nat, sbfGraph, sbfGraph, id, ?_, sbfXtsoKonsistent, ?_⟩
  · exact {
      inj := fun a b h => h
      lab := fun a h => rfl
      zaun := by
        intro a hz hnsc
        change (sbfLab a).art = .zaun at hz
        change ¬ ((sbfLab a).art = .zaun ∧ (sbfLab a).modus = .sc) at hnsc
        change ¬ (sbfGraph.liest a) ∧ ¬ (sbfGraph.schreibt a) ∧ ¬ (sbfGraph.barriere a)
        cases a <;> simp only [sbfLab, Graph.liest, Graph.schreibt, Graph.barriere,
          Graph.istZaun, Graph.istRmw, Art.liest, Art.schreibt, reduceCtorEq] at hz hnsc ⊢ <;>
          contradiction
      po := fun a b => Iff.rfl
      rf := fun a b => Iff.rfl
      mo := fun a b => Iff.rfl
      scSchreiben := by
        intro a b hs hsc hp
        change (sbfLab a).art.schreibt at hs
        change (sbfLab a).modus = .sc at hsc
        cases a <;> simp only [sbfLab, Art.schreibt, reduceCtorEq] at hs hsc <;> contradiction
      scZaun := by
        intro a hz
        change (sbfLab a).art = .zaun ∧ (sbfLab a).modus = .sc at hz
        change (sbfLab a).art = .zaun
        exact hz.1
    }
  · refine ⟨.aw, .af, .ar, .bw, .bf, .br, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (sbfLab .aw).art.schreibt
      decide
    · change (sbfLab .af).art = .zaun ∧ (sbfLab .af).modus = .sc
      decide
    · change (sbfLab .ar).art.liest
      decide
    · change sbfPo .aw .af
      decide
    · change sbfPo .af .ar
      decide
    · change (sbfLab .bw).art.schreibt
      decide
    · change (sbfLab .bf).art = .zaun ∧ (sbfLab .bf).modus = .sc
      decide
    · change (sbfLab .br).art.liest
      decide
    · change sbfPo .bw .bf
      decide
    · change sbfPo .bf .br
      decide
    · change ¬ sbfPo .aw .bw
      decide
    · change ¬ sbfPo .bw .aw
      decide

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
