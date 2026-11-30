/-
  File:      core/Core/Speicher/Litmus/Lowering.X86Tso.KonkretKonsistent.lean
  Subject:   The target witness graph is x86-TSO consistent. Every edge of preserved order and of
             the three external communication relations raises a rank, which gives acyclicity;
             extended coherence also raises the rank, which gives coherence. The remaining
             well-formedness fields are finite checks on the ten target events.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Konkret

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- All target relations increase this rank: the four contexts are laid out so that no edge can
    go back, including the MFENCE inserted after the `seq_cst` write. -/
def txRang : TxEreignis → Nat
  | .xi' => 0
  | .nfr => 1
  | .wr' => 2
  | .rr' => 3
  | .nfa => 4
  | .fs' => 5
  | .ws' => 6
  | .zs => 7
  | .ns' => 8
  | .ru' => 9

local macro "tx_klein" : tactic => `(tactic| simp only [txPo, txMo, txRf, txLab, txRang, Art.schreibt, Art.liest, reduceCtorEq, ne_eq, not_false_eq_true, not_true_eq_false, false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true, false_implies, true_implies, imp_true_iff] <;> decide)

theorem tx_po_rang {a b : TxEreignis} (h : txPo a b) : txRang a < txRang b := by
  revert h
  cases a <;> cases b <;> tx_klein

theorem tx_mo_rang {a b : TxEreignis} (h : txMo a b) : txRang a < txRang b := by
  revert h
  cases a <;> cases b <;> tx_klein

theorem tx_rf_rang {a b : TxEreignis} (h : txRf a b) : txRang a < txRang b := by
  revert h
  cases a <;> cases b <;> tx_klein

theorem tx_rb_rang {r w : TxEreignis} (h : txGraph.rb r w) : txRang r < txRang w := by
  rcases h with ⟨w', hrf, hmo, hne⟩
  change txRf w' r at hrf
  change txMo w' w at hmo
  cases w' <;> simp only [txRf, txMo, reduceCtorEq, false_and, and_false, true_and,
    and_true, false_or, or_false] at hrf hmo
  all_goals first
    | contradiction
    | (subst r; rcases hmo with rfl | rfl <;> decide)
    | (subst w; rcases hrf with rfl | rfl <;> (first | decide | contradiction))

theorem tx_eco_schritt_rang {a b : TxEreignis} (h : txGraph.ecoSchritt a b) :
    txRang a < txRang b := by
  rcases h with hrf | hmo | hrb
  · exact tx_rf_rang hrf
  · exact tx_mo_rang hmo
  · exact tx_rb_rang hrb

theorem tx_eco_rang {a b : TxEreignis} (h : txGraph.eco a b) : txRang a < txRang b := by
  induction h with
  | single h => exact tx_eco_schritt_rang h
  | tail _ h2 ih => exact Nat.lt_trans ih (tx_eco_schritt_rang h2)

theorem tx_ghb_schritt_rang {a b : TxEreignis} (h : txGraph.ghbSchritt a b) :
    txRang a < txRang b := by
  rcases h with hppo | hrfe | hfre | hcoe
  · exact tx_po_rang hppo.1
  · exact tx_rf_rang hrfe.1
  · exact tx_rb_rang hfre.1
  · exact tx_mo_rang hcoe.1

theorem tx_ghb_rang {a b : TxEreignis} (h : txGraph.ghb a b) : txRang a < txRang b := by
  induction h with
  | single h => exact tx_ghb_schritt_rang h
  | tail _ h2 ih => exact Nat.lt_trans ih (tx_ghb_schritt_rang h2)

theorem tx_ghb_azyklisch : Azyklisch txGraph.ghb :=
  azyklisch_von_rang txRang (fun a b h => tx_ghb_rang h)

theorem tx_po_trans : ∀ a b c, txPo a b → txPo b c → txPo a c := by
  intro a b c hp hq
  change txPo a c
  revert hp hq
  cases a <;> cases b <;> cases c <;> decide

theorem tx_po_irrefl : ∀ a, ¬ txPo a a := by
  intro a
  cases a <;> tx_klein

theorem tx_rf_schreibt : ∀ w r, txRf w r → (txLab w).art.schreibt := by
  intro w r h
  revert h
  cases w <;> cases r <;> tx_klein

theorem tx_rf_liest : ∀ w r, txRf w r → (txLab r).art.liest := by
  intro w r h
  revert h
  cases w <;> cases r <;> tx_klein

theorem tx_rf_wert : ∀ w r, txRf w r → (txLab w).geschrieben = (txLab r).gelesen := by
  intro w r h
  revert h
  cases w <;> cases r <;> tx_klein

theorem tx_rf_eindeutig : ∀ w w' r, txRf w r → txRf w' r → w = w' := by
  intro w w' r h h'
  revert h h'
  cases w <;> cases w' <;> cases r <;> decide

theorem tx_mo_schreibt : ∀ a b, txMo a b → (txLab a).art.schreibt ∧ (txLab b).art.schreibt := by
  intro a b h
  revert h
  cases a <;> cases b <;> tx_klein

theorem tx_mo_trans : ∀ a b c, txMo a b → txMo b c → txMo a c := by
  intro a b c h h'
  change txMo a c
  revert h h'
  cases a <;> cases b <;> cases c <;> decide

theorem tx_mo_irrefl : ∀ a, ¬ txMo a a := by
  intro a
  cases a <;> tx_klein

theorem tx_mo_total : ∀ a b, (txLab a).art.schreibt → (txLab b).art.schreibt →
    (txLab a).ort = (txLab b).ort → a ≠ b → txMo a b ∨ txMo b a := by
  intro a b ha hb ho hne
  revert ha hb hne
  cases a <;> cases b <;> tx_klein

theorem tx_rmw_nicht_na : ∀ a, (txLab a).art = .rmw → (txLab a).modus ≠ .na := by
  intro a h
  revert h
  cases a <;> tx_klein

theorem tx_wf : txGraph.Wohlgeformt where
  po_trans := tx_po_trans
  po_irrefl := tx_po_irrefl
  rf_schreibt := tx_rf_schreibt
  rf_liest := tx_rf_liest
  rf_ort := by
    intro w r h
    cases w <;> cases r <;> rfl
  rf_wert := tx_rf_wert
  rf_eindeutig := tx_rf_eindeutig
  mo_schreibt := tx_mo_schreibt
  mo_ort := by
    intro a b h
    cases a <;> cases b <;> rfl
  mo_trans := tx_mo_trans
  mo_irrefl := tx_mo_irrefl
  mo_total := tx_mo_total
  rmw_nicht_na := tx_rmw_nicht_na

theorem txXtsoKonsistent : txGraph.XtsoKonsistent where
  wf := tx_wf
  ghb := tx_ghb_azyklisch
  kohaerent := by
    intro a b hp ho he
    exact Nat.lt_asymm (tx_po_rang hp) (tx_eco_rang he)
  fifo := by
    intro a b hp ha hb ho
    change txPo a b at hp
    change (txLab a).art.schreibt at ha
    change (txLab b).art.schreibt at hb
    change txMo a b
    revert hp ha hb
    cases a <;> cases b <;> tx_klein
  atomar := by
    intro w u w' hrf hu hmo hmo'
    change txRf w u at hrf
    change (txLab u).art = .rmw at hu
    change txMo w w' at hmo
    change txMo w' u at hmo'
    cases u <;> simp only [txLab, reduceCtorEq] at hu
    case ru' =>
      rcases hrf with ⟨_, hf⟩ | ⟨_, hf⟩ | ⟨hw, _⟩
      · cases hf
      · cases hf
      · subst w
        rcases hmo with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hw'⟩
        all_goals first
          | cases hf
          | (subst w'; rcases hmo' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h)
    all_goals contradiction
  liest_vorher := by
    intro w u hrf hu
    change txRf w u at hrf
    change (txLab u).art = .rmw at hu
    change txMo w u
    revert hrf hu
    cases w <;> cases u <;> tx_klein

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
