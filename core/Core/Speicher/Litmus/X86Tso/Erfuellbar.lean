/-
  File:      core/Core/Speicher/Litmus/X86Tso/Erfuellbar.lean
  Subject:   The allowed x86-TSO outcome (store buffering) as a concrete consistent execution,
             and the satisfiability lemma of `XtsoKonsistent`: a nonempty execution with two
             contexts whose preserved order never closes a cycle.

  The graph, its well-formedness, its `eco` closure and its completeness are the M3
  store-buffering graph of `Core.Speicher.Trennung`; only the x86-TSO consistency verdict is new.
-/
module

public import Core.Speicher.Trennung
public import Core.Speicher.Litmus.Sb
public import Core.Speicher.Litmus.X86Tso.Modell

@[expose] public section

namespace Gabbro.Core.Speicher

open SbEv

/-! ## The small relations of the store-buffering graph -/

/-- The preserved program order of the store-buffering graph (the two write/read edges are
    dropped: they are writes followed by reads of the other location). -/
abbrev sbPpoKlein (a b : SbEv) : Prop :=
  (a = ix ∧ (b = iy ∨ b = a1 ∨ b = a2 ∨ b = b2)) ∨
    (a = iy ∧ (b = a1 ∨ b = b1 ∨ b = a2))

/-- Its external from-read edges: the two reads miss the other context's write. -/
abbrev sbFreKlein (a b : SbEv) : Prop :=
  (a = b1 ∧ b = a2) ∨ (a = b2 ∧ b = a1)

/-- The transitive global-happens-before of that graph (a1 and a2 are sinks). -/
abbrev sbGhbKlein (a b : SbEv) : Prop :=
  (a = ix ∧ b ≠ ix) ∨ (a = iy ∧ (b = a1 ∨ b = a2 ∨ b = b1)) ∨
    (a = b1 ∧ b = a2) ∨ (a = b2 ∧ b = a1)

theorem sb_ppo_klein {m : Modus} {a b : SbEv} (h : (sbGraph m).ppo a b) : sbPpoKlein a b := by
  revert h
  change sbPo a b ∧
      ((sbLab m a).ort = (sbLab m b).ort ∨
        ¬ ((sbLab m a).art.schreibt ∧ (sbLab m b).art.liest) ∨
        ((sbLab m a).art = .zaun ∨ (sbLab m a).art = .rmw) ∨
        ((sbLab m b).art = .zaun ∨ (sbLab m b).art = .rmw)) →
    sbPpoKlein a b
  cases m <;> cases a <;> cases b <;> simp only [sbLab, Art.schreibt, Art.liest, sbPo, sbMo, sbEco, reduceCtorEq] <;> decide

theorem sb_kein_rfe {m : Modus} {a b : SbEv} (h : (sbGraph m).rfe a b) : False := by
  change sbRf a b ∧ ¬ (a = b ∨ sbPo a b ∨ sbPo b a) at h
  rcases h with ⟨hrf, hext⟩
  revert hrf hext
  cases a <;> cases b <;> simp only [sbRf, sbPo, reduceCtorEq] <;> decide

theorem sb_fre_klein {m : Modus} {a b : SbEv} (h : (sbGraph m).fre a b) : sbFreKlein a b := by
  change (∃ w', sbRf w' a ∧ sbMo w' b ∧ a ≠ b) ∧ ¬ (a = b ∨ sbPo a b ∨ sbPo b a) at h
  rcases h with ⟨⟨w', hrf, hmo, hne⟩, hext⟩
  revert hrf hmo hne hext
  cases w' <;> cases a <;> cases b <;> simp only [sbRf, sbMo, sbPo, sbFreKlein, reduceCtorEq, ne_eq, not_false_eq_true, not_true_eq_false,
    false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true,
    false_implies, true_implies, imp_true_iff]

theorem sb_kein_coe {m : Modus} {a b : SbEv} (h : (sbGraph m).coe a b) : False := by
  change sbMo a b ∧ ¬ (a = b ∨ sbPo a b ∨ sbPo b a) at h
  rcases h with ⟨hmo, hext⟩
  revert hmo hext
  cases a <;> cases b <;> simp only [sbMo, sbPo, reduceCtorEq] <;> decide

theorem sb_ghb_schritt_klein {m : Modus} {a b : SbEv} (h : (sbGraph m).ghbSchritt a b) :
    sbPpoKlein a b ∨ sbFreKlein a b := by
  change (sbGraph m).ppo a b ∨ (sbGraph m).rfe a b ∨ (sbGraph m).fre a b ∨
      (sbGraph m).coe a b at h
  rcases h with hp | hrfe | hfre | hcoe
  · exact Or.inl (sb_ppo_klein hp)
  · exact False.elim (sb_kein_rfe hrfe)
  · exact Or.inr (sb_fre_klein hfre)
  · exact False.elim (sb_kein_coe hcoe)

theorem sb_ghb_klein_trans (a b c : SbEv) : sbGhbKlein a b → sbGhbKlein b c → sbGhbKlein a c := by
  intro hab hbc
  revert hab hbc
  cases a <;> cases b <;> cases c <;> simp only [sbGhbKlein, reduceCtorEq] <;> decide

theorem sb_ghb_schritt_in_klein (a b : SbEv) :
    sbPpoKlein a b ∨ sbFreKlein a b → sbGhbKlein a b := by
  intro h
  revert h
  cases a <;> cases b <;> simp only [sbPpoKlein, sbFreKlein, sbGhbKlein, reduceCtorEq] <;> decide

theorem sb_ghb_in_klein {m : Modus} {a b : SbEv} (h : (sbGraph m).ghb a b) : sbGhbKlein a b :=
  transGen_von_trans sb_ghb_klein_trans
    (transGen_mono (fun x y hx => sb_ghb_schritt_in_klein x y (sb_ghb_schritt_klein hx)) h)

theorem sb_ghb_klein_irreflexiv (a : SbEv) : ¬ sbGhbKlein a a := by
  cases a <;> simp only [sbGhbKlein, reduceCtorEq, ne_eq, not_false_eq_true, not_true_eq_false,
    false_or, or_false, true_or, or_true, false_and, and_false, true_and, and_true]

theorem sb_ghb_azyklisch (m : Modus) : Azyklisch (sbGraph m).ghb := by
  intro a h
  have hk : Relation.TransGen sbGhbKlein a a :=
    transGen_mono (fun x y hx => sb_ghb_in_klein hx) h
  exact sb_ghb_klein_irreflexiv a (transGen_von_trans sb_ghb_klein_trans hk)

theorem sb_kohaerent (m : Modus) :
    ∀ a b, sbPo a b → (sbLab m a).ort = (sbLab m b).ort → ¬ (sbGraph m).eco b a := by
  intro a b hp ho he
  have he' := sb_eco he
  revert hp ho he'
  cases m <;> cases a <;> cases b <;> simp only [sbLab, Art.schreibt, Art.liest, sbPo, sbMo, sbEco, reduceCtorEq] <;> decide

theorem sb_fifo (m : Modus) :
    ∀ a b, sbPo a b → (sbLab m a).art.schreibt → (sbLab m b).art.schreibt →
      (sbLab m a).ort = (sbLab m b).ort → sbMo a b := by
  intro a b hp ha hb ho
  revert hp ha hb ho
  cases m <;> cases a <;> cases b <;> simp only [sbLab, Art.schreibt, Art.liest, sbPo, sbMo, sbEco, reduceCtorEq] <;> decide

/-- **The store-buffering graph is x86-TSO consistent, in every mode.** The hardware model does
    not read the access mode: x86 has no relaxed/acquire/release tiers at the hardware level. -/
def sbXtsoKonsistent (m : Modus) : (sbGraph m).XtsoKonsistent where
  wf := sb_wf m
  ghb := sb_ghb_azyklisch m
  kohaerent := sb_kohaerent m
  fifo := sb_fifo m
  atomar := by
    intro w u _ _ hu
    exact False.elim (sb_kein_rmw m u hu)
  liest_vorher := by
    intro w u _ hu
    exact False.elim (sb_kein_rmw m u hu)

/-! ## Statements -/

/-- **Store buffering is allowed in x86-TSO.** A consistent and complete execution has thread 1
    write `x` then read `y`, thread 2 write `y` then read `x`, and both reads missing the other
    thread's write (they take the initial value from their own view of memory). -/
def XTsoSbErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert),
    G.XtsoKonsistent ∧ G.Vollstaendig ∧
      ∃ a₁ b₁ a₂ b₂ : E, G.po a₁ b₁ ∧ G.po a₂ b₂ ∧ G.rb b₁ a₂ ∧ G.rb b₂ a₁

theorem xtso_sb_erlaubt : XTsoSbErlaubtAussage := by
  obtain ⟨hk, p₁, p₂, r₁, r₂⟩ := sb_ohne_sc_erlaubt .ra (by decide)
  exact ⟨SbEv, Bool, Nat, sbGraph .ra, sbXtsoKonsistent .ra, sb_vollstaendig .ra,
    a1, b1, a2, b2, p₁, p₂, r₁, r₂⟩

/-- **Satisfiability of x86-TSO consistency.** A nonempty execution with two contexts (events
    `a1` and `a2` are program-order incomparable) is consistent and complete: the consistency
    predicate is not empty and the forbidden outcomes below are not vacuously derived. -/
def XTsoErfuellbarAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert),
    G.XtsoKonsistent ∧ G.Vollstaendig ∧
      ∃ a b : E, a ≠ b ∧ ¬ G.po a b ∧ ¬ G.po b a

theorem xtso_erfuellbar : XTsoErfuellbarAussage := by
  refine ⟨SbEv, Bool, Nat, sbGraph .ra, sbXtsoKonsistent .ra, sb_vollstaendig .ra,
    a1, a2, ?_, ?_, ?_⟩
  · decide
  · change ¬ sbPo a1 a2
    decide
  · change ¬ sbPo a2 a1
    decide

end Gabbro.Core.Speicher
