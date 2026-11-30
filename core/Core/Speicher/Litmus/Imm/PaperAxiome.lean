/-
  File:      core/Core/Speicher/Litmus/Imm/PaperAxiome.lean
  Subject:   THE PAPER'S DEFINITION 3.11 read relation by relation, and the finding that the
             coherence axiom proposed in the brief is not the paper's axiom.

  Source: Podkopaev/Lahav/Vafeiadis, "Bridging the Gap between Programming Languages and Hardware
  Weak Memory Models", POPL 2019 (arXiv:1807.07892v3), section 3.1 and Definition 3.11.

  Definition 3.11 of the paper lists: (1) rf-completeness (`codom(rf) = R`), (2) co-totality,
  (3) coherence (`irreflexive(hb ; eco?)`), (4) atomicity (`rmw ∩ (fre ; coe) = ∅`), (5) global
  ordering (`acyclic(ar)`). Section 3.1 states coherence equivalently as
  `acyclic(hb|loc ∪ rf ∪ co ∪ fr)`. It explicitly introduces `acyclic(po|loc ∪ rf ∪ co ∪ fr)` as
  the HARDWARE form of coherence and says that language models strengthen it by replacing `po`
  with `hb`; IMM takes the strengthened form. So `ImmKonsistent.hb_irrefl` together with
  `ImmKonsistent.kohaerent` is exactly the paper's axiom, not a deviation.

  Finding: replacing that axiom by `acyclic(po|loc ∪ rf ∪ co ∪ fr)` would make `imm_to_rc11`
  false. `ImmPaperAussage` below is a proved counterexample: the strong-mode message-passing
  graph of Core.Speicher.Atom.NutzlastSchwach satisfies well-formedness, rf-completeness,
  SC-per-location, atomicity (vacuously), `acyclic(ar)` and the translation, yet violates RC11
  coherence. No semantic definition is changed here; this module records the finding in Lean.
-/
module

public import Core.Speicher.Litmus.Imm.RC11
public import Core.Speicher.Atom.NutzlastSchwach

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert)

/-- **SC-per-location in the hardware sense of the paper** (section 3.1, first paragraph):
    `po|loc ∪ rf ∪ co ∪ fr`. This is NOT IMM's coherence axiom; the paper's axiom uses `hb|loc`. -/
def immScPerLocSchritt (a b : E) : Prop :=
  G.immPoLoc a b ∨ G.rf a b ∨ G.mo a b ∨ G.rb a b

/-- **The claim that the paper's coherence axiom can be replaced by SC-per-location.** The
    proposition is FALSE; `immPaper` exhibits a counterexample. -/
def ImmPaperAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (I : immZusatz E),
    Nonempty E ∧ G.Wohlgeformt ∧
    (∀ r, G.liest r → ∃ w, G.rf w r) ∧
    Azyklisch (G.immScPerLocSchritt) ∧
    (∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u) ∧
    (∀ w u, G.rf w u → G.istRmw u → G.mo w u) ∧
    Azyklisch (G.immAr I) ∧ ImmZuRC11 G I ∧ ¬ G.Konsistent

/-- Thread ids of the six events of the message-passing graph: the two program-order pairs are
    internal, every reads-from and coherence edge between the two threads is external. -/
def stFaden : Atom.StEv → Nat
  | .ix => 0
  | .iy => 1
  | .wx => 2
  | .wy => 2
  | .ry => 3
  | .rx => 3

/- A rank that every SC-per-location edge increases. The five edges are `ix→rx` (rf), `ix→wx`
   (co), `rx→wx` (fr), `iy→wy` (co) and `wy→ry` (rf); there is no `po|loc` edge. -/
def stRangOrt : Atom.StEv → Nat
  | .ix => 0
  | .iy => 0
  | .wx => 2
  | .wy => 1
  | .ry => 2
  | .rx => 1

/- A rank that every `ar` edge increases. The four edges are `wx→wy` (release), `wy→ry` (rfe),
   `ry→rx` (acquire) and `ix→rx` (rfe). -/
def stRangAr : Atom.StEv → Nat
  | .ix => 0
  | .iy => 0
  | .wx => 1
  | .wy => 2
  | .ry => 3
  | .rx => 4

/-- The IMM event facts of the strong-mode graph: thread identity, no dependencies, release/acquire
    from the strong modes, no fences, no strong writes. -/
def stZusatz : immZusatz Atom.StEv where
  gleich := fun a b => stFaden a = stFaden b
  addr := fun _ _ => False
  data := fun _ _ => False
  ctrl := fun _ _ => False
  casdep := fun _ _ => False
  exklusiv := fun _ => False
  freigabe := fun a => a = .wy
  akquire := fun a => a = .ry
  scFence := fun _ => False
  stark := fun _ => False

theorem stRfVoll : ∀ r, (Atom.stGraph .ra .ra).liest r → ∃ w, (Atom.stGraph .ra .ra).rf w r := by
  intro r hl
  cases r <;> simp only [Atom.stGraph, Atom.stLab, Graph.liest, Art.liest] at hl
  · exact ⟨.wy, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.ix, Or.inr ⟨rfl, rfl⟩⟩

theorem stScPerLocSchritt_rang {a b : Atom.StEv}
    (h : (Atom.stGraph .ra .ra).immScPerLocSchritt a b) : stRangOrt a < stRangOrt b := by
  rcases h with hpl | hrf | hmo | hrb
  · rcases hpl.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hneq : (false : Bool) = true := by
        simpa only [Atom.stGraph, Atom.stLab, Graph.ort] using hpl.2
      cases hneq
    · have hneq : (true : Bool) = false := by
        simpa only [Atom.stGraph, Atom.stLab, Graph.ort] using hpl.2
      cases hneq
  · rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hmo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · obtain ⟨rfl, rfl⟩ := Atom.stGraph_rb hrb
    decide

theorem stScPerLocAzyklisch : Azyklisch ((Atom.stGraph .ra .ra).immScPerLocSchritt) :=
  azyklisch_von_rang stRangOrt (fun a b h => stScPerLocSchritt_rang h)

theorem stKeinDepsSchritt {a b : Atom.StEv}
    (h : (Atom.stGraph .ra .ra).immDepsSchritt stZusatz a b) : False := by
  rcases h with h | h | ⟨x, hax, _⟩ | h | ⟨hex, _⟩
  · exact h
  · exact h
  · exact hax
  · exact h
  · exact hex

theorem stKeinRfi {a b : Atom.StEv} (h : (Atom.stGraph .ra .ra).immRfi stZusatz a b) : False := by
  rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by decide : stFaden .wy ≠ stFaden .ry) h.2
  · exact (by decide : stFaden .ix ≠ stFaden .rx) h.2

theorem stKeinPpoSchritt {a b : Atom.StEv}
    (h : (Atom.stGraph .ra .ra).immPpoSchritt stZusatz a b) : False := by
  rcases h with ⟨_, hd | hrfi⟩
  · exact stKeinDepsSchritt hd
  · exact stKeinRfi hrfi

theorem stArSchritt_rang {a b : Atom.StEv}
    (h : (Atom.stGraph .ra .ra).immAr stZusatz a b) : stRangAr a < stRangAr b := by
  rcases h with hrfe | hbob | hppo | hdet | hpsc | hst
  · rcases hrfe.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · rcases hbob with hb | hb | hb | hb | hb
    · have hbwy : b = .wy := hb.2
      subst b
      obtain ⟨h1, _⟩ | ⟨_, hfalse⟩ := hb.1
      · subst a
        decide
      · cases hfalse
    · have hary : a = .ry := hb.1
      subst a
      obtain ⟨hfalse, _⟩ | ⟨_, rfl⟩ := hb.2
      · cases hfalse
      · decide
    · exact False.elim (Atom.stGraph_kein_zaun .ra .ra b hb.2)
    · exact False.elim (Atom.stGraph_kein_zaun .ra .ra a hb.1)
    · have haw : a = .wy := hb.1
      subst a
      rcases hb.2.1.1 with hpo | hpo
      · cases hpo.1
      · cases hpo.1
  · obtain ⟨hpfad, _⟩ := hppo
    obtain ⟨_, hstep⟩ := transGen_kopf hpfad
    exact False.elim (stKeinPpoSchritt hstep)
  · rcases hdet with ⟨hpo, w, hcoe, _⟩
    rcases hpo with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hcoe.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · cases h1
    · rcases hcoe.1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · cases h1
      · cases h1
  · exact False.elim hpsc.1
  · exact False.elim hst.1

theorem stArAzyklisch : Azyklisch ((Atom.stGraph .ra .ra).immAr stZusatz) :=
  azyklisch_von_rang stRangAr (fun a b h => stArSchritt_rang h)

/-- The translation holds over the strong-mode graph. -/
theorem stZusatzUebersetzung : ImmZuRC11 (Atom.stGraph .ra .ra) stZusatz where
  gleich_refl := by intro a; rfl
  gleich_symm := by intro a b h; exact h.symm
  gleich_trans := by intro a b c h h'; exact h.trans h'
  gleich_po := by
    intro a b h
    cases a <;> cases b <;>
      simp only [stFaden, stZusatz, Atom.stGraph, Atom.stPo, Nat.reduceEqDiff, reduceCtorEq] at h ⊢ <;>
      first | exact h | decide
  rf_intern_po := by
    intro a b hrf hg
    have hne : stFaden a ≠ stFaden b := by
      rcases hrf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    exact False.elim (hne hg)
  akq := by
    intro a hl hst
    cases a <;>
      simp only [Atom.stGraph, Atom.stLab, Graph.modus, Modus.stark, Graph.liest, Art.liest,
        reduceCtorEq] at hl hst ⊢ <;>
      first | rfl | exact False.elim hl | exact False.elim hst
  frg := by
    intro a hs hst
    cases a <;>
      simp only [Atom.stGraph, Atom.stLab, Graph.modus, Modus.stark, Graph.schreibt, Art.schreibt,
        reduceCtorEq] at hs hst ⊢ <;>
      first | rfl | exact False.elim hst | exact False.elim hs
  ctrl := by
    intro a b hp hl hs hn
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (by simpa only [Atom.stGraph, Atom.stLab, Graph.liest, Art.liest] using hl)
    · have hst : ((Atom.stGraph .ra .ra).modus .ry).stark := by
        simp only [Atom.stGraph, Atom.stLab, Graph.modus, Modus.stark]
      exact False.elim (hn hst)
  scZaun := by
    intro a hz
    exact False.elim (Atom.stGraph_kein_zaun .ra .ra a hz.1)
  scBasisInAr := by
    intro a b h
    rcases h with ⟨_, _, _, hl, _⟩
    rcases hl with ⟨hsc, _⟩ | ⟨hz, _⟩
    · exfalso
      cases a <;> simp only [Atom.stGraph, Atom.stLab, Graph.sc, Graph.modus] at hsc <;> cases hsc
    · exact False.elim (Atom.stGraph_kein_zaun .ra .ra a hz.1)

/-- The strong-mode graph is not RC11-consistent: the payload write happens before the stale
    payload read, which reads from a write earlier in modification order. -/
theorem stNichtKonsistent : ¬ (Atom.stGraph .ra .ra).Konsistent := by
  intro hk
  have hsw : (Atom.stGraph .ra .ra).sw .wy .ry := by
    apply Graph.sw_direkt (Atom.stGraph_wf .ra .ra)
    · exact Or.inl ⟨rfl, rfl⟩
    · simp only [Atom.stGraph, Atom.stLab, Graph.modus, Modus.stark]
    · simp only [Atom.stGraph, Atom.stLab, Graph.modus, Modus.stark]
  have hrb : (Atom.stGraph .ra .ra).rb .rx .wx := by
    refine ⟨.ix, ?_, ?_, ?_⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · decide
  exact Graph.mp_verboten hk (show Atom.stPo .wx .wy by decide) hsw
    (show Atom.stPo .ry .rx by decide) hrb

/-- **The brief's proposed "correction" is refuted.** Every axiom it asks IMM to keep is satisfied;
    RC11 coherence is not. `imm_to_rc11` would be false under that definition. -/
theorem immPaper : ImmPaperAussage := by
  refine ⟨Atom.StEv, Bool, Nat, Atom.stGraph .ra .ra, stZusatz, ⟨.ix⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Atom.stGraph_wf .ra .ra
  · exact stRfVoll
  · exact stScPerLocAzyklisch
  · intro w u w' hrf hu hmo hmo'
    exact False.elim (Atom.stGraph_kein_rmw .ra .ra u hu)
  · intro w u hrf hu
    exact False.elim (Atom.stGraph_kein_rmw .ra .ra u hu)
  · exact stArAzyklisch
  · exact stZusatzUebersetzung
  · exact stNichtKonsistent

end Graph

end Gabbro.Core.Speicher
