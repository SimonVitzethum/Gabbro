/-
  File:      core/Core/Speicher/Litmus/X86Tso/Modell.lean
  Subject:   x86-TSO as a hardware row over the axiomatic memory model W: preserved program order
             (po without write-to-read across locations), external rf/fr/co, a global happens-before
             whose acyclicity is the hardware consistency, plus the per-thread write-buffer FIFO
             and atomicity side conditions.

  Source: P. Sewell et al., "x86-TSO: A Rigorous and Usable Programmer's Model for x86
  Multiprocessors", CACM 53(7), 2010; Owens/Sarkar/Sewell, "A Better x86 Memory Model: x86-TSO",
  TPHOLs 2009. The model is stated for the whole architecture: no vendor name occurs in any name,
  and whatever the source leaves undetermined (e.g. the exact timing of a buffer flush) is left
  free by the axiomatic formulation.

  Vocabulary: the existing `Graph` of `Core.Speicher` (lab/po/rf/mo), its `Wohlgeformt`, `rb` and
  `eco`; no second event vocabulary is introduced. Fences are the existing `.zaun` events; a
  LOCK'd update is an existing `.rmw` event. Since x86 has no separate acquire/release operations,
  all ordering comes from the global happens-before, MFENCE and LOCK (reported in `Aussagen.lean`).
-/
module

public import Core.Speicher.Konsistent

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert)

/-- Two events lie in one context exactly when program order relates them (program order is the
    total order of a context in a well-formed run). This is the standard `int` of the herd models. -/
def gleicherKontext (a b : E) : Prop := a = b ∨ G.po a b ∨ G.po b a

/-- Two events are external (in different contexts) when they are not in one context. -/
def extern (a b : E) : Prop := ¬ G.gleicherKontext a b

/-- A hardware barrier: MFENCE (a fence event) or a LOCK'd read-modify-write. -/
def barriere (a : E) : Prop := G.istZaun a ∨ G.istRmw a

/-- A plain write: writes but does not read (a LOCK'd update is a barrier, not a plain write). -/
def reinesSchreiben (a : E) : Prop := G.schreibt a ∧ ¬ G.liest a

/-- A plain read: reads but does not write. -/
def reinesLesen (a : E) : Prop := G.liest a ∧ ¬ G.schreibt a

/-- **Preserved program order of x86-TSO** (`po \ (W × R)` with implied barriers). Every
     program-order pair is preserved except a write followed by a read: the read may bypass the
     buffered write, even at the same location (store forwarding). A pair touching an MFENCE or a
     LOCK'd update is preserved in either direction; those are the implied barriers of
     Owens/Sarkar/Sewell 2009 and of `x86tso.cat`'s `implied`/`mfence`. Same-location coherence is
     NOT carried by `ppo` but by `kohaerent`/`fifo` below, exactly as in the published model's
     `acyclic (po-loc | amo | com)` axiom. -/
def ppo (a b : E) : Prop :=
  G.po a b ∧
    (¬ (G.schreibt a ∧ G.liest b) ∨ G.barriere a ∨ G.barriere b)

/-- External reads-from. -/
def rfe (a b : E) : Prop := G.rf a b ∧ G.extern a b

/-- External from-read (`rb` between the contexts of the reader and the later write). -/
def fre (a b : E) : Prop := G.rb a b ∧ G.extern a b

/-- External modification order. -/
def coe (a b : E) : Prop := G.mo a b ∧ G.extern a b

/-- One step of the global happens-before `ppo ∪ rfe ∪ fre ∪ coe`. -/
def ghbSchritt (a b : E) : Prop := G.ppo a b ∨ G.rfe a b ∨ G.fre a b ∨ G.coe a b

/-- **Global happens-before**, the transitive closure of the preserved order and the three
     external communication relations. Its acyclicity excludes SB only when a barrier drains
     the buffers, and excludes MP, LB, IRIW and 2+2W. -/
def ghb (a b : E) : Prop := Relation.TransGen G.ghbSchritt a b

/-- **x86-TSO consistency of an execution graph.**
    * `wf` -- the shape of `Core.Speicher`;
    * `ghb` -- the global happens-before is irreflexive (multi-copy atomicity);
    * `kohaerent` -- a read of a location cannot go backwards against a same-thread earlier
      access to that location (a read sees its own write buffer first);
    * `fifo` -- writes of one context to one location are flushed in program order (the write
      buffer is FIFO);
    * `atomar` / `liest_vorher` -- atomicity of a LOCK'd update. -/
structure XtsoKonsistent : Prop where
  wf : G.Wohlgeformt
  ghb : Azyklisch G.ghb
  kohaerent : ∀ a b, G.po a b → G.ort a = G.ort b → ¬ G.eco b a
  fifo : ∀ a b, G.po a b → G.schreibt a → G.schreibt b → G.ort a = G.ort b → G.mo a b
  atomar : ∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u
  liest_vorher : ∀ w u, G.rf w u → G.istRmw u → G.mo w u

/-! ## Building global-happens-before steps -/

theorem ghb_von_ppo {a b : E} (h : G.ppo a b) : G.ghb a b := .single (Or.inl h)

theorem ghb_von_rfe {a b : E} (h : G.rfe a b) : G.ghb a b := .single (Or.inr (Or.inl h))

theorem ghb_von_fre {a b : E} (h : G.fre a b) : G.ghb a b :=
  .single (Or.inr (Or.inr (Or.inl h)))

theorem ghb_von_coe {a b : E} (h : G.coe a b) : G.ghb a b :=
  .single (Or.inr (Or.inr (Or.inr h)))

theorem ghb_trans {a b c : E} (h1 : G.ghb a b) (h2 : G.ghb b c) : G.ghb a c :=
  Relation.TransGen.trans h1 h2

/-- A global-happens-before cycle contradicts consistency (`Azyklisch` closes once more). -/
theorem ghb_zyklisch (hxt : G.XtsoKonsistent) (a : E) (h : G.ghb a a) : False :=
  hxt.ghb a (.single h)

theorem ppo_von_po {a b : E} (p : G.po a b)
    (h : ¬ (G.schreibt a ∧ G.liest b) ∨ G.barriere a ∨ G.barriere b) :
    G.ppo a b := ⟨p, h⟩

theorem ppo_lesen_lesen {a b : E} (p : G.po a b) (ha : G.reinesLesen a) (hb : G.reinesLesen b) :
    G.ppo a b :=
  ⟨p, Or.inl (fun h => ha.2 h.1)⟩

theorem ppo_lesen_schreiben {a b : E} (p : G.po a b) (ha : G.reinesLesen a)
    (hb : G.reinesSchreiben b) : G.ppo a b :=
  ⟨p, Or.inl (fun h => ha.2 h.1)⟩

theorem ppo_schreiben_schreiben {a b : E} (p : G.po a b) (ha : G.reinesSchreiben a)
    (hb : G.reinesSchreiben b) : G.ppo a b :=
  ⟨p, Or.inl (fun h => hb.2 h.2)⟩

theorem ppo_vor_barriere {a b : E} (p : G.po a b) (hb : G.barriere b) : G.ppo a b :=
  ⟨p, Or.inr (Or.inr hb)⟩

theorem ppo_nach_barriere {a b : E} (p : G.po a b) (ha : G.barriere a) : G.ppo a b :=
  ⟨p, Or.inr (Or.inl ha)⟩

theorem rfe_von_rf {a b : E} (h : G.rf a b) (e : G.extern a b) : G.rfe a b := ⟨h, e⟩

theorem fre_von_rb {a b : E} (h : G.rb a b) (e : G.extern a b) : G.fre a b := ⟨h, e⟩

theorem coe_von_mo {a b : E} (h : G.mo a b) (e : G.extern a b) : G.coe a b := ⟨h, e⟩

theorem extern_ist_symmetrisch {a b : E} (h : G.extern a b) : G.extern b a := by
  intro hgl
  apply h
  rcases hgl with hba | hp | hp
  · exact Or.inl hba.symm
  · exact Or.inr (Or.inr hp)
  · exact Or.inr (Or.inl hp)

end Graph

end Gabbro.Core.Speicher
