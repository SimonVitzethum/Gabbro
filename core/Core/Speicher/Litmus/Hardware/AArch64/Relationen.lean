/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Relationen.lean
  Subject:   THE AARCH64 HARDWARE ROW: the axiomatic model of Pulte, Flur, Deacon, French, Sarkar
             and Sewell, "Simplifying ARM Concurrency" (POPL 2018), Section 7, written over the
             event structure of Core.Speicher (Graph, rf, mo, rb, Wohlgeformt). No new event type
             and no second vocabulary: po, rf, co and fr are G.po, G.rf, G.mo and G.rb.

  The model. With a64ca = fr | co, a64obs = a64rfe | a64fre | a64coe, and a64dob, a64aob, a64bob as in the published
  definition, ordered-before is a64ob = (a64obs | a64dob | a64aob | a64bob)+. A candidate execution is
  permitted iff internal visibility holds (po-loc | a64ca | rf acyclic), a64ob is irreflexive, and
  atomicity holds (no write between an update and the write it reads). The external/internal
  split and the dependency, ISB, DMB and acquirePC (Q) classes are not fields of Graph; they are
  carried as relations of the event structure in a64Zusatz and passed explicitly, so every fact
  about them stays decidable at the event level.

  Collapse caveat. The published model has two events for a read-modify-write (a read part and a
  write part) and puts rmw itself into a64aob. Core.Speicher has ONE event that both reads and
  writes, so the rmw clause of a64aob is absent; the atomicity clause is stated directly on that
  single event. No litmus case below uses rmw. ISB contributes only through the a64dob clause
  (ctrl | addr;po);[ISB];po;[R], exactly as the source says; it is not a barrier in a64bob.
-/
module

public import Core.Speicher.Konsistent
public import Core.Speicher.Einbettung

@[expose] public section

namespace Gabbro.Core.Speicher

/-- The extra event-structure relations of an AArch64 candidate execution: same-context
    (thread), address, data and control dependencies, the ISB event class, and the three DMB
    categories used by the published model (full, load-only, store-only). The last field is the
    acquirePC (Q) event class of the published model; it is a read of at most acquirePC strength. -/
structure a64Zusatz (E : Type) where
  gleich : E → E → Prop
  addr : E → E → Prop
  data : E → E → Prop
  ctrl : E → E → Prop
  isb : E → Prop
  dmbVoll : E → Prop
  dmbLese : E → Prop
  dmbSchreibe : E → Prop
  q : E → Prop

namespace Graph

variable {E Ort Wert : Type} (G : Graph E Ort Wert) (Z : a64Zusatz E)

/-- The identity relation restricted to a class of events. -/
def a64ident (p : E → Prop) (a b : E) : Prop := a = b ∧ p a

/-- Relational composition, written left to right. -/
def a64folge (r s : E → E → Prop) (a c : E) : Prop := ∃ b, r a b ∧ s b c

/-- Relational union. -/
def a64verein (r s : E → E → Prop) (a b : E) : Prop := r a b ∨ s a b

/-- A release event (STLR): a write of at least release strength. -/
def a64istFreigabe (a : E) : Prop := G.schreibt a ∧ (G.modus a).stark

/-- An acquire event (LDAR, with or without control dependence): a read of at least acquire
    strength. -/
def a64istAkquire (a : E) : Prop := G.liest a ∧ (G.modus a).stark

/-- An acquirePC event (LDAPR): the Q class of the published model. It is a read, but it is not
    at acquire strength, so it does not close `[L]; po; [A]`; it does take part in `[A | Q]`. -/
def a64istAkquirePC (a : E) : Prop := G.liest a ∧ Z.q a

/-- The published `[A | Q]` event class: an acquire or acquirePC read. -/
def a64istAkOderQ (a : E) : Prop := G.a64istAkquire a ∨ G.a64istAkquirePC Z a

/-- External reads-from. -/
def a64rfe (a b : E) : Prop := G.rf a b ∧ ¬ Z.gleich a b

/-- Internal reads-from. -/
def a64rfi (a b : E) : Prop := G.rf a b ∧ Z.gleich a b

/-- External from-read. -/
def a64fre (a b : E) : Prop := G.rb a b ∧ ¬ Z.gleich a b

/-- Internal from-read. -/
def a64fri (a b : E) : Prop := G.rb a b ∧ Z.gleich a b

/-- External coherence order. -/
def a64coe (a b : E) : Prop := G.mo a b ∧ ¬ Z.gleich a b

/-- Internal coherence order. -/
def a64coi (a b : E) : Prop := G.mo a b ∧ Z.gleich a b

/-- Program order restricted to one location (po-loc). -/
def a64poLoc (a b : E) : Prop := G.po a b ∧ G.ort a = G.ort b

/-- Coherence-after: a64ca = fr | co. -/
def a64ca (a b : E) : Prop := G.rb a b ∨ G.mo a b

/-- One step of internal visibility: po-loc | a64ca | rf. -/
def a64internSchritt (a b : E) : Prop := G.a64poLoc a b ∨ G.a64ca a b ∨ G.rf a b

/-- Observed-by: a64obs = a64rfe | a64fre | a64coe. -/
def a64obs (a b : E) : Prop := G.a64rfe Z a b ∨ G.a64fre Z a b ∨ G.a64coe Z a b

/-- Dependency-ordered-before: a64dob as in the published definition. -/
def a64dob (a b : E) : Prop :=
  Z.addr a b ∨ Z.data a b ∨
    (Z.ctrl a b ∧ G.schreibt b) ∨
    (∃ x, (Z.ctrl a x ∨ ∃ y, Z.addr a y ∧ G.po y x) ∧ Z.isb x ∧ G.po x b ∧ G.liest b) ∨
    (∃ x, Z.addr a x ∧ G.po x b ∧ G.schreibt b) ∨
    (∃ x, (Z.ctrl a x ∨ Z.data a x) ∧ G.a64coi Z x b) ∨
    (∃ x, (Z.addr a x ∨ Z.data a x) ∧ G.a64rfi Z x b)

/-- Atomic-ordered-before. The `rmw` clause is absent for the single-event update of
    Core.Speicher; the second clause, `[range(rmw)]; rfi; [A | Q]`, is kept with its full event
    class: a following acquire or acquirePC read by internal reads-from. -/
def a64aob (a b : E) : Prop := G.istRmw a ∧ G.a64rfi Z a b ∧ G.a64istAkOderQ Z b

/-- Barrier-ordered-before: a64bob as in the published definition, with the three inner-shareable
    DMB categories. `[A | Q]; po` uses the full acquire-or-acquirePC class; `[L]; po; [A]` stays
    restricted to acquire, exactly as the source states it. -/
def a64bob (a b : E) : Prop :=
  (∃ f, G.po a f ∧ Z.dmbVoll f ∧ G.po f b) ∨
    (G.a64istFreigabe a ∧ G.po a b ∧ G.a64istAkquire b) ∨
    (G.liest a ∧ ∃ f, G.po a f ∧ Z.dmbLese f ∧ G.po f b) ∨
    (G.a64istAkOderQ Z a ∧ G.po a b) ∨
    (G.schreibt a ∧ ∃ f, G.po a f ∧ Z.dmbSchreibe f ∧ G.po f b ∧ G.schreibt b) ∨
    (G.po a b ∧ G.a64istFreigabe b) ∨
    (∃ x, G.po a x ∧ G.a64istFreigabe x ∧ G.a64coi Z x b)

/-- One step of ordered-before: a64obs | a64dob | a64aob | a64bob. -/
def a64obSchritt (a b : E) : Prop :=
  G.a64obs Z a b ∨ G.a64dob Z a b ∨ G.a64aob Z a b ∨ G.a64bob Z a b

/-- Ordered-before: a64ob = (a64obs | a64dob | a64aob | a64bob)+. -/
def a64ob (a b : E) : Prop := Relation.TransGen (G.a64obSchritt Z) a b

/-- **AArch64 consistency.** The three published requirements plus the shape conditions of
    Core.Speicher. -/
structure a64AArch64Konsistent : Prop where
  wf : G.Wohlgeformt
  intern : Azyklisch G.a64internSchritt
  extern : ∀ a, ¬ G.a64ob Z a a
  atomar : ∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u
  liest_vorher : ∀ w u, G.rf w u → G.istRmw u → G.mo w u

end Graph

variable {G : Graph E Ort Wert} {Z : a64Zusatz E}

/-- A rank increasing along every step proves internal visibility. -/
theorem a64intern_von_rang (f : E → Nat) (h : ∀ a b, G.a64internSchritt a b → f a < f b) :
    Azyklisch G.a64internSchritt := azyklisch_von_rang f h

/-- A rank increasing along every a64ob step proves external visibility. -/
theorem a64extern_von_rang (f : E → Nat) (h : ∀ a b, G.a64obSchritt Z a b → f a < f b) :
    ∀ a, ¬ G.a64ob Z a a := azyklisch_von_rang f h

/-- Consistency from two rank functions and the atomicity clauses. This is the only way the
    concrete litmus graphs below discharge the axioms: no decision procedure runs over the
    transitive closure of a relation. -/
theorem a64aarch64_konsistent_von_rang {G : Graph E Ort Wert} {Z : a64Zusatz E} (wf : G.Wohlgeformt)
    (fi : E → Nat) (hi : ∀ a b, G.a64internSchritt a b → fi a < fi b)
    (fo : E → Nat) (ho : ∀ a b, G.a64obSchritt Z a b → fo a < fo b)
    (ha : ∀ w u w', G.rf w u → G.istRmw u → G.mo w w' → ¬ G.mo w' u)
    (hl : ∀ w u, G.rf w u → G.istRmw u → G.mo w u) : G.a64AArch64Konsistent Z where
  wf := wf
  intern := a64intern_von_rang fi hi
  extern := a64extern_von_rang fo ho
  atomar := ha
  liest_vorher := hl

/-! ## Step lemmas used by the forbidden outcomes -/

theorem a64ob_von_schritt {a b : E} (h : G.a64obSchritt Z a b) : G.a64ob Z a b := .single h

theorem a64ob_trans {a b c : E} (h1 : G.a64ob Z a b) (h2 : G.a64ob Z b c) : G.a64ob Z a c :=
  Relation.TransGen.trans h1 h2

theorem a64obs_von_rfe {a b : E} (h : G.a64rfe Z a b) : G.a64obSchritt Z a b := Or.inl (Or.inl h)

theorem a64obs_von_fre {a b : E} (h : G.a64fre Z a b) : G.a64obSchritt Z a b := Or.inl (Or.inr (Or.inl h))

theorem a64obs_von_coe {a b : E} (h : G.a64coe Z a b) : G.a64obSchritt Z a b := Or.inl (Or.inr (Or.inr h))

theorem a64dob_von_addr {a b : E} (h : Z.addr a b) : G.a64obSchritt Z a b := Or.inr (Or.inl (Or.inl h))

theorem a64dob_von_data {a b : E} (h : Z.data a b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inl (Or.inr (Or.inl h)))

/-- A control or address dependency through an ISB to a later read is dependency-ordered-before:
    the `[ISB]` clause of `a64dob`. -/
theorem a64dob_von_isb {a b : E}
    (h : ∃ x, (Z.ctrl a x ∨ ∃ y, Z.addr a y ∧ G.po y x) ∧ Z.isb x ∧ G.po x b ∧ G.liest b) :
    G.a64obSchritt Z a b :=
  Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem a64bob_von_dmb_voll {a b : E} (h : ∃ f, G.po a f ∧ Z.dmbVoll f ∧ G.po f b) :
    G.a64obSchritt Z a b := Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem a64bob_von_ar {a b : E} (h : G.a64istFreigabe a ∧ G.po a b ∧ G.a64istAkquire b) :
    G.a64obSchritt Z a b := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem a64bob_von_dmb_ld {a b : E} (h : G.liest a ∧ ∃ f, G.po a f ∧ Z.dmbLese f ∧ G.po f b) :
    G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem a64bob_von_akquire {a b : E} (h : G.a64istAkquire a ∧ G.po a b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h.1, h.2⟩))))))

/-- An acquirePC read takes part in the `[A | Q]; po` clause of `a64bob`. -/
theorem a64bob_von_q {a b : E} (h : G.a64istAkquirePC Z a ∧ G.po a b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h.1, h.2⟩))))))

/-- An update forwarding internally to an acquire or acquirePC read is atomic-ordered-before. -/
theorem a64aob_von_rfi {a b : E} (hu : G.istRmw a) (hf : G.a64rfi Z a b)
    (hq : G.a64istAkOderQ Z b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inl ⟨hu, hf, hq⟩))

theorem a64bob_von_dmb_st {a b : E} (h : G.schreibt a ∧ ∃ f, G.po a f ∧ Z.dmbSchreibe f ∧
    G.po f b ∧ G.schreibt b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

theorem a64bob_von_freigabe {a b : E} (h : G.po a b ∧ G.a64istFreigabe b) : G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))

theorem a64bob_von_freigabe_coi {a b : E} (h : ∃ x, G.po a x ∧ G.a64istFreigabe x ∧ G.a64coi Z x b) :
    G.a64obSchritt Z a b :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))