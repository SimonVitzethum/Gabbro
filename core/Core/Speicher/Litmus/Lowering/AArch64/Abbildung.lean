/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Abbildung.lean
  Subject:   THE RC11 -> AARCH64 LOWERING: the event/graph transformation and its statement as a
             relation between an RC11 source graph G and its AArch64 target H with extra relations Z.
             Correctness is the theorem that an AArch64-consistent target has only RC11-consistent
             source behaviours (rf and mo unchanged, inserted fences invisible in the source).

  The mapping (Batty et al., "Mathematizing C++ concurrency", POPL 2011, and "Overhauling SC
  atomics in C11 and OpenCL", POPL 2014; ARM Architecture Reference Manual, Armv8, ARMv8-A,
  chapter on memory ordering; Pulte, Flur, Deacon, French, Sarkar, Sewell, "Simplifying ARM
  concurrency", POPL 2018, Section 7, is the hardware row H is checked against):

    relaxed load / store          -> LDR / STR            (no extra ordering)
    acquire load                  -> LDAR
    release store                 -> STLR
    seq_cst load / seq_cst store  -> LDAR / STLR
    RMW (relaxed / acq_rel / sc)  -> LDAXR/STLXR loop, or LSE LDADD/SWAP with aq/rl set
                                     to the RC11 order (aq for acquire, rl for release)
    acquire fence                 -> DMB ISHLD
    release / acq_rel / sc fence  -> DMB ISH
    after each relaxed load (and each relaxed RMW read) a conditional branch on the loaded
    register restores RC11's `po ∪ rf` acyclicity (no thin air): the branch is a control
    dependency ordered before every later store (PERFECT-MODEL.md §3.5; AArch64 `dob`).

  The branch is not a new event vocabulary: it appears in `Z.ctrl`, one of the relations the
  hardware row already carries. `LowerAArch64` records what the compiler establishes; it does
  not choose an execution. The target H has the same memory events as G (via `ab`) plus fence
  and branch events, whose only role is to add order; they are not reads or writes, so `rf`
  and `mo` between source events are exactly those of G.
 -/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} (G : Graph E Ort Wert) (H : Graph F Ort Wert) (Z : a64Zusatz F)

/-- **The lowering relation.** `LowerAArch64 G H Z ab`: the RC11 source graph `G` is lowered to
    the AArch64 target graph `H` with extra event-structure relations `Z`, the source events
    sitting in the target at `ab a`. The structural part is an embedding; the remaining fields
    are exactly the instruction mapping above, stated at the event level. -/
structure LowerAArch64 (ab : E → F) : Prop where
  /-- The source graph embeds into the target: injective, same labels, same `po`, `rf`, `mo`
      between images. Inserted fences/branches only add events and order. -/
  einbettung : Graph.Einbettung G H ab
  /-- An acquire or seq_cst load becomes LDAR (an acquire event). -/
  akq : ∀ a, G.liest a → (G.modus a).stark → H.a64istAkquire (ab a)
  /-- A release or seq_cst store becomes STLR (a release event). -/
  frg : ∀ a, G.schreibt a → (G.modus a).stark → H.a64istFreigabe (ab a)
  /-- After a relaxed load (or relaxed RMW read) a branch orders it before every later store:
      a control dependency in the row's `dob`. -/
  ctrl : ∀ a b, G.po a b → G.liest a → G.schreibt b → ¬ (G.modus a).stark →
    Z.ctrl (ab a) (ab b)
  /-- A synchronising (release/acquire) fence becomes DMB ISH. -/
  syncZaun : ∀ a, G.istSyncZaun a → Z.dmbVoll (ab a)
  /-- A seq_cst fence becomes DMB ISH. -/
  scZaun : ∀ a, G.istSCZaun a → Z.dmbVoll (ab a)
  /-- The declared context relation of the extra relations is an equivalence on the images of
      source events. This is the well-formedness of `Z` that the mapping carries: a relation that
      is not an equivalence would let cross-context edges be declared internal. -/
  gleich_refl : ∀ a, Z.gleich (ab a) (ab a)
  /-- Symmetry of the declared context relation. -/
  gleich_symm : ∀ {a b}, Z.gleich (ab a) (ab b) → Z.gleich (ab b) (ab a)
  /-- Transitivity of the declared context relation. -/
  gleich_trans : ∀ {a b c}, Z.gleich (ab a) (ab b) → Z.gleich (ab b) (ab c) →
    Z.gleich (ab a) (ab c)
  /-- Reads-from inside one declared context follows program order. Without this clause a
      cross-context reads-from edge could be declared internal and disappear from `a64ob`. -/
  rf_intern_po : ∀ {a b}, G.rf a b → Z.gleich (ab a) (ab b) → G.po a b
  /-- One declared context is a program-order chain: two source events whose images lie in the
      same context are equal or program-ordered. Without this clause two events of one location
      could be declared internal without being program-ordered, hiding the return edge of a
      coherence cycle from `a64ob` (the RC11-inconsistent / AArch64-consistent counterexample). -/
  gleich_po : ∀ a b, Z.gleich (ab a) (ab b) → a = b ∨ G.po a b ∨ G.po b a

variable {G H Z} {ab : E → F}

namespace LowerAArch64

/-- The image carries the kind of an event. -/
theorem liest (L : LowerAArch64 G H Z ab) (a : E) : H.liest (ab a) ↔ G.liest a :=
  (L.einbettung.liest a).symm

/-- The image writes exactly when the source does. -/
theorem schreibt (L : LowerAArch64 G H Z ab) (a : E) : H.schreibt (ab a) ↔ G.schreibt a :=
  (L.einbettung.schreibt a).symm

/-- The image is an update exactly when the source is. -/
theorem istRmw (L : LowerAArch64 G H Z ab) (a : E) : H.istRmw (ab a) ↔ G.istRmw a :=
  (L.einbettung.istRmw a).symm

/-- The image is a fence exactly when the source is. -/
theorem istZaun (L : LowerAArch64 G H Z ab) (a : E) : H.istZaun (ab a) ↔ G.istZaun a :=
  (L.einbettung.istZaun a).symm

/-- Reads-before is carried forward by the embedding: its `rf` and `mo` witnesses map, and
    injectivity preserves the inequality of the endpoints. -/
theorem rb_vorwaerts (L : LowerAArch64 G H Z ab) {a b : E} (h : G.rb a b) : H.rb (ab a) (ab b) := by
  obtain ⟨w, hrf, hmo, hne⟩ := h
  refine ⟨ab w, (L.einbettung.rf w a).1 hrf, (L.einbettung.mo w b).1 hmo, ?_⟩
  intro he
  exact hne (L.einbettung.inj _ _ he)

/-- Locations and modes are preserved by the embedding. -/
theorem ort (L : LowerAArch64 G H Z ab) (a : E) : H.ort (ab a) = G.ort a :=
  (L.einbettung.ort a).symm

theorem modus (L : LowerAArch64 G H Z ab) (a : E) : H.modus (ab a) = G.modus a :=
  (L.einbettung.modus a).symm

/-- An `seq_cst` access is strong, so it is lowered to LDAR/STLR. -/
theorem akq_von_sc (L : LowerAArch64 G H Z ab) (a : E) (hl : G.liest a) (hs : G.sc a) :
    H.a64istAkquire (ab a) := by
  apply L.akq a hl
  unfold Graph.sc at hs
  rw [hs]
  exact trivial

theorem frg_von_sc (L : LowerAArch64 G H Z ab) (a : E) (hs : G.schreibt a) (hm : G.sc a) :
    H.a64istFreigabe (ab a) := by
  apply L.frg a hs
  unfold Graph.sc at hm
  rw [hm]
  exact trivial

/-- A reads-from edge is internal program order or external visibility. -/
theorem rf_intern_oder_extern (L : LowerAArch64 G H Z ab) {a b : E} (hrf : G.rf a b) :
    G.po a b ∨ ¬ Z.gleich (ab a) (ab b) := by
  by_cases h : Z.gleich (ab a) (ab b)
  · exact Or.inl (L.rf_intern_po hrf h)
  · exact Or.inr h

end LowerAArch64

end Graph

end Gabbro.Core.Speicher
