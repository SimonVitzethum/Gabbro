/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Abbildung.lean
  Subject:   THE RC11 -> RVWMO LOWERING: the event/graph transformation stated as a relation between
             an RC11 source graph G and an RVWMO target graph H along an injective event map ab,
             plus the no-thin-air control dependency and the fence encodings the compiler inserts.

  The mapping (RISC-V Unprivileged ISA, "Mappings from C/C++ primitives to RISC-V primitives",
  Appendix; RVWMO preserved program order rules 1-13 in Core/Katalog/Rows/RiscV/Modell.lean):

    relaxed load / store          -> l{w,d} / s{w,d}          (no extra ordering)
    acquire load                  -> load with the acquire annotation (rule 5); in hardware
                                     load + `fence r,rw`  =  FenceArt.rrw
    release store                 -> store with the release annotation (rule 6); in hardware
                                     `fence rw,w` + store = FenceArt.rww
    seq_cst load                  -> `fence rw,rw` + load + `fence r,rw`
                                     = FenceArt.rwrw, FenceArt.rrw (RCsc, rule 7, is present)
    seq_cst store                 -> `fence rw,w` + store  = FenceArt.rww
                                     (the rw,rw + store + rw,rw variant is not needed: the row
                                      has the RCsc rule 7)
    RMW                           -> amo*.aqrl bits: none for relaxed, .aq for acquire,
                                     .rl for release, .aqrl for acq_rel / seq_cst. The single
                                     Core.Speicher update carries both read and write, so its
                                     Modus is carried unchanged and the row reads the bits as
                                     `erwerb` / `freigabe` / `rcsc`.
    acquire fence                 -> `fence r,rw`  = FenceArt.rrw
    release fence                 -> `fence rw,w`  = FenceArt.rww
    acq_rel / seq_cst fence       -> `fence rw,rw` = FenceArt.rwrw
    every relaxed load (and every relaxed RMW read) -> a control-dependency branch before every
                                     later store (RVWMO rule 11), restoring `po ; rf` acyclicity
                                     (PERFECT-MODEL.md section 3.5, no thin air).

  Core.Speicher has no acquire-only or release-only fence mode: a synchronising fence is `ra`
  or `sc`, so it is lowered to the strongest encoding `fence rw,rw`, which covers acq_rel and
  seq_cst and is sound for acquire and release as well. The branch is not a new event kind: it
  appears in `Welt.ctrlDep`, one of the relations the hardware row already carries.

  The mapping is a RELATION, not a function `Graph -> Graph`: the target has additional fence
  events, so a function on the fixed event type of the source cannot add them. Every statement
  below quantifies over all triples (G, H, ab) satisfying `LowerRiscV`, so no concrete program
  or fixture enters a proof.
 -/
module

public import Core.Speicher.Einbettung
public import Core.Katalog.Rows.RiscV.Modell

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type}

/-- **The compiler data backing one source program-order edge between two accesses.** Each branch
    is a datum of the target execution (an acquire/release/RCsc annotation, a fence, a control
    dependency, or the encoding of a source fence). No branch mentions `ppo`, `ob` or any order:
    the order is derived from these data by RVWMO rules 4-7 and 11 in `Ordnung.lean`. -/
def poGesichert (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F) (ab : E → F)
    (a b : E) : Prop :=
  (G.liest a ∧ (G.modus a).stark ∧ (G.liest b ∨ G.schreibt b)) ∨
  ((G.liest a ∨ G.schreibt a) ∧ G.schreibt b ∧ (G.modus b).stark) ∨
  (G.sc a ∧ G.sc b) ∨
  fenceBetween H W .rwrw (ab a) (ab b) ∨
  (G.liest a ∧ G.schreibt b ∧ ¬ (G.modus a).stark ∧ W.ctrlDep (ab a) (ab b)) ∨
  (∃ f : E, G.istZaun f ∧ G.po a f ∧ G.po f b ∧
    (G.istSyncZaun f ∨ G.istSCZaun f))

/-- **The RC11 -> RISC-V lowering relation.** `ab` embeds the source events into the target;
    `po`, `rf` and `mo` between images are exactly the source relations; a control dependency is
    inserted after each relaxed load before a later store; synchronising and seq_cst fences get
    their `fence rw,rw` encoding. The acquire/release/RCsc annotations and the AMO aq/rl bits are
    carried by the untouched `Modus` of each event and are therefore lemmas, not extra fields. -/
structure LowerRiscV (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) :
    Prop where
  /-- The source graph embeds into the target: injective, same labels, same `po`, `rf`, `mo`
      between images. Inserted fences only add events and order; they are not reads or writes. -/
  einbettung : Graph.Einbettung G H ab
  /-- After a relaxed load (or the read part of a relaxed RMW), a branch orders it before every
      later store: a control dependency in the row's `ctrlDep`. -/
  ctrl : ∀ a b, G.po a b → G.liest a → G.schreibt b → ¬ (G.modus a).stark →
    W.ctrlDep (ab a) (ab b)
  /-- A synchronising fence (acquire, release or acq_rel) becomes `fence rw,rw`. -/
  syncZaun : ∀ a, G.istSyncZaun a → W.fence (ab a) = .rwrw
  /-- A seq_cst fence becomes `fence rw,rw`. -/
  scZaun : ∀ a, G.istSCZaun a → W.fence (ab a) = .rwrw
  /-- Hart identity is context identity: a reads-from edge whose endpoints the execution puts on
      one hart is program order. Without this field a cross-context reads-from edge could be
      declared internal, removing the external reads-from edge the model relation needs; a
      load-buffering cycle would then be accepted although the source forbids it. -/
  rfInternPo : ∀ a b, G.rf a b → W.hart (ab a) = W.hart (ab b) → G.po a b
  /-- Events on one hart are program-ordered (in one direction; the converse is not required).
      Without this field two events of one context could be left unordered, making an internal
      from-read edge part of a coherence cycle whose external ordering step is then missing. -/
  hart_po : ∀ a b, W.hart (ab a) = W.hart (ab b) → a = b ∨ G.po a b ∨ G.po b a
  /-- Every source program-order edge between two accesses is backed by compiler data in the
      target. Requiring the data, not the order, is what makes the ordering proof honest. -/
  poSicherung : ∀ a b, G.po a b → (G.liest a ∨ G.schreibt a) → (G.liest b ∨ G.schreibt b) →
    poGesichert G H W ab a b

variable {G : Graph E Ort Wert} {H : Graph F Ort Wert} {W : Welt F} {ab : E → F}

namespace LowerRiscV

/-- The image reads exactly when the source does. -/
theorem liest (L : LowerRiscV G H W ab) (a : E) : H.liest (ab a) ↔ G.liest a :=
  (L.einbettung.liest a).symm

/-- The image writes exactly when the source does. -/
theorem schreibt (L : LowerRiscV G H W ab) (a : E) : H.schreibt (ab a) ↔ G.schreibt a :=
  (L.einbettung.schreibt a).symm

/-- The image is a memory access exactly when the source is. -/
theorem memBild (L : LowerRiscV G H W ab) (a : E) : mem H W (ab a) ↔ (G.liest a ∨ G.schreibt a) := by
  unfold mem
  rw [← (L.einbettung.liest a), ← (L.einbettung.schreibt a)]

/-- The image is an update exactly when the source is. -/
theorem istRmw (L : LowerRiscV G H W ab) (a : E) : H.istRmw (ab a) ↔ G.istRmw a :=
  (L.einbettung.istRmw a).symm

/-- The image is a fence exactly when the source is. -/
theorem istZaun (L : LowerRiscV G H W ab) (a : E) : H.istZaun (ab a) ↔ G.istZaun a :=
  (L.einbettung.istZaun a).symm

/-- Locations are preserved by the embedding. -/
theorem ort (L : LowerRiscV G H W ab) (a : E) : H.ort (ab a) = G.ort a :=
  (L.einbettung.ort a).symm

/-- Modes, and with them the AMO aq/rl bits, are preserved by the embedding. -/
theorem modus (L : LowerRiscV G H W ab) (a : E) : H.modus (ab a) = G.modus a :=
  (L.einbettung.modus a).symm

/-- An `seq_cst` access stays `seq_cst` in the target. -/
theorem sc (L : LowerRiscV G H W ab) (a : E) : H.sc (ab a) ↔ G.sc a :=
  (L.einbettung.sc a).symm

/-- An acquire load (or the read of an acq_rel / seq_cst RMW) carries the acquire annotation,
    which the row reads as `erwerb`. -/
theorem erwerbBild (L : LowerRiscV G H W ab) (a : E) (hl : G.liest a) (hs : (G.modus a).stark) :
    erwerb H W (ab a) := by
  unfold erwerb
  refine ⟨(L.liest a).2 hl, ?_⟩
  rw [L.modus a]
  cases m : G.modus a with
  | na => exact False.elim (by simpa only [m, Modus.stark] using hs)
  | rlx => exact False.elim (by simpa only [m, Modus.stark] using hs)
  | ra => exact Or.inl rfl
  | sc => exact Or.inr rfl

/-- A release store (or the write of an acq_rel / seq_cst RMW) carries the release annotation,
    which the row reads as `freigabe`. -/
theorem freigabeBild (L : LowerRiscV G H W ab) (a : E) (hs : G.schreibt a)
    (hst : (G.modus a).stark) : freigabe H W (ab a) := by
  unfold freigabe
  refine ⟨(L.schreibt a).2 hs, ?_⟩
  rw [L.modus a]
  cases m : G.modus a with
  | na => exact False.elim (by simpa only [m, Modus.stark] using hst)
  | rlx => exact False.elim (by simpa only [m, Modus.stark] using hst)
  | ra => exact Or.inl rfl
  | sc => exact Or.inr rfl

/-- The seq_cst annotation survives for a write as well as for a read. -/
theorem rcscBild (L : LowerRiscV G H W ab) (a : E) (hs : G.sc a) : rcsc H W (ab a) := by
  unfold rcsc
  rw [L.modus a]
  exact hs

end LowerRiscV

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
