/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Standard.lean
  Subject:   THE CHEAP RC11 -> RVWMO LOWERING. Unlike the pinned `LowerRiscV`, whose `poSicherung`
             field demands compiler data for EVERY program-order edge between accesses, the standard
             mapping only secures the edges the hardware rule set actually preserves: after an
             acquire annotation, before a release annotation, between two RCsc annotations, from a
             relaxed load into a later store (the no-thin-air control branch), and across a
             synchronising or seq_cst fence. Every other po edge is left unsecured. This module
             defines the data predicate and the structure; the ordering facts are derived in
             `StandardOrdnung`.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.Abbildung

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph
open Gabbro.Core.Katalog.Rows.RiscV

variable {E F Ort Wert : Type}

/-- **The compiler data the standard mapping actually installs on a program-order edge.** The
    acquire/release/RCsc branches come from the annotation that the embedding carries unchanged,
    the control branch from the no-thin-air branch after a relaxed load, and the fence branch from a
    synchronising or seq_cst fence. No branch demands data for a plain relaxed-relaxed edge without
    a load-to-store shape. -/
def poGesichertStandard (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F) (ab : E → F)
    (a b : E) : Prop :=
  (G.liest a ∧ (G.modus a).stark ∧ (G.liest b ∨ G.schreibt b)) ∨
  ((G.liest a ∨ G.schreibt a) ∧ G.schreibt b ∧ (G.modus b).stark) ∨
  (G.sc a ∧ G.sc b) ∨
  (G.liest a ∧ G.schreibt b ∧ ¬ (G.modus a).stark ∧ W.ctrlDep (ab a) (ab b)) ∨
  (∃ f : E, G.istZaun f ∧ G.po a f ∧ G.po f b ∧
    (G.istSyncZaun f ∨ G.istSCZaun f))

/-- The cheap mapping relation. It keeps every structural field of `LowerRiscV` but drops the
    over-fenced `poSicherung` field: the data for the standard-secured edges is already carried by
    `einbettung` (annotations), `ctrl` (control branch) and `syncZaun`/`scZaun` (fence encodings).
    Cross-context identities (`rfInternPo`, `hart_po`) stay, since they are needed for no-thin-air. -/
structure LowerRiscVStandard (G : Graph E Ort Wert) (H : Graph F Ort Wert) (W : Welt F) (ab : E → F) :
    Prop where
  einbettung : Graph.Einbettung G H ab
  ctrl : ∀ a b, G.po a b → G.liest a → G.schreibt b → ¬ (G.modus a).stark →
    W.ctrlDep (ab a) (ab b)
  syncZaun : ∀ a, G.istSyncZaun a → W.fence (ab a) = .rwrw
  scZaun : ∀ a, G.istSCZaun a → W.fence (ab a) = .rwrw
  rfInternPo : ∀ a b, G.rf a b → W.hart (ab a) = W.hart (ab b) → G.po a b
  hart_po : ∀ a b, W.hart (ab a) = W.hart (ab b) → a = b ∨ G.po a b ∨ G.po b a

variable {G : Graph E Ort Wert} {H : Graph F Ort Wert} {W : Welt F} {ab : E → F}

namespace LowerRiscVStandard

/-- The image reads exactly when the source does. -/
theorem liest (L : LowerRiscVStandard G H W ab) (a : E) : H.liest (ab a) ↔ G.liest a :=
  (L.einbettung.liest a).symm

/-- The image writes exactly when the source does. -/
theorem schreibt (L : LowerRiscVStandard G H W ab) (a : E) : H.schreibt (ab a) ↔ G.schreibt a :=
  (L.einbettung.schreibt a).symm

/-- The image is a memory access exactly when the source is. -/
theorem memBild (L : LowerRiscVStandard G H W ab) (a : E) :
    mem H W (ab a) ↔ (G.liest a ∨ G.schreibt a) := by
  unfold mem
  rw [← (L.einbettung.liest a), ← (L.einbettung.schreibt a)]

/-- The image is an update exactly when the source is. -/
theorem istRmw (L : LowerRiscVStandard G H W ab) (a : E) : H.istRmw (ab a) ↔ G.istRmw a :=
  (L.einbettung.istRmw a).symm

/-- Locations are preserved by the embedding. -/
theorem ort (L : LowerRiscVStandard G H W ab) (a : E) : H.ort (ab a) = G.ort a :=
  (L.einbettung.ort a).symm

/-- Modes, and with them the AMO aq/rl bits, are preserved by the embedding. -/
theorem modus (L : LowerRiscVStandard G H W ab) (a : E) : H.modus (ab a) = G.modus a :=
  (L.einbettung.modus a).symm

/-- An `seq_cst` access stays `seq_cst` in the target. -/
theorem sc (L : LowerRiscVStandard G H W ab) (a : E) : H.sc (ab a) ↔ G.sc a :=
  (L.einbettung.sc a).symm

/-- An acquire load carries the acquire annotation, which the row reads as `erwerb`. -/
theorem erwerbBild (L : LowerRiscVStandard G H W ab) (a : E) (hl : G.liest a)
    (hs : (G.modus a).stark) : erwerb H W (ab a) := by
  unfold erwerb
  refine ⟨(L.liest a).2 hl, ?_⟩
  rw [L.modus a]
  cases m : G.modus a with
  | na => exact False.elim (by simpa only [m, Modus.stark] using hs)
  | rlx => exact False.elim (by simpa only [m, Modus.stark] using hs)
  | ra => exact Or.inl rfl
  | sc => exact Or.inr rfl

/-- A release store carries the release annotation, which the row reads as `freigabe`. -/
theorem freigabeBild (L : LowerRiscVStandard G H W ab) (a : E) (hs : G.schreibt a)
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
theorem rcscBild (L : LowerRiscVStandard G H W ab) (a : E) (hs : G.sc a) : rcsc H W (ab a) := by
  unfold rcsc
  rw [L.modus a]
  exact hs

/-- The source graph has the shape of the target restricted to source events. -/
theorem wf (L : LowerRiscVStandard G H W ab) (hk : RvwmoKonsistent H W) : G.Wohlgeformt :=
  L.einbettung.wf hk.1

end LowerRiscVStandard

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
