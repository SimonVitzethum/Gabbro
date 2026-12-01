/-
  File:      core/Core/Target/RiscV/Modell/Modell.lean
  Subject:   RVWMO as a hardware row. The consistency of a candidate execution is a predicate over
             the event structure of Core.Speicher (Graph, Modus, Art, rf, mo, po); the row adds only
             the per-event facts the source needs and the event structure does not carry (hart, fence
             variant, address/data/control dependencies, LR/SC pairing).

  Source: RISC-V Unprivileged ISA, RVWMO Memory Consistency Model, preserved program order rules
          1-13, and Appendix A "Formal Memory Model Specifications", the partial-order axioms
          `acyclic co|rf|fr|po-loc` (coherence), `acyclic co|rfe|fr|ppo` (model) and
          `empty rmw & (fre;coe)` (atomicity). The load-value axiom follows from coherence together
          with reads-from carrying the written value.

  The model is vendor-neutral: facts that the source leaves free (dependency presence, fence
  encoding, which load is paired with which store) are supplied by the candidate execution and
  range over all values; no CPU name enters.
-/
module

public import Core.Speicher.Konsistent

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

open Gabbro.Core.Speicher
open Gabbro.Core.Speicher.Graph

variable {E Ort Wert : Type}

/-- **The fence variants of the source.** `rr`, `rw`, `rrw`, ... are the predecessor/successor
    ordering bits of the blessed FENCE encodings (`r`/`w` mean reads/writes, `rw` means either);
    `tso` is `FENCE.TSO`. `kein` marks an event that is not a fence. There is no vendor name. -/
inductive FenceArt where
  | rr
  | rw
  | rrw
  | wr
  | ww
  | wrw
  | rwr
  | rww
  | rwrw
  | tso
  | kein
  deriving DecidableEq, Repr

/-- **The facts an RVWMO candidate execution adds to a `Graph`.** The event structure itself keeps
    its one vocabulary; these are the pieces the published model reads and the base structure does
    not store: hart identities, fence encodings, syntactic/pipeline dependencies and LR/SC pairing.
    Each is a free parameter of the execution, so whatever the source leaves unspecified ranges
    over all choices. -/
structure Welt (E : Type) where
  hart : E → Nat
  fence : E → FenceArt
  addrDep : E → E → Prop
  dataDep : E → E → Prop
  ctrlDep : E → E → Prop
  paar : E → E → Prop

namespace Welt

/-- The trivial facts: a given hart map, no fences, no dependencies, no LR/SC pairing. -/
abbrev einfach (hart : E → Nat) : Welt E where
  hart := hart
  fence := fun _ => .kein
  addrDep := fun _ _ => False
  dataDep := fun _ _ => False
  ctrlDep := fun _ _ => False
  paar := fun _ _ => False

end Welt

/-- A memory event: a load, a store, or an AMO (which is both). -/
abbrev mem (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop := G.liest a ∨ G.schreibt a

/-- A load: a plain read or an AMO. -/
abbrev lese (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop := G.liest a

/-- A store: a plain write or an AMO. -/
abbrev schreibe (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop := G.schreibt a

/-- **Reads-from external** (different harts). -/
abbrev rfe (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.rf a b ∧ W.hart a ≠ W.hart b

/-- **Reads-from internal** (same hart). -/
abbrev rfi (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.rf a b ∧ W.hart a = W.hart b

/-- **From-read external:** `r` reads a write that a store of another hart follows in `mo`. -/
abbrev fre (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.rb a b ∧ W.hart a ≠ W.hart b

/-- **Coherence-order external:** two stores of different harts in `mo`. -/
abbrev coe (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.mo a b ∧ W.hart a ≠ W.hart b

/-- **Program order at one location.** -/
abbrev poLoc (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.po a b ∧ G.ort a = G.ort b

/-- **Program order at one location with no store to that location in between** (the source's
    `po-loc-no-w`). -/
abbrev poLocOhneW (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  poLoc G W a b ∧ ¬ ∃ c : E, (c = a ∨ poLoc G W a c) ∧ schreibe G W c ∧ poLoc G W c b

/-- Two loads that read one and the same write (`rsw = rf⁻¹ ; rf`). -/
abbrev rsw (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop := ∃ w : E, G.rf w a ∧ G.rf w b

/-- An acquire annotation: a load with the acquire (RCpc or RCsc) annotation. The base mode `ra`
    carries RCpc, `sc` carries RCsc; the finer distinction is stated where it matters. -/
abbrev erwerb (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop :=
  G.liest a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc)

/-- A release annotation: a store with the release (RCpc or RCsc) annotation. -/
abbrev freigabe (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop :=
  G.schreibt a ∧ ((G.modus a) = .ra ∨ (G.modus a) = .sc)

/-- An RCsc annotation. -/
abbrev rcsc (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop := (G.modus a) = .sc

/-- An AMO: one event that both reads and writes. -/
abbrev amo (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop := G.istRmw a

/-- A store-conditional: the store paired with a load-reserved event. -/
abbrev bedingt (G : Graph E Ort Wert) (W : Welt E) (a : E) : Prop := ∃ r : E, W.paar r a

/-! ## Preserved program order, rules 1-13 -/

/-- Rule 1: a store after one memory access to an overlapping address. -/
abbrev ppo1 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  mem G W a ∧ poLoc G W a b ∧ schreibe G W b

/-- Rule 2: two loads of one location, no store to it in between, reading different writes. -/
abbrev ppo2 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  lese G W a ∧ lese G W b ∧ poLocOhneW G W a b ∧ ¬ rsw G W a b

/-- Rule 3: an AMO or a store-conditional forwarding internally to a load. -/
abbrev ppo3 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  (amo G W a ∨ bedingt G W a) ∧ rfi G W a b ∧ lese G W b

/-- One fence of the given variant between two events. -/
abbrev zaunSchritt (G : Graph E Ort Wert) (W : Welt E) (v : FenceArt) (a b : E) : Prop :=
  ∃ f : E, G.po a f ∧ W.fence f = v ∧ G.po f b

/-- **Compiler-inserted fence data.** A fence of the given kind stands in program order between
    two accesses of the target execution. This is a datum of the execution (a fence event and its
    encoding), not an ordering assertion: the ordering of the two accesses is derived from it by
    rule 4 below. -/
abbrev fenceBetween (G : Graph E Ort Wert) (W : Welt E) (v : FenceArt) (a b : E) : Prop :=
  zaunSchritt G W v a b

/-- Rule 4: any blessed fence orders its predecessor set before its successor set. -/
abbrev ppo4 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  (zaunSchritt G W .rr a b ∧ lese G W a ∧ lese G W b) ∨
  (zaunSchritt G W .rw a b ∧ lese G W a ∧ schreibe G W b) ∨
  (zaunSchritt G W .rrw a b ∧ lese G W a ∧ mem G W b) ∨
  (zaunSchritt G W .wr a b ∧ schreibe G W a ∧ lese G W b) ∨
  (zaunSchritt G W .ww a b ∧ schreibe G W a ∧ schreibe G W b) ∨
  (zaunSchritt G W .wrw a b ∧ schreibe G W a ∧ mem G W b) ∨
  (zaunSchritt G W .rwr a b ∧ mem G W a ∧ lese G W b) ∨
  (zaunSchritt G W .rww a b ∧ mem G W a ∧ schreibe G W b) ∨
  (zaunSchritt G W .rwrw a b ∧ mem G W a ∧ mem G W b) ∨
  (zaunSchritt G W .tso a b ∧
    ((schreibe G W a ∧ schreibe G W b) ∨ (lese G W a ∧ mem G W b)))

/-- Rule 5: an acquire annotation orders the access before every later memory access. -/
abbrev ppo5 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  erwerb G W a ∧ G.po a b ∧ mem G W b

/-- Rule 6: a release annotation orders every earlier memory access before it. -/
abbrev ppo6 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  mem G W a ∧ G.po a b ∧ freigabe G W b

/-- Rule 7: two RCsc annotations stay in order. -/
abbrev ppo7 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  rcsc G W a ∧ G.po a b ∧ rcsc G W b

/-- Rule 8: a load-reserved is paired with its store-conditional. -/
abbrev ppo8 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop := W.paar a b

/-- Rule 9: a syntactic address dependency between memory accesses. -/
abbrev ppo9 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  mem G W a ∧ W.addrDep a b ∧ mem G W b

/-- Rule 10: a syntactic data dependency into a store. -/
abbrev ppo10 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  mem G W a ∧ W.dataDep a b ∧ schreibe G W b

/-- Rule 11: a syntactic control dependency into a store. -/
abbrev ppo11 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  mem G W a ∧ W.ctrlDep a b ∧ schreibe G W b

/-- Rule 12: a store derived from a load by address/data dependency, read internally by a load.
     The store must lie program-ordered between the two accesses, as the source requires. -/
abbrev ppo12 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  ∃ m : E, lese G W a ∧ (W.addrDep a m ∨ W.dataDep a m) ∧ schreibe G W m ∧ rfi G W m b ∧
    lese G W b ∧ G.po a m ∧ G.po m b

/-- Rule 13: an address-dependent access before a later store. The dependent instruction must lie
     program-ordered between the two accesses, as the source requires. -/
abbrev ppo13 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  ∃ m : E, lese G W a ∧ W.addrDep a m ∧ mem G W m ∧ G.po m b ∧ schreibe G W b ∧ G.po a m

/-- One step of a syntactic dependency between memory events, as the source composes it through
     registers: an address dependency (with the optional program-order tail), a data dependency,
     a control dependency into a store, or forwarding from an update. -/
abbrev depsSchritt (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  (∃ x : E, W.addrDep a x ∧ (x = b ∨ G.po x b)) ∨
  W.dataDep a b ∨ (W.ctrlDep a b ∧ schreibe G W b) ∨ (G.istRmw a ∧ G.po a b)

/-- The transitive closure of a syntactic dependency. The source composes dependencies through
     register chains, so a chain of single steps is again a dependency. -/
abbrev depsKette (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  Relation.TransGen (depsSchritt G W) a b

/-- Rule 14: a load chained by syntactic dependencies to a later store. With a transitive `addrDep`
     this is rule 9; keeping the chain explicit makes the model match the source when the relation
     is supplied one step at a time. -/
abbrev ppo14 (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  lese G W a ∧ depsKette G W a b ∧ schreibe G W b

/-- **Preserved program order:** the union of rules 1-14. -/
abbrev ppo (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  ppo1 G W a b ∨ ppo2 G W a b ∨ ppo3 G W a b ∨ ppo4 G W a b ∨
  ppo5 G W a b ∨ ppo6 G W a b ∨ ppo7 G W a b ∨ ppo8 G W a b ∨
  ppo9 G W a b ∨ ppo10 G W a b ∨ ppo11 G W a b ∨ ppo12 G W a b ∨
  ppo13 G W a b ∨ ppo14 G W a b

/-- With no dependencies and no updates no single dependency step exists. -/
theorem depsSchritt_unmoeglich (G : Graph E Ort Wert) (W : Welt E)
    (ha : ∀ e f, ¬ W.addrDep e f) (hd : ∀ e f, ¬ W.dataDep e f)
    (hc : ∀ e f, ¬ W.ctrlDep e f) (hr : ∀ e, ¬ G.istRmw e) :
    ∀ a b, ¬ depsSchritt G W a b := by
  intro a b h
  rcases h with h | h | h | h
  · rcases h with ⟨x, hax, _⟩
    exact ha a x hax
  · exact hd a b h
  · exact hc a b h.1
  · exact hr a h.1

/-- With no dependencies and no updates no dependency chain exists. -/
theorem depsKette_unmoeglich (G : Graph E Ort Wert) (W : Welt E)
    (ha : ∀ e f, ¬ W.addrDep e f) (hd : ∀ e f, ¬ W.dataDep e f)
    (hc : ∀ e f, ¬ W.ctrlDep e f) (hr : ∀ e, ¬ G.istRmw e) :
    ∀ a b, ¬ depsKette G W a b := by
  intro a b h
  induction h with
  | single hs => exact depsSchritt_unmoeglich G W ha hd hc hr _ _ hs
  | tail _ hs ih => exact ih

/-- One step of the coherence relation `co | rf | fr | po-loc`. -/
abbrev kohaerenzSchritt (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.mo a b ∨ G.rf a b ∨ G.rb a b ∨ poLoc G W a b

/-- One step of the model relation `co | rfe | fr | ppo`. -/
abbrev modellSchritt (G : Graph E Ort Wert) (W : Welt E) (a b : E) : Prop :=
  G.mo a b ∨ rfe G W a b ∨ G.rb a b ∨ ppo G W a b

/-- **Atomicity:** no store of another hart may sit between a paired load-reserved and its
    store-conditional (`empty rmw & (fre;coe)`). -/
abbrev atomar (G : Graph E Ort Wert) (W : Welt E) : Prop :=
  ∀ r w x : E, W.paar r w → fre G W r x → coe G W x w → False

/-- **RVWMO consistency.** A candidate execution is legal exactly when it is well formed, coherence
    and the model relation are acyclic, and atomicity holds. The load-value axiom is carried by
    coherence: a write that `mo`-follows the source of a read cannot lie before that read. -/
def RvwmoKonsistent (G : Graph E Ort Wert) (W : Welt E) : Prop :=
  G.Wohlgeformt ∧ Azyklisch (kohaerenzSchritt G W) ∧
    Azyklisch (modellSchritt G W) ∧ atomar G W

/-- A consistency proof from a decreasing rank: every step of both relations raises the rank. -/
theorem konsistentVonRang (G : Graph E Ort Wert) (W : Welt E) (r : E → Nat) (wf : G.Wohlgeformt)
    (hk : ∀ a b, kohaerenzSchritt G W a b → r a < r b)
    (hm : ∀ a b, modellSchritt G W a b → r a < r b)
    (ha : atomar G W) : RvwmoKonsistent G W :=
  ⟨wf, azyklisch_von_rang r hk, azyklisch_von_rang r hm, ha⟩

/-- When every mode is relaxed, no fence variant is present, there are no dependencies and no
    LR/SC pairing, preserved program order is only program order at one location. This is the
    shape of the RVWMO fragment in which store buffering, load buffering, IRIW and relaxed
    forwarding are allowed. -/
theorem ppoNurPoLoc (G : Graph E Ort Wert) (W : Welt E) (hm : ∀ e, G.modus e = .rlx) (hf : ∀ e, W.fence e = .kein)
    (ha : ∀ e f, ¬ W.addrDep e f) (hd : ∀ e f, ¬ W.dataDep e f)
    (hc : ∀ e f, ¬ W.ctrlDep e f) (hp : ∀ e f, ¬ W.paar e f)
    (hr : ∀ e, ¬ G.istRmw e) {a b : E} (h : ppo G W a b) : poLoc G W a b := by
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14
  · exact h1.2.1
  · exact h2.2.2.1.1
  · rcases h3.1 with hu | hs
    · exact False.elim (hr a hu)
    · rcases hs with ⟨r, hr⟩
      exact False.elim (hp r a hr)
  · rcases h4 with h | h | h | h | h | h | h | h | h | h
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _, _⟩
      rw [hf f] at hf'
      cases hf'
    · rcases h with ⟨⟨f, _, hf', _⟩, _⟩
      rw [hf f] at hf'
      cases hf'
  · rcases h5.1 with ⟨_, hm'⟩
    rw [hm a] at hm'
    rcases hm' with hra | hsc
    · cases hra
    · cases hsc
  · rcases h6.2.2 with ⟨_, hm'⟩
    rw [hm b] at hm'
    rcases hm' with hra | hsc
    · cases hra
    · cases hsc
  · rcases h7 with ⟨hc7, _, _⟩
    simp only [rcsc, hm a] at hc7
    cases hc7
  · exact False.elim (hp a b h8)
  · exact False.elim (ha a b h9.2.1)
  · exact False.elim (hd a b h10.2.1)
  · exact False.elim (hc a b h11.2.1)
  · rcases h12 with ⟨m, h12'⟩
    rcases h12'.2.1 with hd' | hd'
    · exact False.elim (ha a m hd')
    · exact False.elim (hd a m hd')
  · rcases h13 with ⟨m, h13'⟩
    exact False.elim (ha a m h13'.2.1)
  · rcases h14 with ⟨_, hk, _⟩
    exact False.elim (depsKette_unmoeglich G W ha hd hc hr _ _ hk)

end Gabbro.Core.Katalog.Rows.RiscV
