/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Abbildung.lean
  Subject:   The standard mapping of RC11 events to x86-TSO events, as a relation between a source
             graph H and a target graph G along an injective event map g, and the basic lift of
             labels, program order, reads-from and modification order.

  Source of the mapping: Batty et al., "Mathematizing C++ Concurrency" (POPL 2011), §7, and
  Batty et al., "C/C++11 mappings to processors" (2011), the C/C++11-to-x86 table:

    * relaxed / acquire / release loads and stores   -> one MOV               (no barrier);
    * seq_cst store                                   -> MOV;MFENCE  or  XCHG  (one LOCK'd op);
    * seq_cst load                                    -> one MOV               (no barrier);
    * read-modify-write of any order                 -> one LOCK'd instruction;
    * acquire / release / acq_rel fence               -> no instruction        (invisible no-op);
    * seq_cst fence                                   -> MFENCE               (a hardware barrier).

  In the shared vocabulary of `Core.Speicher` a MOV is an access event with the same label,
  MFENCE is a `.zaun` event, a LOCK'd instruction is a `.rmw` event, and a no-op fence is an
  `.aussen` event (an event in program order that neither reads, writes nor bars). `barriere`
  covers MFENCE and LOCK. The target hardware model does not read modes, so images of accesses
  keep the source mode without changing any hardware verdict.

  The mapping is a RELATION rather than a function `Graph -> Graph`: the target has additional
  barrier events, and a function on the fixed event type of the source cannot add them. Every
  statement below quantifies over all triples (H, G, g) that satisfy `Abbildung`, so no concrete
  program or fixture enters the proof.
-/
module

public import Core.Speicher.Litmus.X86Tso.Modell

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

variable {F E Ort Wert : Type}

/-- **The x86-TSO lowering relation.** `g` embeds the source events into the target; access
    labels are preserved; acquire/release fences become invisible no-ops; a `seq_cst` fence
    becomes a barrier; and a `seq_cst` write is followed by a barrier before any later source
    event (MFENCE) or is itself a barrier (XCHG). `po`, `rf` and `mo` between images are exactly
    the source relations: the barriers add order but never change communication or coherence.
    A fence image never reads or writes memory; only a non-`seq_cst` fence image has no barrier
    at all (a `seq_cst` fence is the barrier itself). -/
structure Abbildung (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E) : Prop where
  inj : ∀ a b, g a = g b → a = b
  lab : ∀ a, ¬ H.istZaun a → H.lab a = G.lab (g a)
  zaun : ∀ a, H.istZaun a → ¬ H.istSCZaun a →
      ¬ G.liest (g a) ∧ ¬ G.schreibt (g a) ∧ ¬ G.barriere (g a)
  po : ∀ a b, H.po a b ↔ G.po (g a) (g b)
  rf : ∀ a b, H.rf a b ↔ G.rf (g a) (g b)
  mo : ∀ a b, H.mo a b ↔ G.mo (g a) (g b)
  scSchreiben : ∀ a b, H.schreibt a → H.sc a → H.po a b →
      G.barriere (g a) ∨ ∃ z : E, G.barriere z ∧ G.po (g a) z ∧ G.po z (g b)
  scZaun : ∀ a, H.istSCZaun a → G.istZaun (g a)

namespace Abbildung

variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

theorem ort (A : Abbildung H G g) {a : F} (h : ¬ H.istZaun a) : H.ort a = G.ort (g a) := by
  unfold Graph.ort
  rw [A.lab a h]

theorem modus (A : Abbildung H G g) {a : F} (h : ¬ H.istZaun a) : H.modus a = G.modus (g a) := by
  unfold Graph.modus
  rw [A.lab a h]

theorem liest (A : Abbildung H G g) {a : F} (h : ¬ H.istZaun a) : H.liest a ↔ G.liest (g a) := by
  unfold Graph.liest
  rw [A.lab a h]

theorem schreibt (A : Abbildung H G g) {a : F} (h : ¬ H.istZaun a) : H.schreibt a ↔ G.schreibt (g a) := by
  unfold Graph.schreibt
  rw [A.lab a h]

theorem istRmw (A : Abbildung H G g) {a : F} (h : ¬ H.istZaun a) : H.istRmw a ↔ G.istRmw (g a) := by
  unfold Graph.istRmw
  rw [A.lab a h]

theorem sc (A : Abbildung H G g) {a : F} (h : ¬ H.istZaun a) : H.sc a ↔ G.sc (g a) := by
  unfold Graph.sc
  rw [A.modus (a := a) h]

/-- The image of a source fence never reads, whatever its mode: a `seq_cst` fence is an MFENCE
    (a target fence) and an acquire/release fence is an invisible no-op. -/
theorem zaun_liest_nicht (A : Abbildung H G g) {a : F} (hz : H.istZaun a) : ¬ G.liest (g a) := by
  by_cases hsc : H.istSCZaun a
  · have hza : G.istZaun (g a) := A.scZaun a hsc
    intro hl
    unfold Graph.istZaun at hza
    unfold Graph.liest at hl
    rw [hza] at hl
    cases hl
  · exact (A.zaun a hz hsc).1

/-- The image of a source fence never writes, whatever its mode. -/
theorem zaun_schreibt_nicht (A : Abbildung H G g) {a : F} (hz : H.istZaun a) : ¬ G.schreibt (g a) := by
  by_cases hsc : H.istSCZaun a
  · have hza : G.istZaun (g a) := A.scZaun a hsc
    intro hs
    unfold Graph.istZaun at hza
    unfold Graph.schreibt at hs
    rw [hza] at hs
    cases hs
  · exact (A.zaun a hz hsc).2.1

/-- Only the image of a non-`seq_cst` fence has no barrier: a `seq_cst` fence is the barrier. -/
theorem zaun_barriere_frei (A : Abbildung H G g) {a : F} (hz : H.istZaun a)
    (hnsc : ¬ H.istSCZaun a) : ¬ G.barriere (g a) := (A.zaun a hz hnsc).2.2

/-- The image of a `seq_cst` fence is a hardware barrier. -/
theorem scZaun_barriere (A : Abbildung H G g) (a : F) (h : H.istSCZaun a) : G.barriere (g a) :=
  Or.inl (A.scZaun a h)

theorem keinZaunSchreiben {a : F} (A : Abbildung H G g) (hz : H.istZaun a) : ¬ H.schreibt a := by
  unfold Graph.istZaun at hz
  unfold Graph.schreibt
  simpa only [hz, Art.schreibt, not_false_eq_true]

theorem keinZaunLesen {a : F} (A : Abbildung H G g) (hz : H.istZaun a) : ¬ H.liest a := by
  unfold Graph.istZaun at hz
  unfold Graph.liest
  simpa only [hz, Art.liest, not_false_eq_true]

theorem rmw_nicht_zaun {a : F} (h : H.istRmw a) : ¬ H.istZaun a := by
  intro hz
  unfold Graph.istRmw at h
  unfold Graph.istZaun at hz
  rw [hz] at h
  cases h

theorem rmw_barriere (A : Abbildung H G g) {a : F} (h : H.istRmw a) : G.barriere (g a) := by
  have hn := rmw_nicht_zaun h
  exact Or.inr ((A.istRmw hn).1 h)

theorem schreibt_ist_kein_zaun {a : F} (A : Abbildung H G g) (hs : G.schreibt (g a)) : ¬ H.istZaun a := by
  intro hz
  exact (A.zaun_schreibt_nicht hz) hs

theorem liest_ist_kein_zaun {a : F} (A : Abbildung H G g) (hl : G.liest (g a)) : ¬ H.istZaun a := by
  intro hz
  exact (A.zaun_liest_nicht hz) hl

theorem rb (A : Abbildung H G g) {r w : F} (hr : H.rb r w) : G.rb (g r) (g w) := by
  obtain ⟨w', hrf, hm, hne⟩ := hr
  exact ⟨g w', (A.rf w' r).1 hrf, (A.mo w' w).1 hm, fun e => hne (A.inj _ _ e)⟩

theorem eco (A : Abbildung H G g) {a b : F} (he : H.eco a b) : G.eco (g a) (g b) := by
  have hstep : ∀ x y : F, H.ecoSchritt x y → G.ecoSchritt (g x) (g y) := by
    intro x y hxy
    rcases hxy with h | h | h
    · exact Or.inl ((A.rf x y).1 h)
    · exact Or.inr (Or.inl ((A.mo x y).1 h))
    · exact Or.inr (Or.inr (A.rb h))
  exact transGen_abbild g hstep he

theorem wf (A : Abbildung H G g) (hw : G.Wohlgeformt) : H.Wohlgeformt where
  po_trans := fun a b c h1 h2 => (A.po a c).2 (hw.po_trans _ _ _ ((A.po a b).1 h1) ((A.po b c).1 h2))
  po_irrefl := fun a h1 => hw.po_irrefl _ ((A.po a a).1 h1)
  rf_schreibt := fun w r h1 => by
    have hsw : G.schreibt (g w) := hw.rf_schreibt _ _ ((A.rf w r).1 h1)
    have hn := A.schreibt_ist_kein_zaun hsw
    exact (A.schreibt hn).2 hsw
  rf_liest := fun w r h1 => by
    have hlr : G.liest (g r) := hw.rf_liest _ _ ((A.rf w r).1 h1)
    have hn := A.liest_ist_kein_zaun hlr
    exact (A.liest hn).2 hlr
  rf_ort := fun w r h1 => by
    have h1' := (A.rf w r).1 h1
    have hnw := A.schreibt_ist_kein_zaun (hw.rf_schreibt _ _ h1')
    have hnr := A.liest_ist_kein_zaun (hw.rf_liest _ _ h1')
    rw [A.ort hnw, A.ort hnr]
    exact hw.rf_ort _ _ h1'
  rf_wert := fun w r h1 => by
    have h1' := (A.rf w r).1 h1
    have hnw := A.schreibt_ist_kein_zaun (hw.rf_schreibt _ _ h1')
    have hnr := A.liest_ist_kein_zaun (hw.rf_liest _ _ h1')
    rw [A.lab w hnw, A.lab r hnr]
    exact hw.rf_wert _ _ h1'
  rf_eindeutig := fun w w' r h1 h2 =>
    A.inj _ _ (hw.rf_eindeutig _ _ _ ((A.rf w r).1 h1) ((A.rf w' r).1 h2))
  mo_schreibt := fun a b h1 => by
    have hs := hw.mo_schreibt _ _ ((A.mo a b).1 h1)
    have hna := A.schreibt_ist_kein_zaun hs.1
    have hnb := A.schreibt_ist_kein_zaun hs.2
    exact ⟨(A.schreibt hna).2 hs.1, (A.schreibt hnb).2 hs.2⟩
  mo_ort := fun a b h1 => by
    have hs := hw.mo_schreibt _ _ ((A.mo a b).1 h1)
    have hna := A.schreibt_ist_kein_zaun hs.1
    have hnb := A.schreibt_ist_kein_zaun hs.2
    rw [A.ort hna, A.ort hnb]
    exact hw.mo_ort _ _ ((A.mo a b).1 h1)
  mo_trans := fun a b c h1 h2 => (A.mo a c).2 (hw.mo_trans _ _ _ ((A.mo a b).1 h1) ((A.mo b c).1 h2))
  mo_irrefl := fun a h1 => hw.mo_irrefl _ ((A.mo a a).1 h1)
  mo_total := fun a b ha hb ho hne => by
    have hna : ¬ H.istZaun a := fun hz => absurd ha (A.keinZaunSchreiben hz)
    have hnb : ¬ H.istZaun b := fun hz => absurd hb (A.keinZaunSchreiben hz)
    have ho' : G.ort (g a) = G.ort (g b) := by rw [← A.ort hna, ← A.ort hnb]; exact ho
    have hne' : g a ≠ g b := fun e => hne (A.inj _ _ e)
    rcases hw.mo_total _ _ ((A.schreibt hna).1 ha) ((A.schreibt hnb).1 hb) ho' hne' with m | m
    · exact Or.inl ((A.mo a b).2 m)
    · exact Or.inr ((A.mo b a).2 m)
  rmw_nicht_na := fun a ha hna => by
    have hn := rmw_nicht_zaun ha
    have hna' : G.modus (g a) = .na := by rw [← A.modus (a := a) hn]; exact hna
    exact (hw.rmw_nicht_na (g a) ((A.istRmw hn).1 ha)) hna'

end Abbildung

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
