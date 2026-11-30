/-
  File:      core/Core/Speicher/CurrentContent.lean
  Subject:   CURRENT CELL CONTENT of a graph machine state. `wertInMo` selects the value of the
             write last in modification order at a cell, or the declared initial value before any
             write. This module proves that an execution graph append preserves the current content
             at every cell the appended event does not write. It is the building block that makes a
             checker footprint load-bearing for a denotation over current memory content.
-/
module

public import Core.Speicher.MoLetzte
public import Core.Speicher.Graphmaschine
public import Core.Maschine.Speicherfolge
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace Gabbro.Core.Speicher

namespace Graph

variable {E F Ort Wert : Type} [Finite E] [Finite F]
variable {H : Graph F Ort Wert} {G : Graph E Ort Wert} {g : F → E}

/-- Current content survives an embedding when the events outside the image write no cell of
    interest. The write last in modification order at such a cell is an embedded event, so its
    label and order are the same on both sides. -/
theorem wertInMo_erhalten_beiEinbettung
    (emb : Einbettung H G g) (wfH : H.Wohlgeformt) (wfG : G.Wohlgeformt)
    (initial : Ort → Wert) (x : Ort)
    (neu : ∀ v : E, (∀ a : F, g a ≠ v) → ¬ (G.schreibt v ∧ G.ort v = x)) :
    H.wertInMo initial x = G.wertInMo initial x := by
  classical
  by_cases present : ∃ v : E, G.MoLetzte x v
  · obtain ⟨v, hvG⟩ := present
    have img : ∃ a : F, g a = v := by
      by_contra h
      exact (neu v (fun a ha => h ⟨a, ha⟩)) ⟨hvG.1, hvG.2.1⟩
    obtain ⟨a, rfl⟩ := img
    have hwH : H.MoLetzte x a := by
      refine ⟨(emb.schreibt a).2 hvG.1, ?_, ?_⟩
      · rw [emb.ort a]
        exact hvG.2.1
      · intro b hb hbo
        have hbG : G.schreibt (g b) := (emb.schreibt b).1 hb
        have hboG : G.ort (g b) = x := by rw [← emb.ort b]; exact hbo
        rcases hvG.2.2 (g b) hbG hboG with e | e
        · exact Or.inl (emb.inj _ _ e)
        · exact Or.inr ((emb.mo b a).2 e)
    rw [H.wertInMo_vonLetztem wfH initial hwH, G.wertInMo_vonLetztem wfG initial hvG]
    exact congrArg Etikett.geschrieben (emb.lab a)
  · have leerG : ∀ v : E, G.schreibt v → G.ort v ≠ x := by
      intro v hv hvo
      obtain ⟨w, hw⟩ := mo_letzte_existiert wfG ⟨v, hv, hvo⟩
      exact present ⟨w, hw⟩
    rw [G.wertInMo_ohneSchreiben initial x leerG, H.wertInMo_ohneSchreiben initial x]
    intro w hw hwo
    exact leerG (g w) ((emb.schreibt w).1 hw) (by rw [← emb.ort w]; exact hwo)

/-- If every write at a cell writes the declared initial value, the current content at that cell
    is that value. -/
theorem wertInMo_ausschliesslichAnfang {E Ort Wert : Type} [Finite E]
    {G : Graph E Ort Wert} (wf : G.Wohlgeformt) (anfang : Ort → Wert) (x : Ort)
    (halt : ∀ w, G.schreibt w → G.ort w = x → (G.lab w).geschrieben = anfang x) :
    G.wertInMo anfang x = anfang x := by
  classical
  by_cases present : ∃ w, G.MoLetzte x w
  · obtain ⟨w, hw⟩ := present
    rw [G.wertInMo_vonLetztem wf anfang hw]
    exact halt w hw.1 hw.2.1
  · rw [G.wertInMo_ohneSchreiben]
    intro w hw hwo
    obtain ⟨v, hv⟩ := mo_letzte_existiert wf ⟨w, hw, hwo⟩
    exact present ⟨v, hv⟩

end Graph

namespace Zustand

variable {F Ort Wert : Type}

/-- A graph step preserves the current content at every cell the appended event does not write. -/
theorem wertInMo_nachSchritt {Z Z' : Zustand F Ort Wert} {t : F} {l : Etikett Ort Wert}
    (hs : Z.Schritt t l Z') (initial : Ort → Wert) (x : Ort)
    (hne : l.art.schreibt → l.ort ≠ x) :
    Z.graph.wertInMo initial x = Z'.graph.wertInMo initial x := by
  apply Gabbro.Core.Speicher.Graph.wertInMo_erhalten_beiEinbettung
    hs.alt_einbettung hs.alt_gut.wf hs.konsistent.wf initial x
  intro v himg hv
  have vval : v.val = Z.ev.length := by
    have hlt' : v.val < Z.ev.length + 1 := by
      rw [← laenge_angehaengt hs.ev]
      exact v.isLt
    have hle : v.val ≤ Z.ev.length := Nat.le_of_lt_succ hlt'
    by_contra hneq
    have hlt : v.val < Z.ev.length := by omega
    let a : Fin Z.ev.length := ⟨v.val, hlt⟩
    exact himg a (Fin.ext rfl)
  have labv : Z'.graph.lab v = l := by
    change (Z'.ev[v.val]'v.isLt).lab = l
    have hlt : Z.ev.length < Z'.ev.length := by
      rw [hs.ev, List.length_append, List.length_singleton]
      exact Nat.lt_succ_self _
    have hget := getElem_angehaengt_neu hs.ev hlt
    have hv_eq : v = ⟨Z.ev.length, hlt⟩ := Fin.ext vval
    rw [hv_eq]
    rw [hget]
  have hvS : l.art.schreibt := by
    simpa only [Gabbro.Core.Speicher.Graph.schreibt, labv] using hv.1
  have hvO : l.ort = x := by
    simpa only [Gabbro.Core.Speicher.Graph.ort, labv] using hv.2
  exact hne hvS hvO

/-- A synthetic initial write does not change the current content: before it there was no write
    at the cell, so the content was the declared initial value, which is what the event writes. -/
theorem wertInMo_nachAnfang {Z Z' : Zustand F Ort Wert} {t : F} {l : Etikett Ort Wert}
    (hs : Z.Schritt t l Z') (anfang : Ort → Wert) (x : Ort)
    (hneu : ¬ ∃ i, ∃ h : i < Z.ev.length,
      (Z.ev[i]'h).lab.art.schreibt ∧ (Z.ev[i]'h).lab.ort = x)
    (hwert : l.art.schreibt → l.ort = x → l.geschrieben = anfang x) :
    Z.graph.wertInMo anfang x = Z'.graph.wertInMo anfang x := by
  classical
  have leer : ∀ w, Z.graph.schreibt w → Z.graph.ort w ≠ x := by
    intro w hw hwo
    apply hneu
    refine ⟨w.val, w.isLt, ?_, hwo⟩
    simpa only [Gabbro.Core.Speicher.Graph.schreibt, Gabbro.Core.Speicher.Zustand.graph] using hw
  have vorWert : Z.graph.wertInMo anfang x = anfang x :=
    Gabbro.Core.Speicher.Graph.wertInMo_ohneSchreiben _ x leer
  by_cases schr : l.art.schreibt ∧ l.ort = x
  · let j : Fin Z'.ev.length :=
      ⟨Z.ev.length, by rw [laenge_angehaengt hs.ev]; exact Nat.lt_succ_self _⟩
    have hltj : Z.ev.length < Z'.ev.length := by
      rw [laenge_angehaengt hs.ev]
      exact Nat.lt_succ_self _
    have hget : (Z'.ev[j.val]'j.isLt) = ⟨t, l⟩ :=
      getElem_angehaengt_neu hs.ev hltj
    have letzt : Z'.graph.MoLetzte x j := by
      refine ⟨?_, ?_, ?_⟩
      · simpa only [Gabbro.Core.Speicher.Graph.schreibt, Gabbro.Core.Speicher.Zustand.graph, hget] using schr.1
      · simpa only [Gabbro.Core.Speicher.Graph.ort, Gabbro.Core.Speicher.Zustand.graph, hget] using schr.2
      · intro v hv hvo
        have hvle : v.val ≤ Z.ev.length := by
          have hlen : Z'.ev.length = Z.ev.length + 1 := laenge_angehaengt hs.ev
          have hvl0 : v.val < Z'.ev.length := v.isLt
          omega
        rcases lt_or_eq_of_le hvle with hvlt | hveq
        · exfalso
          apply hneu
          have hvl : v.val < Z'.ev.length := v.isLt
          have g1 := getElem_angehaengt hs.ev hvlt hvl
          change (Z'.ev[v.val]'hvl).lab.art.schreibt at hv
          change (Z'.ev[v.val]'hvl).lab.ort = x at hvo
          rw [g1] at hv hvo
          exact ⟨v.val, hvlt, hv, hvo⟩
        · exact Or.inl (Fin.ext hveq)
    rw [vorWert, Gabbro.Core.Speicher.Graph.wertInMo_vonLetztem hs.konsistent.wf anfang letzt]
    change anfang x = (Z'.ev[j.val]'j.isLt).lab.geschrieben
    rw [hget]
    exact (hwert schr.1 schr.2).symm
  · exact Z.wertInMo_nachSchritt hs anfang x (fun hsw hox => schr ⟨hsw, hox⟩)

/-- The property "every write at `x` writes the initial value" is preserved by an append whose
    new event, when it writes at `x`, writes that value. -/
theorem halt_nachSchritt {Z Z' : Zustand F Ort Wert} {t : F} {l : Etikett Ort Wert}
    (hs : Z.Schritt t l Z') (anfang : Ort → Wert) (x : Ort)
    (halt : ∀ w, Z.graph.schreibt w → Z.graph.ort w = x →
      (Z.graph.lab w).geschrieben = anfang x)
    (lneu : l.art.schreibt → l.ort = x → l.geschrieben = anfang x) :
    ∀ w, Z'.graph.schreibt w → Z'.graph.ort w = x →
      (Z'.graph.lab w).geschrieben = anfang x := by
  classical
  intro w hw hwo
  by_cases img : ∃ a : Fin Z.ev.length, hs.einbetten a = w
  · obtain ⟨a, rfl⟩ := img
    have haS : Z.graph.schreibt a := (hs.alt_einbettung.schreibt a).2 hw
    have haO : Z.graph.ort a = x := by
      rw [hs.alt_einbettung.ort a]
      exact hwo
    rw [← hs.alt_einbettung.lab a]
    exact halt a haS haO
  · have hlen : Z'.ev.length = Z.ev.length + 1 := laenge_angehaengt hs.ev
    have hvle : w.val ≤ Z.ev.length := by omega
    have weq : w.val = Z.ev.length := by
      by_contra hne
      have hvlt : w.val < Z.ev.length := by omega
      let a : Fin Z.ev.length := ⟨w.val, hvlt⟩
      exact img ⟨a, Fin.ext rfl⟩
    have hltj : Z.ev.length < Z'.ev.length := by omega
    have hget : (Z'.ev[w.val]'w.isLt) = ⟨t, l⟩ := by
      have hvEq : w = ⟨Z.ev.length, hltj⟩ := Fin.ext weq
      rw [hvEq]
      exact getElem_angehaengt_neu hs.ev hltj
    change (Z'.ev[w.val]'w.isLt).lab.geschrieben = anfang x
    rw [hget]
    apply lneu
    · simpa only [Gabbro.Core.Speicher.Graph.schreibt, Gabbro.Core.Speicher.Zustand.graph, hget]
        using hw
    · simpa only [Gabbro.Core.Speicher.Graph.ort, Gabbro.Core.Speicher.Zustand.graph, hget]
        using hwo

/-- Appending a step whose every write at `x` (old or new) writes the initial value keeps the
    current content at `x` equal to that value. -/
theorem wertInMo_nachSchritt_ausschliesslichAnfang {Z Z' : Zustand F Ort Wert}
    {t : F} {l : Etikett Ort Wert} (hs : Z.Schritt t l Z') (anfang : Ort → Wert) (x : Ort)
    (halt : ∀ w, Z.graph.schreibt w → Z.graph.ort w = x →
      (Z.graph.lab w).geschrieben = anfang x)
    (lneu : l.art.schreibt → l.ort = x → l.geschrieben = anfang x) :
    Z'.graph.wertInMo anfang x = anfang x := by
  classical
  apply Gabbro.Core.Speicher.Graph.wertInMo_ausschliesslichAnfang hs.konsistent.wf anfang x
  exact halt_nachSchritt hs anfang x halt lneu

/-- The initial-write property survives a lazy materialisation. -/
theorem halt_nachInitialisierung {anfang : Ort → Wert} {l : Gabbro.Core.Speicher.Etikett Ort Wert}
    {g g0 : Speicher.Zustand (Gabbro.Core.Maschine.SpeicherAkteur Ort) Ort Wert} {es}
    (vor : Gabbro.Core.Maschine.Initialisierung anfang l g es g0) (x : Ort)
    (halt : ∀ w, g.graph.schreibt w → g.graph.ort w = x →
      (g.graph.lab w).geschrieben = anfang x) :
    ∀ w, g0.graph.schreibt w → g0.graph.ort w = x →
      (g0.graph.lab w).geschrieben = anfang x := by
  cases vor with
  | ohne _ => exact halt
  | erste _ _ hs =>
      apply halt_nachSchritt hs anfang x halt
      intro hsw hox
      rw [hox]

/-- A memory trace whose real writes avoid the observed cells preserves current content there.
    Synthetic initial writes write the initial value at a cell with no earlier write, so they too
    leave the content unchanged. -/
theorem Speicherfolge.wertInMo_erhaelt {anfang : Zelle → Int} {P : Zelle → Prop}
    {g g' : Gabbro.Core.Maschine.SpeicherGraph Zelle Int}
    {f : Gabbro.Core.Maschine.SpeicherAkteur Zelle} {labels es}
    (folge : Gabbro.Core.Maschine.Speicherfolge anfang f g labels es g')
    (hfp : ∀ l ∈ labels, ∀ z, P z → l.art.schreibt → l.ort ≠ z) :
    ∀ z, P z → g.graph.wertInMo anfang z = g'.graph.wertInMo anfang z := by
  induction folge with
  | nil => intro z _; rfl
  | @cons g g0 g1 g2 l ls init es vor hs nach ih =>
      intro z hz
      have hg0 : g.graph.wertInMo anfang z = g0.graph.wertInMo anfang z := by
        cases vor with
        | ohne _ => rfl
        | erste mem neu step =>
            by_cases hzl : l.ort = z
            · apply wertInMo_nachAnfang step anfang z
              · intro h
                exact neu (by simpa only [Gabbro.Core.Maschine.HatQuelle, ← hzl] using h)
              · intro hsw hox
                rw [hox]
            · apply wertInMo_nachSchritt step anfang z
              intro hsw hox
              exact hzl hox
      have hg1 : g0.graph.wertInMo anfang z = g1.graph.wertInMo anfang z := by
        apply wertInMo_nachSchritt hs anfang z
        intro hsw hox
        exact hfp l List.mem_cons_self z hz hsw hox
      exact hg0.trans (hg1.trans (ih (fun l' hmem => hfp l' (List.mem_cons_of_mem _ hmem)) z hz))

end Zustand

end Gabbro.Core.Speicher
