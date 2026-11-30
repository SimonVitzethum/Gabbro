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

end Zustand

end Gabbro.Core.Speicher
