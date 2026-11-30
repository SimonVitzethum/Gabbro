/-
  File:      core/Core/Ast/Semantik/Runtime/PraedikatJetzt.lean
  Subject:   CURRENT-CONTENT INVARIANTS. `Praedikat.gilt` deliberately reads the immutable memory
             plan (`s.initial`); this module isolates the stronger denotation over the content the
             machine actually leads (`wertInMo` of the last write in modification order), its
             footprint preservation theorem, and the counterexample that makes the checker verdict
             load-bearing. A step that writes an observed cell breaks the denotation unless the
             checker has refused that cell.
-/
module

public import Core.Ast.Semantik.Runtime.Praedikat
public import Core.Speicher.Beweise.CurrentContent
public import Core.Ast.Semantik.Runtime.Klasse.Pflichten

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Maschine
open Gabbro.Core.Speicher (Etikett Art)

/-- The current content of a cell as the machine leads it. -/
noncomputable def Zustand.inhalt (s : Zustand) : Zelle → Int :=
  fun z => s.graph.graph.wertInMo s.initial z

/-- The denotation over current memory content. -/
def Praedikat.giltJetzt (q : Praedikat) (s : Zustand) : Prop :=
  q.haelt s.inhalt

/-- Equal current content gives equal denotation. -/
theorem Praedikat.giltJetzt_of_inhalt (q : Praedikat) (s₁ s₂ : Zustand)
    (h : s₁.inhalt = s₂.inhalt) : q.giltJetzt s₁ → q.giltJetzt s₂ :=
  q.haelt_stabil _ _ (fun z _ => congrFun h z)

/-- A graph append that writes none of the observed cells preserves the denotation. The checker's
    footprint verdict supplies exactly this premise; without it a writing step may break the
    invariant (`sicher_braucht_ok`). -/
theorem Praedikat.giltJetzt_nachSchritt (q : Praedikat) {Z Z' : SpeicherGraph Zelle Int}
    {t : SpeicherAkteur Zelle} {l : Etikett Zelle Int}
    (hs : Z.Schritt t l Z') (initial : Zelle → Int)
    (hfp : ∀ z ∈ q.beobachtet, l.art.schreibt → l.ort ≠ z)
    (hq : q.haelt (fun z => Z.graph.wertInMo initial z)) :
    q.haelt (fun z => Z'.graph.wertInMo initial z) := by
  apply q.haelt_stabil _ _ (fun z mem => Z.wertInMo_nachSchritt hs initial z (hfp z mem))
  exact hq

/-- The checker's footprint verdict makes the current-content denotation preserved by any step that
    writes only cells in the command's footprint. Without `ok` the premise is unavailable and a
    writing step can break the invariant (`sicher_braucht_ok`). -/
theorem pruefeBefehlErhalt_erhaelt_giltJetzt (ps : List Praedikat) (b : Befehl) (q : Praedikat)
    (hmem : q ∈ ps) (ok : pruefeBefehlErhalt ps b = true)
    {Z Z' : SpeicherGraph Zelle Int} {t : SpeicherAkteur Zelle} {l : Etikett Zelle Int}
    (hs : Z.Schritt t l Z') (initial : Zelle → Int)
    (hstep : ∀ z, l.art.schreibt → l.ort = z → b.schreibtMoeglich z = true)
    (hq : q.haelt (fun z => Z.graph.wertInMo initial z)) :
    q.haelt (fun z => Z'.graph.wertInMo initial z) := by
  apply q.giltJetzt_nachSchritt hs initial
  · intro z hz hsw hox
    have fp := pruefeBefehlErhalt_richtig ps b q hmem ok z hz
    exact Bool.false_ne_true (by rw [← hstep z hsw hox]; exact fp.symm)
  · exact hq

/-- **The checker verdict is load-bearing.** There is a predicate, a state satisfying it over
    current content, and a single write step at an observed cell after which it fails. A command
    whose footprint contains that cell is refused by `pruefeBefehlErhalt`; accepting it without the
    verdict would break the invariant. -/
theorem sicher_braucht_ok :
    ∃ (q : Praedikat) (s : Zustand) (z : Zelle),
      z ∈ q.beobachtet ∧ q.giltJetzt s ∧
      ∃ (l : Etikett Zelle Int) (t : SpeicherAkteur Zelle)
        (Z' : SpeicherGraph Zelle Int),
        s.graph.Schritt t l Z' ∧ l.art.schreibt ∧ l.ort = z ∧
          ¬ q.haelt (fun x => Z'.graph.wertInMo s.initial x) := by
  let z : Zelle := .region 0 0
  let q : Praedikat := .vgl .eq (.zelle z) (.konst 0)
  let s : Zustand := Leerzustand
  let l : Etikett Zelle Int := ⟨.schreiben, z, .na, 1, 1⟩
  let t : SpeicherAkteur Zelle := .kontext (Kontext.faden 0)
  let Z' : SpeicherGraph Zelle Int := s.graph.senke t l (fun _ => False) 0
  have hsInit : s.graph = Speicher.Zustand.leer := rfl
  have hs : s.graph.Schritt t l Z' := by
    apply Speicher.Zustand.senke_schritt
      ⟨fun i hi _ => by rw [hsInit] at hi; exact Nat.not_lt_zero i hi,
        fun _ _ _ _ h _ => h,
        fun h => False.elim (by simpa only [l, Art.liest] using h),
        fun h => by cases h⟩
    · exact Speicher.Zustand.leer_konsistent
    · exact Speicher.Zustand.leer_vollstaendig
  have gilt : q.giltJetzt s := by
    unfold Praedikat.giltJetzt Zustand.inhalt
    rw [hsInit]
    have hz : ∀ w, (Speicher.Zustand.leer : SpeicherGraph Zelle Int).graph.schreibt w →
        (Speicher.Zustand.leer : SpeicherGraph Zelle Int).graph.ort w ≠ z := by
      intro w _ _
      exact Speicher.Zustand.leer_elim w
    have hwert : (Speicher.Zustand.leer : SpeicherGraph Zelle Int).graph.wertInMo s.initial z =
        s.initial z :=
      Gabbro.Core.Speicher.Graph.wertInMo_ohneSchreiben _ z hz
    simp only [q, Praedikat.haelt, Vergleich.haelt, Ausdruck.wert]
    rw [hwert]
    have hinitial : s.initial z = 0 := rfl
    rw [hinitial]
  have hlenZ : Z'.ev.length = 1 := by
    change (s.graph.senke t l (fun _ => False) 0).ev.length = 1
    simp only [Speicher.Zustand.senke, Speicher.Zustand.anhaengen, Speicher.Zustand.leer, hsInit,
      List.length_append, List.length_singleton, List.length_nil, Nat.zero_add]
  let j : Fin Z'.ev.length := ⟨0, by change 0 < Z'.ev.length; rw [hlenZ]; omega⟩
  have hgetj : (Z'.ev[j.val]'j.isLt) = ⟨t, l⟩ := by
    simp only [j, Z', s, l, hsInit, Speicher.Zustand.leer, Speicher.Zustand.senke,
      Speicher.Zustand.anhaengen, List.nil_append, List.getElem_cons_zero]
  have letzt : Z'.graph.MoLetzte z j := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Gabbro.Core.Speicher.Graph.schreibt, Gabbro.Core.Speicher.Zustand.graph,
        hgetj, l, Art.schreibt]
    · simpa only [Gabbro.Core.Speicher.Graph.ort, Gabbro.Core.Speicher.Zustand.graph, hgetj, l]
    · intro w hw hwo
      have hlt : w.val < 1 := by
        rw [← hlenZ]
        exact w.isLt
      have w0 : w.val = 0 := by omega
      exact Or.inl (Fin.ext w0)
  have hwert : Z'.graph.wertInMo s.initial z = 1 := by
    rw [Gabbro.Core.Speicher.Graph.wertInMo_vonLetztem hs.konsistent.wf s.initial letzt]
    change (Z'.ev[j.val]'j.isLt).lab.geschrieben = 1
    rw [hgetj]
  refine ⟨q, s, z, ?_, gilt, l, t, Z', hs, (by simp only [l, Art.schreibt]), rfl, ?_⟩
  · simp only [q, Praedikat.beobachtet, Ausdruck.zellen, List.append_nil, List.mem_singleton]
  · intro hq
    simp only [q, Praedikat.haelt, Vergleich.haelt, Ausdruck.wert] at hq
    rw [hwert] at hq
    omega

end Gabbro.Core.Ast.Semantik
