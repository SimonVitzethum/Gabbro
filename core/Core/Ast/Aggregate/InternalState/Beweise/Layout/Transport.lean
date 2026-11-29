/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Transport.lean
  Subject:   Transport of the static height and continuation predicates between a
             fragment and its appended parts, and from a step to the next frame.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Schritt
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The frame's live height matches the innermost scope at its own position. -/
def FrameOK (p : Fragment) (r : Rahmen) : Prop :=
  ∀ j, r.pc = j → j < p.code.length →
    ∀ S, p.quellScopeAt j = some S → r.lokale.length = S.length

theorem frameOK_of_heightOK {p : Fragment} {r : Rahmen}
    (h : HeightOK p 0 r) : FrameOK p r := by
  intro j hj hjlt S found
  exact h j (by simpa only [Nat.zero_add] using hj) (by simpa only using hjlt) S found

theorem frameOK_nach_schritt {p : Fragment} {entry exit : Nat}
    {i : Nat} {b : Befehl} (hcode : p.code[i]? = some b) {r : Rahmen} {live : Nat → Bool}
    (hs : AlignedSchritt p 0 entry exit) (hcall : IstRufOderRueckkehr b = false)
    (hpc : r.pc = i) (hstop : r.stopp = none)
    (hheight : HeightOK p 0 r) (hcont : ContOK p 0 exit r)
    (hentry : i = 0 → r.lokale.length = entry)
    (here : ∀ S, p.quellScopeAt i = some S → r.lokale.length = S.length)
    (nostop : (b.auswerten r live).stopp = none) :
    FrameOK p (b.auswerten r live) := by
  obtain ⟨step, _, _⟩ := hs i b hcode r live hcall (by simpa only [Nat.zero_add] using hpc) hstop hheight hcont hentry here
  obtain ⟨hH, _, _⟩ := step nostop
  intro j hj hjlt S found
  exact hH j (by simpa only [Nat.zero_add] using hj) hjlt S found

theorem contOK_monge {p : Fragment} {exit : Nat} {r r' : Rahmen}
    (h : ContOK p 0 exit r)
    (sub : ∀ k, k ∈ r'.fortsetzungen → k ∈ r.fortsetzungen) :
    ContOK p 0 exit r' := by
  intro k hk j hj
  exact h k (sub k hk) j hj

theorem heightOK_anhaengen_links {a b : Fragment} {pc0 : Nat} {r : Rahmen}
    (hb : ScopesBounded b) (h : HeightOK (a.anhaengen b) pc0 r) :
    HeightOK a pc0 r := by
  intro j hj hjlt S found
  have found' : (a.anhaengen b).quellScopeAt j = some S := by
    rw [quellScopeAt_anhaengen_links hb hjlt]
    exact found
  have hjlt' : j < (a.anhaengen b).code.length := by
    rw [Fragment.anhaengen, List.length_append]
    omega
  exact h j hj hjlt' S found'

theorem heightOK_anhaengen_rechts {a b : Fragment} {pc0 : Nat} {r : Rahmen}
    (ha : ScopesBounded a) (h : HeightOK (a.anhaengen b) pc0 r) :
    HeightOK b (pc0 + a.code.length) r := by
  intro j hj hjlt S found
  have found' : (a.anhaengen b).quellScopeAt (a.code.length + j) = some S := by
    rw [quellScopeAt_anhaengen_rechts ha hjlt]
    exact found
  have hjsum : pc0 + a.code.length + j = pc0 + (a.code.length + j) := by omega
  rw [hjsum] at hj
  have hjlt' : a.code.length + j < (a.anhaengen b).code.length := by
    rw [Fragment.anhaengen, List.length_append]
    omega
  exact h (a.code.length + j) hj hjlt' S found'

theorem scopesComplete_mitScope {p : Fragment} {S : Scope} (i : Nat)
    (hi : i < (p.mitScope S).code.length) : ∃ T, (p.mitScope S).quellScopeAt i = some T := by
  unfold Fragment.quellScopeAt Fragment.mitScope
  let row : Nat × Nat × Scope := (0, p.code.length, S)
  let rows := p.quellScopes ++ [row]
  cases hfind : rows.find? (fun x => decide (x.1 ≤ i) && decide (i < x.2.1)) with
  | none =>
      have mem : row ∈ rows := by
        simp only [rows, List.mem_append, List.mem_singleton, or_true]
      have hmatch : decide (row.1 ≤ i) && decide (i < row.2.1) = true := by
        have hlt : decide (i < p.code.length) = true := decide_eq_true hi
        simp only [row, decide_eq_true, hlt, Nat.zero_le, decide_true, Bool.true_and]
      exact ((List.find?_eq_none.mp hfind row mem) hmatch).elim
  | some x =>
      refine ⟨x.2.2, ?_⟩
      simp only [rows, hfind, Option.map_some]

end Gabbro.Core.Ast.InternalState
