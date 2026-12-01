module

public import Core.Trusted.Proofs.Bridge.Base.WellFormed3

/-
  The frame of the proof of bridge B: a property of the events read so far that every admitted step
  keeps holds for the reading of every admitted run from the start of a program.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys BookInv)

/-- A property `I` of the events read so far is kept by every admitted step. -/
def Kept (d0 : Ctx → Nat) (m0 : Nat → List Ctx) (d : Nat) (budget : Domain → Option Nat)
    (I : List Ev → Reader → Book → Prop) : Prop :=
  ∀ P rd k r, WInv d0 m0 P rd k → I P rd k → BookInv budget rd.state k → stepGuarantees d budget rd.state r →
    admitted k rd.state r = true → I (P ++ [rd.event r]) (rd.next P.length r) (k.update r)

theorem kept_run {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat}
    {I : List Ev → Reader → Book → Prop} (hk : Kept d0 m0 d budget I) :
    ∀ (rest : Run) (P : List Ev) (rd : Reader) (k : Book), WInv d0 m0 P rd k → I P rd k →
      AdmRun d budget rd.state k rest → ∃ rd' k', I (P ++ readEvents rd P.length rest) rd' k'
  | [], P, rd, k, _, hi, _ => ⟨rd, k, by simpa only [readEvents, List.append_nil] using hi⟩
  | r :: rest, P, rd, k, hw, hi, hrun => by
      cases hrun with
      | cons hb hg hadm hrest =>
          have hw' := wInv_step hw hg hadm
          have hi' := hk P rd k r hw hi hb hg hadm
          obtain ⟨rd', k', h⟩ := kept_run hk rest (P ++ [rd.event r]) (rd.next P.length r) (k.update r) hw' hi' hrest
          refine ⟨rd', k', ?_⟩
          rw [len_append_one, List.append_assoc] at h
          exact h

/-- A kept property that holds at the start holds for the reading of every admitted run. -/
theorem kept_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    {I : List Ev → Reader → Book → Prop} (hk : Kept (fun _ => p.dom0) p.groups d budget I)
    (h0 : I [] (startReader p) Book.empty) (h : AdmRun d budget (Sys.init p).ref Book.empty run) :
    ∃ rd k, I (readEvents (startReader p) 0 run) rd k := by
  obtain ⟨rd, k, hi⟩ := kept_run hk run [] (startReader p) Book.empty
    (wInv_start p (fun _ => p.dom0) p.groups) h0 h
  rw [List.nil_append] at hi
  exact ⟨rd, k, hi⟩

/-- Every event read so far has the property `Q`. -/
def AllEvents (Q : Ev → Prop) : List Ev → Reader → Book → Prop :=
  fun P _ _ => ∀ (j : Nat) (e : Ev), P[j]? = some e → Q e

/-- `AllEvents Q` is kept when every admitted step is read as an event with `Q`. -/
theorem kept_allEvents {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat}
    {Q : Ev → Prop}
    (hq : ∀ (rd : Reader) (k : Book) (r : Step), BookInv budget rd.state k → stepGuarantees d budget rd.state r →
      admitted k rd.state r = true → Q (rd.event r)) :
    Kept d0 m0 d budget (AllEvents Q) := by
  intro P rd k r _ hi hb hg hadm j e hj
  rcases get_append_cases hj with ⟨_, hj'⟩ | ⟨_, heq⟩
  · exact hi j e hj'
  · subst heq
    exact hq rd k r hb hg hadm

end Gabbro.Core.Bridge
