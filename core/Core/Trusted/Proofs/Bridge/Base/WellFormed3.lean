module

public import Core.Trusted.Proofs.Bridge.Base.WellFormed2

/-
  The reading of every admitted reference run from the start of a program is a well-formed execution
  of B.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys BookInv)

/-- An event list whose synchronisation goes forward is a well-formed execution. -/
theorem wellFormed_ofList {L : List Ev} {d0 : Ctx → Nat} {m0 : Nat → List Ctx}
    (hf : ∀ i j, Sw (Execution.ofList L d0 m0) i j → i < j) : (Execution.ofList L d0 m0).WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · intro h
      apply Nat.lt_of_not_le
      intro hc
      have hn : L[i]? = none := List.getElem?_eq_none hc
      have h' : (L[i]?).isSome = true := h
      rw [hn] at h'
      cases h'
    · intro h
      show (L[i]?).isSome = true
      rw [List.getElem?_eq_getElem h]
      rfl
  · intro i j e1 e2 hpo he1 he2
    obtain ⟨_, a, b, ha, hb, hc⟩ := hpo
    have h1 := Option.some.inj (ha.symm.trans he1)
    have h2 := Option.some.inj (hb.symm.trans he2)
    subst h1
    subst h2
    exact hc
  · intro i h
    exact Nat.lt_irrefl _ h.1
  · intro i j k h1 h2
    obtain ⟨hij, a, b, ha, hb, hab⟩ := h1
    obtain ⟨hjk, b', c, hb', hc, hbc⟩ := h2
    have hbb := Option.some.inj (hb.symm.trans hb')
    subst hbb
    exact ⟨Nat.lt_trans hij hjk, a, c, ha, hc, hab.trans hbc⟩
  · intro i j e1 e2 hne he1 he2 hc
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨h, e1, e2, he1, he2, hc⟩
    · exact Or.inr ⟨h, e2, e1, he2, he1, hc.symm⟩
  · intro i j h
    obtain ⟨_, c, c', l, rank, hi, hj, _⟩ := h
    exact ⟨c, c', l, rank, hi, hj⟩
  · exact hb_irrefl hf

/-- `WInv` holds for the reading of every admitted run that continues a list it holds for. -/
theorem wInv_run {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    ∀ (rest : Run) (P : List Ev) (rd : Reader) (k : Book), WInv d0 m0 P rd k →
      AdmRun d budget rd.state k rest → ∃ rd' k', WInv d0 m0 (P ++ readEvents rd P.length rest) rd' k'
  | [], P, rd, k, hw, _ => ⟨rd, k, by simpa only [readEvents, List.append_nil] using hw⟩
  | r :: rest, P, rd, k, hw, hrun => by
      cases hrun with
      | cons _ hg hadm hrest =>
          have hw' := wInv_step hw hg hadm
          obtain ⟨rd', k', h⟩ := wInv_run rest (P ++ [rd.event r]) (rd.next P.length r) (k.update r) hw' hrest
          refine ⟨rd', k', ?_⟩
          rw [len_append_one, List.append_assoc] at h
          exact h

/-- The memory of the reading at the start of a program. -/
def startReader (p : Program) : Reader := ⟨(Sys.init p).ref, [], []⟩

theorem wInv_start (p : Program) (d0 : Ctx → Nat) (m0 : Nat → List Ctx) :
    WInv d0 m0 [] (startReader p) Book.empty := by
  refine ⟨?_, ?_, List.Mem.head _, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ _ _ _ _ hj
    cases hj
  · intro j _ hj
    cases hj
  · intro q hq
    cases hq
  · intro j _ _ hj
    cases hj
  · intro j _ _ hj
    cases hj
  · intro x hx
    cases hx
  · intro i j hsw
    exact absurd (sw_events hsw).1 (Nat.not_lt_zero _)

/-- The reading of every admitted run from the start of a program is a well-formed execution of B. -/
theorem wellFormed_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : (readB p run).WellFormed := by
  obtain ⟨_, _, hw⟩ := wInv_run run [] (startReader p) Book.empty
    (wInv_start p (fun _ => p.dom0) p.groups) h
  rw [List.nil_append] at hw
  exact wellFormed_ofList hw.swf

end Gabbro.Core.Bridge
