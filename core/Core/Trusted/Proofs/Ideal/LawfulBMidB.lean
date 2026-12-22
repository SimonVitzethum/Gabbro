module

public import Core.Trusted.Proofs.Ideal.LawfulBMidA
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Sort

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
open Gabbro.Core.IdealRun

theorem trailingRecv_pre :
    ∃ x y : Execution,
      x = Execution.ofList [Ev.endCtx 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0, Ev.recv 0 ⟨0, 0, 0⟩]
          (fun _ => 0) ∧
      y = Execution.ofList [Ev.endCtx 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0] (fun _ => 0) ∧
      (x.event 0 = some (Ev.endCtx 0 0)) ∧
      (x.event 1 = some (Ev.tick 0 1 false)) ∧
      (x.event 2 = some (Ev.touch 0 0 0)) ∧
      (x.event 3 = some (Ev.recv 0 ⟨0, 0, 0⟩)) ∧
      (y.event 0 = some (Ev.endCtx 0 0)) ∧
      (y.event 1 = some (Ev.tick 0 1 false)) ∧
      (y.event 2 = some (Ev.touch 0 0 0)) ∧
      (∀ i, 4 ≤ i → x.event i = none) ∧
      (∀ i, 3 ≤ i → y.event i = none) ∧
      (∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧
      (∀ k, y.event k ≠ some .crash ∧ y.event k ≠ some .crashWarm) ∧
      (∀ c n i, x.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0)) ∧
      (∀ c n i, y.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0)) ∧
      (∀ i, x.InputAt (fun _ => false) i ↔ i = 3) ∧
      (∀ i, ¬ y.InputAt (fun _ => false) i) ∧
      (∀ c n vs, x.InputViewIn (fun _ => false) c n vs → vs = if c = 0 ∧ n = 0 then
          [none, some (Ev.recv 0 ⟨0, 0, 0⟩)] else []) ∧
      (∀ c n vs, y.InputViewIn (fun _ => false) c n vs → vs = if c = 0 ∧ n = 0 then [none] else []) := by
  set x : Execution := Execution.ofList [Ev.endCtx 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0,
    Ev.recv 0 ⟨0, 0, 0⟩] (fun _ => 0) with hxdef
  set y : Execution := Execution.ofList [Ev.endCtx 0 0, Ev.tick 0 1 false, Ev.touch 0 0 0]
    (fun _ => 0) with hydef
  have he0 : x.event 0 = some (Ev.endCtx 0 0) := rfl
  have he1 : x.event 1 = some (Ev.tick 0 1 false) := rfl
  have he2 : x.event 2 = some (Ev.touch 0 0 0) := rfl
  have he3 : x.event 3 = some (Ev.recv 0 ⟨0, 0, 0⟩) := rfl
  have hf0 : y.event 0 = some (Ev.endCtx 0 0) := rfl
  have hf1 : y.event 1 = some (Ev.tick 0 1 false) := rfl
  have hf2 : y.event 2 = some (Ev.touch 0 0 0) := rfl
  have henx : ∀ i, 4 ≤ i → x.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have heny : ∀ i, 3 ≤ i → y.event i = none := fun i hi =>
    List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)
  have hcrx : ∀ k, x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm := by
    intro k
    constructor
    · intro hk
      by_cases hk4 : k < 4
      · interval_cases k <;> simp only [he0, he1, he2, he3] at hk <;> cases hk
      · rw [henx k (by omega)] at hk; cases hk
    · intro hk
      by_cases hk4 : k < 4
      · interval_cases k <;> simp only [he0, he1, he2, he3] at hk <;> cases hk
      · rw [henx k (by omega)] at hk; cases hk
  have hcry : ∀ k, y.event k ≠ some .crash ∧ y.event k ≠ some .crashWarm := by
    intro k
    constructor
    · intro hk
      by_cases hk3 : k < 3
      · interval_cases k <;> simp only [hf0, hf1, hf2] at hk <;> cases hk
      · rw [heny k (by omega)] at hk; cases hk
    · intro hk
      by_cases hk3 : k < 3
      · interval_cases k <;> simp only [hf0, hf1, hf2] at hk <;> cases hk
      · rw [heny k (by omega)] at hk; cases hk
  have hsx : ∀ i, x.startOf i = 0 := fun i => startOf_eq_zero hcrx i
  have hsy : ∀ i, y.startOf i = 0 := fun i => startOf_eq_zero hcry i
  have hcandy : ∀ c n i, y.CourseCand (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1)) := by
    intro c n i
    by_cases hi : i < 3
    · interval_cases i
      · constructor
        · rintro ⟨e, he, hctx, -, -, hs⟩
          rw [hf0] at he
          have hrfl : e = Ev.endCtx 0 0 := Option.some.inj he.symm
          subst hrfl
          refine ⟨?_, ?_, Or.inl rfl⟩
          · rcases hctx with h | h
            · exact h.symm
            · cases h.2
          · rw [hsy 0] at hs; exact hs.symm
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨Ev.endCtx 0 0, hf0, Or.inl rfl, rfl, rfl, hsy 0⟩
      · constructor
        · rintro ⟨e, he, hctx, -, -, hs⟩
          rw [hf1] at he
          have hrfl : e = Ev.tick 0 1 false := Option.some.inj he.symm
          subst hrfl
          refine ⟨?_, ?_, Or.inr rfl⟩
          · rcases hctx with h | h
            · exact h.symm
            · cases h.2
          · rw [hsy 1] at hs; exact hs.symm
        · rintro ⟨rfl, rfl, -⟩
          exact ⟨Ev.tick 0 1 false, hf1, Or.inl rfl, rfl, rfl, hsy 1⟩
      · constructor
        · rintro ⟨e, he, -, -, ht, -⟩
          rw [hf2] at he
          have hrfl : e = Ev.touch 0 0 0 := Option.some.inj he.symm
          subst hrfl
          cases ht
        · rintro ⟨-, -, h⟩
          rcases h with h | h <;> omega
    · constructor
      · rintro ⟨e, he, -⟩
        rw [heny i (by omega)] at he; cases he
      · rintro ⟨-, -, h⟩
        rcases h with rfl | rfl <;> omega
  have hcandx : ∀ c n i, x.CourseCand (fun _ => false) c n i ↔
      (c = 0 ∧ n = 0 ∧ (i = 0 ∨ i = 1 ∨ i = 3)) := by
    intro c n i
    by_cases hi3 : i = 3
    · subst hi3
      constructor
      · rintro ⟨e, he, hctx, -, -, hs⟩
        rw [he3] at he
        have hrfl : e = Ev.recv 0 ⟨0, 0, 0⟩ := Option.some.inj he.symm
        subst hrfl
        refine ⟨?_, ?_, Or.inr (Or.inr rfl)⟩
        · rcases hctx with h | h
          · exact h.symm
          · cases h.2
        · rw [hsx 3] at hs; exact hs.symm
      · rintro ⟨rfl, rfl, -⟩
        exact ⟨Ev.recv 0 ⟨0, 0, 0⟩, he3, Or.inl rfl, rfl, rfl, hsx 3⟩
    · by_cases hi : i < 3
      · have hieq : x.event i = y.event i := by
          interval_cases i <;> simp only [he0, he1, he2, hf0, hf1, hf2]
        have htr : x.CourseCand (fun _ => false) c n i ↔ y.CourseCand (fun _ => false) c n i := by
          constructor
          · rintro ⟨e, he, hctx, ho, ht, hs⟩
            refine ⟨e, ?_, hctx, ho, ht, ?_⟩
            · rw [← hieq]; exact he
            · rw [hsy i]; rw [hsx i] at hs; exact hs
          · rintro ⟨e, he, hctx, ho, ht, hs⟩
            refine ⟨e, ?_, hctx, ho, ht, ?_⟩
            · rw [hieq]; exact he
            · rw [hsx i]; rw [hsy i] at hs; exact hs
        rw [htr, hcandy]
        constructor
        · rintro ⟨h1, h2, h3⟩
          refine ⟨h1, h2, ?_⟩
          rcases h3 with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · rintro ⟨h1, h2, h3⟩
          rcases h3 with rfl | rfl | rfl
          · exact ⟨h1, h2, Or.inl rfl⟩
          · exact ⟨h1, h2, Or.inr rfl⟩
          · omega
      · constructor
        · rintro ⟨e, he, -⟩
          rw [henx i (by omega)] at he; cases he
        · rintro ⟨-, -, h⟩
          rcases h with rfl | rfl | rfl <;> omega
  have hincx : ∀ c n i, x.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0) := by
    intro c n i
    constructor
    · rintro ⟨hcand, hend⟩
      obtain ⟨rfl, rfl, hdisj⟩ := (hcandx c n i).mp hcand
      refine ⟨rfl, rfl, ?_⟩
      rcases hdisj with rfl | rfl | rfl
      · rfl
      · exact absurd he0 (hend 0 0 (by omega) (hsx 0))
      · exact absurd he0 (hend 0 0 (by omega) (hsx 0))
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨(hcandx 0 0 0).mpr ⟨rfl, rfl, Or.inl rfl⟩, fun j _ hj _ => absurd hj (Nat.not_lt_zero j)⟩
  have hincy : ∀ c n i, y.InCourse (fun _ => false) c n i ↔ (c = 0 ∧ n = 0 ∧ i = 0) := by
    intro c n i
    constructor
    · rintro ⟨hcand, hend⟩
      obtain ⟨rfl, rfl, hdisj⟩ := (hcandy c n i).mp hcand
      refine ⟨rfl, rfl, ?_⟩
      rcases hdisj with rfl | rfl
      · rfl
      · exact absurd hf0 (hend 0 0 (by omega) (hsy 0))
    · rintro ⟨rfl, rfl, rfl⟩
      exact ⟨(hcandy 0 0 0).mpr ⟨rfl, rfl, Or.inl rfl⟩, fun j _ hj _ => absurd hj (Nat.not_lt_zero j)⟩
  have hnoinput : ∀ (z : Execution) (i : Nat) (e : Ev), z.event i = some e →
      (e = Ev.endCtx 0 0 ∨ e = Ev.tick 0 1 false ∨ e = Ev.touch 0 0 0) →
      ¬ z.InputAt (fun _ => false) i := by
    intro z i e he hi h
    rcases hi with rfl | rfl | rfl <;>
      rcases h with ⟨c, m, he1⟩ | ⟨c, v, he1⟩ | ⟨c, b, s, g, o, l, k, p, d, ly, _, he1⟩ |
        ⟨c, s, l, k, p, d, ly, ex, _, _, he1⟩ | ⟨_, _, _, he1 | he1⟩ | ⟨e', he1, -, hg⟩ | ⟨e', j, he1, hread, -⟩ <;>
      rw [he] at he1 <;>
      first | (have hrfl := Option.some.inj he1.symm; subst hrfl; obtain ⟨w, hw⟩ := hg; exact False.elim hw) |
        (cases he1; simp only [Ev.ReadsFrom] at hread) | cases he1
  have hinpx : ∀ i, x.InputAt (fun _ => false) i ↔ i = 3 := by
    intro i
    by_cases hi : i < 4
    · interval_cases i
      · constructor
        · intro h
          exact absurd h (hnoinput x 0 (Ev.endCtx 0 0) he0 (Or.inl rfl))
        · intro h; omega
      · constructor
        · intro h
          exact absurd h (hnoinput x 1 (Ev.tick 0 1 false) he1 (Or.inr (Or.inl rfl)))
        · intro h; omega
      · constructor
        · intro h
          exact absurd h (hnoinput x 2 (Ev.touch 0 0 0) he2 (Or.inr (Or.inr rfl)))
        · intro h; omega
      · constructor
        · intro _
          rfl
        · intro _
          exact Or.inl ⟨0, ⟨0, 0, 0⟩, he3⟩
    · constructor
      · intro h
        rcases h with ⟨c, m, he⟩ | ⟨c, v, he⟩ | ⟨c, b, s, g, o, l, k, p, d, ly, _, he⟩ |
          ⟨c, s, l, k, p, d, ly, ex, _, _, he⟩ | ⟨_, _, _, he | he⟩ | ⟨e, he, -, -, hread⟩ | ⟨e, j, he, hread, -⟩ <;>
          rw [henx i (by omega)] at he <;> cases he
      · intro h; omega
  have hinpy : ∀ i, ¬ y.InputAt (fun _ => false) i := by
    intro i h
    by_cases hi : i < 3
    · interval_cases i
      · exact hnoinput y 0 (Ev.endCtx 0 0) hf0 (Or.inl rfl) h
      · exact hnoinput y 1 (Ev.tick 0 1 false) hf1 (Or.inr (Or.inl rfl)) h
      · exact hnoinput y 2 (Ev.touch 0 0 0) hf2 (Or.inr (Or.inr rfl)) h
    · rcases h with ⟨c, m, he⟩ | ⟨c, v, he⟩ | ⟨c, b, s, g, o, l, k, p, d, ly, _, he⟩ |
        ⟨c, s, l, k, p, d, ly, ex, _, _, he⟩ | ⟨_, _, _, he | he⟩ | ⟨e, he, -, -, hread⟩ | ⟨e, j, he, hread, -⟩ <;>
        rw [heny i (by omega)] at he <;> cases he
  have hviewx : ∀ c n vs, x.InputViewIn (fun _ => false) c n vs →
      vs = if c = 0 ∧ n = 0 then [none, some (Ev.recv 0 ⟨0, 0, 0⟩)] else [] := by
    intro c n vs hv
    obtain ⟨is, hp, hm, hmap⟩ := hv
    by_cases hc : c = 0 ∧ n = 0
    · have his : is = [0, 3] := by
        apply hp.eq_of_mem_iff (List.pairwise_cons.mpr
          ⟨fun a ha => by simp only [List.mem_singleton] at ha; omega,
            List.pairwise_cons.mpr ⟨fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil⟩⟩)
        intro a
        have h1 := hm a
        constructor
        · intro ha
          have ha' := h1.mp ha
          rcases ha'.2 with hinc | hinput
          · have h0 := ((hincx c n a).mp hinc).2.2
            simp only [List.mem_cons]
            exact Or.inl h0
          · have h3 := (hinpx a).mp hinput
            simp only [List.mem_cons]
            exact Or.inr (Or.inl h3)
        · intro ha
          simp only [List.mem_cons] at ha
          apply h1.mpr
          rcases ha with rfl | rfl | ha
          · exact ⟨(hcandx c n 0).mpr ⟨hc.1, hc.2, Or.inl rfl⟩,
              Or.inl ((hincx c n 0).mpr ⟨hc.1, hc.2, rfl⟩)⟩
          · exact ⟨(hcandx c n 3).mpr ⟨hc.1, hc.2, Or.inr (Or.inr rfl)⟩,
              Or.inr ((hinpx 3).mpr rfl)⟩
          · exact absurd ha List.not_mem_nil
      rw [if_pos hc]
      rw [his] at hmap
      rw [← hmap]
      simp only [List.map_cons, List.map_nil]
      rw [if_neg (fun h => absurd ((hinpx 0).mp h) (by omega)), if_pos ((hinpx 3).mpr rfl), he3]
      rfl
    · have his : is = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have ha' := (hm a).mp ha
        rcases ha'.2 with hinc | hinput
        · exact hc ⟨((hincx c n a).mp hinc).1, ((hincx c n a).mp hinc).2.1⟩
        · have h3 := (hinpx a).mp hinput
          subst h3
          exact hc ⟨((hcandx c n 3).mp ha'.1).1, ((hcandx c n 3).mp ha'.1).2.1⟩
      rw [if_neg hc]
      rw [his] at hmap
      exact hmap.symm
  have hviewy : ∀ c n vs, y.InputViewIn (fun _ => false) c n vs →
      vs = if c = 0 ∧ n = 0 then [none] else [] := by
    intro c n vs hv
    obtain ⟨is, hp, hm, hmap⟩ := hv
    by_cases hc : c = 0 ∧ n = 0
    · have his : is = [0] := by
        apply hp.eq_of_mem_iff (List.pairwise_cons.mpr
          ⟨fun a ha => absurd ha List.not_mem_nil, List.Pairwise.nil⟩)
        intro a
        constructor
        · intro ha
          have ha' := (hm a).mp ha
          rcases ha'.2 with hinc | hinput
          · have h0 := ((hincy c n a).mp hinc).2.2
            simp only [List.mem_singleton, h0]
          · exact absurd hinput (hinpy a)
        · intro ha
          simp only [List.mem_singleton] at ha
          subst ha
          exact (hm 0).mpr ⟨(hcandy c n 0).mpr ⟨hc.1, hc.2, Or.inl rfl⟩,
            Or.inl ((hincy c n 0).mpr ⟨hc.1, hc.2, rfl⟩)⟩
      rw [if_pos hc]
      rw [his] at hmap
      rw [← hmap]
      simp only [List.map_cons, List.map_nil]
      rw [if_neg (hinpy 0)]
    · have his : is = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro a ha
        have ha' := (hm a).mp ha
        rcases ha'.2 with hinc | hinput
        · exact hc ⟨((hincy c n a).mp hinc).1, ((hincy c n a).mp hinc).2.1⟩
        · exact absurd hinput (hinpy a)
      rw [if_neg hc]
      rw [his] at hmap
      exact hmap.symm
  exact ⟨x, y, rfl, rfl, he0, he1, he2, he3, hf0, hf1, hf2, henx, heny, hcrx, hcry, hincx, hincy, hinpx, hinpy, hviewx, hviewy⟩

end Gabbro.Core.Axiomatic
