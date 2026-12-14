module

public import Core.Trusted.Proofs.K3.M1.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-- The declarations of the `recoverDurable` header text are well formed. -/
theorem declsWF_recoverDurable : DeclsWellFormed (rText [.durable 0 1, .recover [.eq 0 1]]) := by
  have hprint : ∀ d ∈ ([.durable 0 1, .recover [.eq 0 1]] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with h | h <;> rw [h]
    · exact True.intro
    · exact List.cons_ne_nil _ _
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.durable 0 1, .recover [.eq 0 1]]) →
      d = .durable 0 1 ∨ d = .recover [.eq 0 1] := by
    intro d hd
    have h2 := (mem_declsOf_rText hprint).mp hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at h2
    exact h2
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
      | (intro a h; have hd := hmem h; simp only [DeclLine.outside.injEq] at hd;
          exact absurd hd.1 (show ¬ ((0 : Nat) = 1) by omega))
      | (intro a h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          first
            | (skip
                  rw [DeclLine.recover.injEq] at hd
                  cases hd
                  refine ⟨0, 1, ?_, by omega, ?_⟩
                  exact (mem_declsOf_rText hprint).mpr List.mem_cons_self
                  intro t ht
                  simp only [List.mem_singleton] at ht
                  subst ht
                  exact ⟨by omega, by omega⟩)
            | exact nomatch hd)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.durable.injEq] at hd) <;> (try obtain ⟨rfl, rfl⟩ := hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try exact ⟨by omega, by omega, by omega⟩) <;> exact nomatch hd)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.recover.injEq] at hd) <;> (try cases hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try intro t ht) <;> (try simp only [List.mem_singleton] at ht) <;>
          (try subst ht) <;> (try exact ⟨by omega, by omega⟩) <;> exact nomatch hd)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;> first
            | (skip
                  rw [DeclLine.sends.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  refine ⟨[], ?_⟩
                  exact (mem_declsOf_rText hprint).mpr (by
                    simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true,
                      true_or]))
            | (skip
                  rw [DeclLine.asks.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  refine ⟨[], ?_⟩
                  exact (mem_declsOf_rText hprint).mpr (by
                    simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true,
                      true_or])))
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          first
            | (skip
                  rw [DeclLine.sends.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  have h64 := pow64_pair.1;
                  exact ⟨by omega, fun t ht => by cases ht⟩)
            | (skip
                  rw [DeclLine.asks.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  have h64 := pow64_pair.1;
                  exact ⟨by omega, fun t ht => by cases ht⟩))
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq,
          show ¬ ((16 : Nat) = 17) by omega, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h1 h2; cases hmem h2 <;> simp only [reduceCtorEq] at *; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d e f h; cases hmem h <;> contradiction)
      | (intro a b c d e h; cases hmem h <;> contradiction)
      | (intro a b c d h; cases hmem h <;> contradiction)
      | (intro a b c h; cases hmem h <;> contradiction)
      | (intro a b h; cases hmem h <;> contradiction)
      | (intro a h; cases hmem h <;> contradiction)

/-- The declarations of the `reach` header text are well formed. -/
theorem declsWF_reach : DeclsWellFormed (rText [.sends 0 [], .asks 0 []]) := by
  have hprint : ∀ d ∈ ([.sends 0 [], .asks 0 []] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hd
    rcases hd with h | h <;> rw [h] <;> exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.sends 0 [], .asks 0 []]) →
      d = .sends 0 [] ∨ d = .asks 0 [] := by
    intro d hd
    have h2 := (mem_declsOf_rText hprint).mp hd
    simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at h2
    exact h2
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
      | (intro a h; have hd := hmem h; simp only [DeclLine.outside.injEq] at hd;
          exact absurd hd.1 (show ¬ ((0 : Nat) = 1) by omega))
      | (intro a h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht; exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          first
            | (skip
                  rw [DeclLine.recover.injEq] at hd
                  cases hd
                  refine ⟨0, 1, ?_, by omega, ?_⟩
                  exact (mem_declsOf_rText hprint).mpr List.mem_cons_self
                  intro t ht
                  simp only [List.mem_singleton] at ht
                  subst ht
                  exact ⟨by omega, by omega⟩)
            | exact nomatch hd)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.durable.injEq] at hd) <;> (try obtain ⟨rfl, rfl⟩ := hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try exact ⟨by omega, by omega, by omega⟩) <;> exact nomatch hd)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.recover.injEq] at hd) <;> (try cases hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try intro t ht) <;> (try simp only [List.mem_singleton] at ht) <;>
          (try subst ht) <;> (try exact ⟨by omega, by omega⟩) <;> exact nomatch hd)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;> first
            | (skip
                  rw [DeclLine.sends.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  refine ⟨[], ?_⟩
                  exact (mem_declsOf_rText hprint).mpr (by
                    simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true,
                      true_or]))
            | (skip
                  rw [DeclLine.asks.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  refine ⟨[], ?_⟩
                  exact (mem_declsOf_rText hprint).mpr (by
                    simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true,
                      true_or])))
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          first
            | (skip
                  rw [DeclLine.sends.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  have h64 := pow64_pair.1;
                  exact ⟨by omega, fun t ht => by cases ht⟩)
            | (skip
                  rw [DeclLine.asks.injEq] at hd
                  obtain ⟨rfl, rfl⟩ := hd
                  have h64 := pow64_pair.1;
                  exact ⟨by omega, fun t ht => by cases ht⟩))
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq,
          show ¬ ((16 : Nat) = 17) by omega, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h1 h2; cases hmem h2 <;> simp only [reduceCtorEq] at *; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b h1 h2; cases hmem h1 <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b h1 h2; cases hmem h2 <;> contradiction)
      | (intro a b c d e f h; cases hmem h <;> contradiction)
      | (intro a b c d e h; cases hmem h <;> contradiction)
      | (intro a b c d h; cases hmem h <;> contradiction)
      | (intro a b c h; cases hmem h <;> contradiction)
      | (intro a b h; cases hmem h <;> contradiction)
      | (intro a h; cases hmem h <;> contradiction)

end Gabbro.Core.Goal.M1.RefS
