module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.DeclWF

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
  have h13 : ∀ as : List RecoverAtom, as = [.eq 0 1] →
      ∃ b n, some (.durable b n) ∈ declsOf (rText [.durable 0 1, .recover [.eq 0 1]]) ∧
        0 < n ∧ ∀ t ∈ as, t.inRegion b n := by
    intro as has
    subst has
    refine ⟨0, 1, ?_, by omega, ?_⟩
    · exact (mem_declsOf_rText hprint).mpr List.mem_cons_self
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      show (0 : Nat) ≤ 0 ∧ 0 < 0 + 1
      exact ⟨Nat.le_refl 0, Nat.zero_lt_one⟩
  have h13app : ∀ as : List RecoverAtom,
      some (.recover as) ∈ declsOf (rText [.durable 0 1, .recover [.eq 0 1]]) →
      ∃ b n, some (.durable b n) ∈ declsOf (rText [.durable 0 1, .recover [.eq 0 1]]) ∧
        0 < n ∧ ∀ t ∈ as, t.inRegion b n := by
    intro as h
    have hd := hmem h
    rcases hd with hd | hd
    · exact nomatch hd
    · rw [DeclLine.recover.injEq] at hd
      exact h13 as hd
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
          exact ⟨by omega, fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht
            exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; exact h13app a h)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.durable.injEq] at hd) <;> (try obtain ⟨rfl, rfl⟩ := hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try exact ⟨by omega, by omega, by omega⟩) <;> contradiction)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.recover.injEq] at hd) <;> (try cases hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try intro t ht) <;> (try simp only [List.mem_singleton] at ht) <;>
          (try subst ht) <;> (try exact ⟨by omega, by omega⟩) <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          (try rw [DeclLine.sends.injEq] at hd) <;> (try rw [DeclLine.asks.injEq] at hd) <;>
          (try obtain ⟨rfl, rfl⟩ := hd) <;> (try refine ⟨[], ?_⟩) <;>
          (try exact (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])) <;>
          exact nomatch hd)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.sends.injEq] at hd) <;> (try rw [DeclLine.asks.injEq] at hd) <;>
          (try obtain ⟨rfl, rfl⟩ := hd) <;> (try have h64 := pow64_pair.1) <;>
          (try exact ⟨by omega, fun t ht => by cases ht⟩) <;> contradiction)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *;
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq,
          show ¬ ((16 : Nat) = 17) by omega, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *;
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h1 h2; cases hmem h2 <;> simp only [reduceCtorEq] at *;
          rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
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
  have hsend : ∀ (c : Ctx) (cs : List Nat), c = 0 → cs = [] →
      ∃ qs, some (.asks c qs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) := by
    intro c cs hc hcs
    subst hc
    subst hcs
    exact ⟨[], (mem_declsOf_rText hprint).mpr (by
      simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩
  have hasks : ∀ (c : Ctx) (qs : List Nat), c = 0 → qs = [] →
      ∃ cs, some (.sends c cs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) := by
    intro c qs hc hqs
    subst hc
    subst hqs
    exact ⟨[], (mem_declsOf_rText hprint).mpr (by
      simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩
  have hsendsB : ∀ (c : Ctx) (cs : List Nat), c = 0 → cs = [] → c < 2 ^ 64 ∧ ∀ t ∈ cs, t < 2 ^ 64 := by
    intro c cs hc hcs
    subst hc
    subst hcs
    exact ⟨pow64_pair.1, fun t ht => by cases ht⟩
  have hasksB : ∀ (c : Ctx) (qs : List Nat), c = 0 → qs = [] → c < 2 ^ 64 ∧ ∀ t ∈ qs, t < 2 ^ 64 := by
    intro c qs hc hqs
    subst hc
    subst hqs
    exact ⟨pow64_pair.1, fun t ht => by cases ht⟩
  have h41 : ∀ (c : Ctx) (cs : List Nat),
      some (.sends c cs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) →
      c < 2 ^ 64 ∧ ∀ t ∈ cs, t < 2 ^ 64 := by
    intro c cs h
    have hd := hmem h
    rcases hd with hd | hd
    · rw [DeclLine.sends.injEq] at hd
      exact hsendsB c cs hd.1 hd.2
    · exact nomatch hd
  have h42 : ∀ (c : Ctx) (qs : List Nat),
      some (.asks c qs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) →
      c < 2 ^ 64 ∧ ∀ t ∈ qs, t < 2 ^ 64 := by
    intro c qs h
    have hd := hmem h
    rcases hd with hd | hd
    · exact nomatch hd
    · rw [DeclLine.asks.injEq] at hd
      exact hasksB c qs hd.1 hd.2
  have h53a : ∀ (c : Ctx) (cs : List Nat),
      some (.sends c cs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) →
      ∃ qs, some (.asks c qs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) := by
    intro c cs h
    have hd := hmem h
    rcases hd with hd | hd
    · rw [DeclLine.sends.injEq] at hd
      exact hsend c cs hd.1 hd.2
    · exact nomatch hd
  have h53b : ∀ (c : Ctx) (qs : List Nat),
      some (.asks c qs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) →
      ∃ cs, some (.sends c cs) ∈ declsOf (rText [.sends 0 [], .asks 0 []]) := by
    intro c qs h
    have hd := hmem h
    rcases hd with hd | hd
    · exact nomatch hd
    · rw [DeclLine.asks.injEq] at hd
      exact hasks c qs hd.1 hd.2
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
          exact ⟨by omega, fun t ht => by
            simp only [List.mem_singleton] at ht; subst ht
            exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          first
            | exact h13 a (by rw [DeclLine.recover.injEq] at hd; exact hd)
            | exact nomatch hd)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.durable.injEq] at hd) <;> (try obtain ⟨rfl, rfl⟩ := hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try exact ⟨by omega, by omega, by omega⟩) <;> contradiction)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          (try rw [DeclLine.recover.injEq] at hd) <;> (try cases hd) <;>
          (try have h64 := pow64_pair.1) <;> (try have h65 := pow64_pair.2) <;>
          (try intro t ht) <;> (try simp only [List.mem_singleton] at ht) <;>
          (try subst ht) <;> (try exact ⟨by omega, by omega⟩) <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> first
            | exact h53a c cs h
            | exact h53b c cs h)
      | (intro a b h; first | exact h41 a b h | exact h42 a b h)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *;
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, List.mem_singleton, Prod.mk.injEq,
          show ¬ ((16 : Nat) = 17) by omega, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *;
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a h; cases hmem h <;> simp only [reduceCtorEq] at *; omega)
      | (intro a b c d e h1 h2; cases hmem h2 <;> simp only [reduceCtorEq] at *;
          rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> contradiction)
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
