module

public import Core.Trusted.Proofs.K3.M1.RefS.DeclWF

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Well-formedness of the remaining refuter headers: `constTime`, `outside`, `protocol`,
  `faults`, `ends`, and the two-line `durable`/`recover` and `sends`/`asks` headers.
-/

/-- The declarations of the `constTime` header text are well formed. -/
theorem declsWF_constTime : DeclsWellFormed (rText [.constTime 1]) := by
  have hprint : ∀ d ∈ ([.constTime 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.constTime 1]) → d = .constTime 1 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; omega)
      | (intro a b h; cases hmem h; omega)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a b c d e h; cases hmem h; omega)
      | (intro a h; cases hmem h; omega)
      | (intro a b c d e h1 h2; cases hmem h2; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h)
      | (intro a b c d e f h1 h2; cases hmem h1)
      | (intro a b c d e h1 h2; cases hmem h1)
      | (intro a b c d h1 h2; cases hmem h1)
      | (intro a b c h1 h2; cases hmem h1)
      | (intro a b h1 h2; cases hmem h1)
      | (intro a b c d e f h1 h2; cases hmem h2)
      | (intro a b c d e h1 h2; cases hmem h2)
      | (intro a b c d h1 h2; cases hmem h2)
      | (intro a b c h1 h2; cases hmem h2)
      | (intro a b h1 h2; cases hmem h2)
      | (intro a b c d e f h; cases hmem h)
      | (intro a b c d e h; cases hmem h)
      | (intro a b c d h; cases hmem h)
      | (intro a b c h; cases hmem h)
      | (intro a b h; cases hmem h)
      | (intro a h; cases hmem h)

/-- The declarations of the `outside` header text are well formed. -/
theorem declsWF_outside : DeclsWellFormed (rText [.outside 1 0]) := by
  have hprint : ∀ d ∈ ([.outside 1 0] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.outside 1 0]) → d = .outside 1 0 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; omega)
      | (intro a b h; cases hmem h; omega)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a b c d e h; cases hmem h; omega)
      | (intro a h; cases hmem h; omega)
      | (intro a b c d e h1 h2; cases hmem h2; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h)
      | (intro a b c d e f h1 h2; cases hmem h1)
      | (intro a b c d e h1 h2; cases hmem h1)
      | (intro a b c d h1 h2; cases hmem h1)
      | (intro a b c h1 h2; cases hmem h1)
      | (intro a b h1 h2; cases hmem h1)
      | (intro a b c d e f h1 h2; cases hmem h2)
      | (intro a b c d e h1 h2; cases hmem h2)
      | (intro a b c d h1 h2; cases hmem h2)
      | (intro a b c h1 h2; cases hmem h2)
      | (intro a b h1 h2; cases hmem h2)
      | (intro a b c d e f h; cases hmem h)
      | (intro a b c d e h; cases hmem h)
      | (intro a b c d h; cases hmem h)
      | (intro a b c h; cases hmem h)
      | (intro a b h; cases hmem h)
      | (intro a h; cases hmem h)

/-- The declarations of the `protocol` header text are well formed. -/
theorem declsWF_protocol : DeclsWellFormed (rText [.protocol 0 [(0, 0, 1)]]) := by
  have hprint : ∀ d ∈ ([.protocol 0 [(0, 0, 1)]] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.protocol 0 [(0, 0, 1)]]) → d = .protocol 0 [(0, 0, 1)] :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; omega)
      | (intro a b h; cases hmem h; omega)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a b c d e h; cases hmem h; omega)
      | (intro a h; cases hmem h; omega)
      | (intro a b c d e h1 h2; cases hmem h2; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h)
      | (intro a b c d e f h1 h2; cases hmem h1)
      | (intro a b c d e h1 h2; cases hmem h1)
      | (intro a b c d h1 h2; cases hmem h1)
      | (intro a b c h1 h2; cases hmem h1)
      | (intro a b h1 h2; cases hmem h1)
      | (intro a b c d e f h1 h2; cases hmem h2)
      | (intro a b c d e h1 h2; cases hmem h2)
      | (intro a b c d h1 h2; cases hmem h2)
      | (intro a b c h1 h2; cases hmem h2)
      | (intro a b h1 h2; cases hmem h2)
      | (intro a b c d e f h; cases hmem h)
      | (intro a b c d e h; cases hmem h)
      | (intro a b c d h; cases hmem h)
      | (intro a b c h; cases hmem h)
      | (intro a b h; cases hmem h)
      | (intro a h; cases hmem h)

/-- The declarations of the `faults` header text are well formed. -/
theorem declsWF_faults : DeclsWellFormed (rText [.faults 1 none]) := by
  have hprint : ∀ d ∈ ([.faults 1 none] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.faults 1 none]) → d = .faults 1 none :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; omega)
      | (intro a b h; cases hmem h; omega)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a b c d e h; cases hmem h; omega)
      | (intro a h; cases hmem h; omega)
      | (intro a b c d e h1 h2; cases hmem h2; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h)
      | (intro a b c d e f h1 h2; cases hmem h1)
      | (intro a b c d e h1 h2; cases hmem h1)
      | (intro a b c d h1 h2; cases hmem h1)
      | (intro a b c h1 h2; cases hmem h1)
      | (intro a b h1 h2; cases hmem h1)
      | (intro a b c d e f h1 h2; cases hmem h2)
      | (intro a b c d e h1 h2; cases hmem h2)
      | (intro a b c d h1 h2; cases hmem h2)
      | (intro a b c h1 h2; cases hmem h2)
      | (intro a b h1 h2; cases hmem h2)
      | (intro a b c d e f h; cases hmem h)
      | (intro a b c d e h; cases hmem h)
      | (intro a b c d h; cases hmem h)
      | (intro a b c h; cases hmem h)
      | (intro a b h; cases hmem h)
      | (intro a h; cases hmem h)

/-- The declarations of the `ends` header text are well formed. -/
theorem declsWF_ends : DeclsWellFormed (rText [.ends 0 10 1 2]) := by
  have hprint : ∀ d ∈ ([.ends 0 10 1 2] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.ends 0 10 1 2]) → d = .ends 0 10 1 2 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; cases hmem h; exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h; exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h; omega)
      | (intro a b h; cases hmem h; omega)
      | (intro a b c d h; cases hmem h; omega)
      | (intro a b c d e h; cases hmem h; omega)
      | (intro a h; cases hmem h; omega)
      | (intro a b c d e h1 h2; cases hmem h2; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> cases hmem h)
      | (intro a b c d e f h1 h2; cases hmem h1)
      | (intro a b c d e h1 h2; cases hmem h1)
      | (intro a b c d h1 h2; cases hmem h1)
      | (intro a b c h1 h2; cases hmem h1)
      | (intro a b h1 h2; cases hmem h1)
      | (intro a b c d e f h1 h2; cases hmem h2)
      | (intro a b c d e h1 h2; cases hmem h2)
      | (intro a b c d h1 h2; cases hmem h2)
      | (intro a b c h1 h2; cases hmem h2)
      | (intro a b h1 h2; cases hmem h2)
      | (intro a b c d e f h; cases hmem h)
      | (intro a b c d e h; cases hmem h)
      | (intro a b c d h; cases hmem h)
      | (intro a b c h; cases hmem h)
      | (intro a b h; cases hmem h)
      | (intro a h; cases hmem h)

/-- The declarations of the `recoverDurable` header text are well formed. -/
theorem declsWF_recoverDurable : DeclsWellFormed (rText [.durable 0 1, .recover [.eq 0 1]]) := by
  have hprint : ∀ d ∈ ([.durable 0 1, .recover [.eq 0 1]] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, or_false] at hd
    rcases hd with rfl | rfl
    · exact True.intro
    · exact List.cons_ne_nil _ _
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.durable 0 1, .recover [.eq 0 1]]) →
      d = .durable 0 1 ∨ d = .recover [.eq 0 1] := by
    intro d hd
    have h2 := (mem_declsOf_rText hprint).mp hd
    simp only [List.mem_cons, List.mem_singleton, or_false] at h2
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd); have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b c d e h1 h2; (rcases hmem h2 with hd | hd <;> cases hd); rcases h1 with h1 | ⟨g, h1⟩ <;> (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c d e f h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c d e h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c d h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c d e f h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c d e h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c d h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c d e f h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a h; (rcases hmem h with hd | hd <;> cases hd))

/-- The declarations of the `reach` header text are well formed. -/
theorem declsWF_reach : DeclsWellFormed (rText [.sends 0 [], .asks 0 []]) := by
  have hprint : ∀ d ∈ ([.sends 0 [], .asks 0 []] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.sends 0 [], .asks 0 []]) →
      d = .sends 0 [] ∨ d = .asks 0 [] := by
    intro d hd
    have h2 := (mem_declsOf_rText hprint).mp hd
    simp only [List.mem_cons, List.mem_singleton, or_false] at h2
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
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨by omega, by omega, by omega⟩⟩)
      | (intro a b h; cases hmem h; have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          exact ⟨0, 1, (mem_declsOf_rText hprint).mpr List.mem_cons_self, by omega,
            fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
              exact ⟨by omega, by omega⟩⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.durable.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;>
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.recover.injEq] at hd <;> obtain ⟨rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> have h65 := pow64_pair.2 <;> intro t ht <;>
          simp only [List.mem_singleton] at ht <;> subst ht <;> exact ⟨by omega, by omega⟩)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> have hd := hmem h <;>
          rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          exact ⟨[], (mem_declsOf_rText hprint).mpr (by
            simp only [List.mem_cons, List.mem_singleton, eq_self_iff_true, or_true, true_or])⟩)
      | (intro a b h; have hd := hmem h; rcases hd with hd | hd <;>
          simp only [DeclLine.sends.injEq, DeclLine.asks.injEq] at hd <;> obtain ⟨rfl, rfl⟩ := hd <;>
          have h64 := pow64_pair.1 <;> exact ⟨by omega, fun t ht => by cases ht⟩)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil, List.nodup_cons,
          List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd); have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a h; (rcases hmem h with hd | hd <;> cases hd); omega)
      | (intro a b c d e h1 h2; (rcases hmem h2 with hd | hd <;> cases hd); rcases h1 with h1 | ⟨g, h1⟩ <;> (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;> (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;> (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c d e f h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c d e h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c d h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b h1 h2; (rcases hmem h1 with hd | hd <;> cases hd))
      | (intro a b c d e f h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c d e h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c d h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b h1 h2; (rcases hmem h2 with hd | hd <;> cases hd))
      | (intro a b c d e f h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c d e h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c d h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b c h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a b h; (rcases hmem h with hd | hd <;> cases hd))
      | (intro a h; (rcases hmem h with hd | hd <;> cases hd))

end Gabbro.Core.Goal.M1.RefS
