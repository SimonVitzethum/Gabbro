module

public import Core.Trusted.Proofs.K3.M1.Ref.RefS.Heads

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  Well-formedness of the one-line headers the refuters use. Membership in the
  declarations of a singleton header is equality with its line, so every clause whose
  pattern is another declaration is vacuous by constructor distinctness; the clause
  naming the header line itself is arithmetic.
-/

theorem pow64_pair : (0 : Nat) < 2 ^ 64 ∧ (1 : Nat) < 2 ^ 64 := by
  have h63 : (0 : Nat) < 2 ^ 63 := pow_pos (by omega) 63
  have h64 : (2 : Nat) ^ 64 = 2 ^ 63 * 2 := pow_succ 2 63
  exact ⟨by omega, by omega⟩

/-- The declarations of the `budget` header text are well formed. -/
theorem declsWF_budget : DeclsWellFormed (rText [.budget 0 1]) := by
  have hprint : ∀ d ∈ ([.budget 0 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.budget 0 1]) → d = .budget 0 1 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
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

/-- The declarations of the `memLimit` header text are well formed. -/
theorem declsWF_memLimit : DeclsWellFormed (rText [.memLimit 0 1]) := by
  have hprint : ∀ d ∈ ([.memLimit 0 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.memLimit 0 1]) → d = .memLimit 0 1 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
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
/-- The declarations of the `holdLimit` header text are well formed. -/
theorem declsWF_holdLimit : DeclsWellFormed (rText [.holdLimit 0 1]) := by
  have hprint : ∀ d ∈ ([.holdLimit 0 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.holdLimit 0 1]) → d = .holdLimit 0 1 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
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
/-- The declarations of the `share` header text are well formed. -/
theorem declsWF_share : DeclsWellFormed (rText [.share 0 1]) := by
  have hprint : ∀ d ∈ ([.share 0 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.share 0 1]) → d = .share 0 1 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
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
/-- The declarations of the `label` header text are well formed. -/
theorem declsWF_label : DeclsWellFormed (rText [.label 0 1]) := by
  have hprint : ∀ d ∈ ([.label 0 1] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.label 0 1]) → d = .label 0 1 :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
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
/-- The declarations of the `deterministic` header text are well formed. -/
theorem declsWF_deterministic : DeclsWellFormed (rText [.deterministic]) := by
  have hprint : ∀ d ∈ ([.deterministic] : List DeclLine), DeclPrintable d := by
    intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    exact True.intro
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf (rText [.deterministic]) → d = .deterministic :=
    fun hd => List.mem_singleton.mp ((mem_declsOf_rText hprint).mp hd)
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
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
end Gabbro.Core.Goal.M1.RefS
