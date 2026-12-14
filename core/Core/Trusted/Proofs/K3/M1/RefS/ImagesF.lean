module

public import Core.Trusted.Proofs.K3.M1.RefS.ImagesC

@[expose] public section

namespace Gabbro.Core.Goal.M1.RefS

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.S

/-!
  `sImageList` refuter (NV:235, index `4`): determinism against an outside
  write through a declared window that the told prefix absorbs but the
  behaviour word shows.
-/

/-- The declarations of the outside-plus-deterministic header are well formed. -/
theorem declsWF_outDet : DeclsWellFormed (rText [.outside 1 0, .deterministic]) := by
  have hprint : ∀ d ∈ ([.outside 1 0, .deterministic] : List DeclLine),
      DeclPrintable d := by
    intro d hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> exact True.intro
  have hmem : ∀ {d : DeclLine},
      some d ∈ declsOf (rText [.outside 1 0, .deterministic]) →
      d = .outside 1 0 ∨ d = .deterministic := by
    intro d hd
    have hmem := (mem_declsOf_rText hprint).mp hd
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
    exact hmem
  unfold DeclsWellFormed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | exact rText_finalLine _
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, fun t ht => by simp only [List.mem_singleton] at ht; subst ht;
            exact ⟨pow64_pair.1, pow64_pair.1, pow64_pair.2⟩⟩)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h65 := pow64_pair.2;
          exact ⟨by omega, fun o ho => by cases ho⟩)
      | (intro a h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;>
          cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro d hd; rw [rText_declsOf hprint] at hd; simp only [List.mem_map] at hd;
          obtain ⟨x, -, rfl⟩ := hd; rfl)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (rw [rText_declLines hprint]; simp only [List.filterMap_cons, List.filterMap_nil,
          DeclLine.key, Option.toList_some, Option.toList_none, List.append_nil,
          List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true, and_true])
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1;
          have h64 := pow64_pair.1; have h65 := pow64_pair.2;
          exact ⟨by omega, by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1;
          exact ⟨by omega, by omega⟩)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a h; cases hmem h <;> rename_i h1 <;> cases h1; omega)
      | (intro a b c d e h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3;
          rcases h1 with h1 | ⟨g, h1⟩ <;> cases hmem h1 <;> rename_i h4 <;> cases h4 <;>
          contradiction)
      | (intro a b c h1; rcases h1 with h1 | ⟨g, h1⟩ <;>
          cases hmem h1 <;> rename_i h4 <;> cases h4 <;> contradiction)
      | (intro c; constructor <;> rintro ⟨cs, h⟩ <;>
          cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c d e f h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d e h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b h1 h2; cases hmem h1 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d e f h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b h1 h2; cases hmem h2 <;> rename_i h3 <;> cases h3 <;> contradiction)
      | (intro a b c d e f h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c d e h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c d h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b c h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a b h; cases hmem h <;> rename_i h1 <;> cases h1)
      | (intro a h; cases hmem h <;> rename_i h1 <;> cases h1)

end Gabbro.Core.Goal.M1.RefS
