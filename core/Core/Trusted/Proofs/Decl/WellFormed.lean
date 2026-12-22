module

public import Core.Trusted.Decl.WellFormed

@[expose] public section

namespace Gabbro.Core.Ref

/-- Satisfiable: a text whose only declaration is a durable region of `512` words at word `2 ^ 29` is well
    formed, and its durable region is mappable as the catalogue contracts map it (byte base `2 ^ 32`,
    4 KiB-aligned, byte end `2 ^ 32 + 4096 ≤ 2 ^ 47`). Every other declaration clause of
    `DeclsWellFormed` is vacuous, because the text declares nothing else. -/
theorem DeclsWellFormed_erfuellbar : ∃ text, DeclsWellFormed text ∧
    ∃ b n, some (DeclLine.durable b n) ∈ declsOf text ∧ 0 < n ∧ 512 ∣ b ∧ 2 ^ 29 ≤ b ∧
      b + n ≤ 2 ^ 44 := by
  have hdecls : declsOf "declare durable 536870912 512\n" =
      [some (DeclLine.durable 536870912 512)] := rfl
  have hmem : ∀ {d : DeclLine}, some d ∈ declsOf "declare durable 536870912 512\n" →
      d = .durable 536870912 512 := by
    intro d hd
    rw [hdecls] at hd
    simp only [List.mem_singleton, Option.some.injEq] at hd
    exact hd
  have hdl : declLines "declare durable 536870912 512\n" = [.durable 536870912 512] := rfl
  refine ⟨"declare durable 536870912 512\n", ?_, 536870912, 512, ?_, by omega,
    ⟨1048576, by omega⟩, by omega, by omega⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro d hd
      rw [hdecls] at hd
      simp only [List.mem_singleton, Option.some.injEq] at hd
      subst hd
      rfl
    · intro dv c ps h; cases hmem h
    · intro dv₁ c₁ ps₁ dv₂ c₂ ps₂ h; cases hmem h
    · intro dv c ps h; cases hmem h
    · intro dv c ps h; cases hmem h
    · intro b h; cases hmem h
    · intro c₁ l c₂ h; cases hmem h
    · intro k h; cases hmem h
    · intro c n p r h; cases hmem h
    · intro q p r h; cases hmem h
    · intro q p r k h; cases hmem h
    · intro d n h; cases hmem h
    · intro as h; cases hmem h
    · intro q ws h; cases hmem h
    · intro q p r g h; cases hmem h
    · intro q p r ws h; cases hmem h
    · intro c l k h; cases hmem h
    · intro c l h; cases hmem h
    · intro n h; cases hmem h
    · intro i h; cases hmem h
    · intro n i h; cases hmem h
    · intro i j h; cases hmem h
    · intro i h _; cases hmem h
    · intro c n h; cases hmem h
    · intro d n h; cases hmem h
    · intro l n h; cases hmem h
    · intro c n h; cases hmem h
    · intro c d h; cases hmem h
    · intro c ch h; cases hmem h
    · intro d n h; cases hmem h
    · intro q ws h; cases hmem h
    · intro c n p r h; cases hmem h
    · intro c h; cases hmem h
    · intro c b h; cases hmem h
    · intro q p r h; cases hmem h
    · intro q p r k h; cases hmem h
    · intro ch ts h; cases hmem h
    · intro d n h; cases hmem h
    · intro dv c ps h; cases hmem h
    · intro b h; cases hmem h
    · intro ch q side ts h; cases hmem h
    · intro c cs h; cases hmem h
    · intro c qs h; cases hmem h
    · intro k pt h; cases hmem h
    · intro n h; cases hmem h
    · intro q n h; cases hmem h
    · intro b n h
      have hd2 := hmem h
      injection hd2 with hb hn
      subst hb; subst hn
      exact ⟨by omega, by omega, by omega⟩
    · intro as h; cases hmem h
    · intro c l h; cases hmem h
    · intro d e h; cases hmem h
    · intro n h; cases hmem h
    · rw [hdl]
      simp only [List.filterMap_cons, List.filterMap_nil, DeclLine.key, Option.toList_some,
        List.append_nil, List.nodup_cons, List.nodup_nil, List.not_mem_nil, not_false_eq_true,
        and_true]
    · intro q p r c k _ h; cases hmem h
    · intro q p r h
      rcases h with h | ⟨g, h⟩ <;> cases hmem h
    · intro c
      constructor
      · rintro ⟨cs, h⟩; cases hmem h
      · rintro ⟨qs, h⟩; cases hmem h
    · intro line hl
      have hnil : (splitChars (· == '\n')
          (stripText 0 "declare durable 536870912 512\n".toList)).dropWhile headerLine = [] := rfl
      rw [hnil] at hl
      exact absurd hl List.not_mem_nil
  · rw [hdecls]
    exact List.mem_singleton_self _

end Gabbro.Core.Ref
