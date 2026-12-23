module

public import Core.Trusted.Proofs.Decl.PrintDeclText

@[expose] public section

namespace Gabbro.Core.Ref

/-
  A printed declaration text of rows, question labels, budgets and operating-system rows holds only printable ASCII
  and newlines, the character premise of `WellFormedText`.
-/

/-- A printable ASCII character. -/
def PrintableAscii (c : Char) : Prop := 32 ≤ c.toNat ∧ c.toNat ≤ 126

theorem printableAscii_numWord (n : Nat) : ∀ c ∈ numWord n, PrintableAscii c := by
  intro c hc
  have h := Char.isDigit_iff_toNat.mp ((numWord_digitsValue n).2 c hc)
  have h0 : '0'.toNat = 48 := rfl
  have h9 : '9'.toNat = 57 := rfl
  exact ⟨by omega, by omega⟩

theorem printableAscii_declare : ∀ c ∈ "declare".toList, PrintableAscii c := by
  intro c hc
  simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- The words of a row, label, budget, operating-system or durable-region declaration are printable ASCII. -/
theorem printableAscii_printDeclWords {d : DeclLine}
    (hd : (∃ i, d = .row i) ∨ (∃ q n, d = .label q n) ∨ (∃ n, d = .os n) ∨ (∃ c n, d = .budget c n) ∨
      ∃ b n, d = .durable b n) :
    ∀ w ∈ printDeclWords d, ∀ c ∈ w, PrintableAscii c := by
  intro w hw c hc
  simp only [printDeclWords, List.mem_cons] at hw
  rcases hw with rfl | hw
  · exact printableAscii_declare c hc
  · rcases hd with ⟨i, rfl⟩ | ⟨q, n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, n, rfl⟩ | ⟨b, n, rfl⟩ <;>
      simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    · rcases hw with rfl | rfl
      · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      · exact printableAscii_numWord _ c hc
    · rcases hw with rfl | rfl | rfl
      · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      · exact printableAscii_numWord _ c hc
      · exact printableAscii_numWord _ c hc
    · rcases hw with rfl | rfl
      · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨by decide, by decide⟩
      · exact printableAscii_numWord _ c hc
    · rcases hw with rfl | rfl | rfl
      · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      · exact printableAscii_numWord _ c hc
      · exact printableAscii_numWord _ c hc
    · rcases hw with rfl | rfl | rfl
      · simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
      · exact printableAscii_numWord _ c hc
      · exact printableAscii_numWord _ c hc

/-- The character premise of `WellFormedText` holds of a printed text of such declarations. -/
theorem printDeclText_ascii {ds : List DeclLine}
    (hds : ∀ d ∈ ds, (∃ i, d = .row i) ∨ (∃ q n, d = .label q n) ∨ (∃ n, d = .os n) ∨ (∃ c n, d = .budget c n) ∨
      ∃ b n, d = .durable b n) :
    ∀ c ∈ (printDeclText ds).toList, c = '\n' ∨ c = '\t' ∨ (32 ≤ c.toNat ∧ c.toNat ≤ 126) := by
  intro c hc
  rw [show (printDeclText ds).toList = joinLines (ds.map fun d => joinWords (printDeclWords d)) from
    String.toList_ofList] at hc
  rcases mem_joinLines hc with h | ⟨l, hl, hc'⟩
  · exact Or.inl h
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hl
    refine Or.inr (Or.inr ?_)
    rcases mem_joinWords hc' with rfl | ⟨w, hw, hcw⟩
    · exact ⟨by decide, by decide⟩
    · exact printableAscii_printDeclWords (hds d hd) w hw c hcw

/-- A quote outside a comment is refused, whatever follows it. -/
theorem stripText?_quote (r : List Char) : stripText? 0 ('"' :: r) = none ∧ stripText? 0 ('\'' :: r) = none := by
  constructor <;> simp only [stripText?]

end Gabbro.Core.Ref
