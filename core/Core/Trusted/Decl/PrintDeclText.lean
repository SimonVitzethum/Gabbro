module

public import Core.Trusted.Decl.PrintDecl
public import Core.Trusted.Decl.DeclRoundTrip
public import Core.Trusted.Proofs.Decl.PrintDeclTheorems
public import Core.Trusted.Proofs.Decl.DeviceNamesTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  Word correctness and text reading of printed declarations: every word of a printed
  declaration is a word, its printed line begins a header, and `declsOf` reads a printed
  declaration text back to its declarations.
-/

/-- Every word of a printed declaration is a word. -/
theorem wordOk_declWordsOf (d : DeclLine) {w : List Char} (hw : w ∈ declWordsOf d) :
    WordOk w := by
  cases d with
  | constTime n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_consttime_word
    · exact wordOk_numWord _
  | budget d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_budget_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | memLimit d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_memlimit_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | holdLimit l n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_holdlimit_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | outside c k =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_outside_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | domain c d =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_domain_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | row i =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_row_word
    · exact wordOk_numWord _
  | release c ch =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_release_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | level d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_level_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | terminates c =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_terminates_word
    · exact wordOk_numWord _
  | expected c b =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_expected_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | share d n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_share_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | os n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_os_word
    · exact wordOk_numWord _
  | label q n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_label_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | durable b n =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_durable_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | switch d e =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_switch_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | entry c line =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact wordOk_entry_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | deviceBase b =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl
    · exact wordOk_devicebase_word
    · exact wordOk_numWord _
  | deterministic  =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    · exact wordOk_deterministic_word
  | recover atoms =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|hw
    · exact wordOk_recover_word
    · exact wordOk_printAtoms hw
  | random q ws =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_random_word
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | ends c n p r =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact wordOk_ends_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | privacy q p r =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact wordOk_privacy_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | guess q p r k =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact wordOk_guess_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
  | protocol ch ts =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_protocol_word
    · exact wordOk_numWord _
    · exact wordOk_flatten3Word hw
  | device d c ps =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|hw
    · exact wordOk_device_word
    · exact wordOk_nameOfDevice _
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | session ch q side ts =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|hw
    · exact wordOk_session_word
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_numWord _
    · exact wordOk_flatten4Word hw
  | sends c chs =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_sends_word
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | asks c qs =>
    simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl|rfl|hw
    · exact wordOk_asks_word
    · exact wordOk_numWord _
    · exact wordOk_map_numWord hw
  | faults k point =>
    cases point with
    | none =>
      simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact wordOk_faults_word
      · exact wordOk_numWord _
    | some p =>
      simp only [declWordsOf, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact wordOk_faults_word
      · exact wordOk_numWord _
      · exact wordOk_numWord _

/-- Every word of a printed declaration line, `declare` included, is a word. -/
theorem wordOk_printDeclWords (d : DeclLine) {w : List Char} (hw : w ∈ printDeclWords d) :
    WordOk w := by
  simp only [printDeclWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | hw
  · exact wordOk_declare_word
  · exact wordOk_declWordsOf d hw


end Gabbro.Core.Ref
