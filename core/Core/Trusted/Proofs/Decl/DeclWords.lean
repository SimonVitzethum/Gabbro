module

public import Core.Trusted.Proofs.Decl.LiteralWords

@[expose] public section

namespace Gabbro.Core.Ref

/-- The literal words of the declaration printer (head words, `declare`, atom kinds, `or`) are
    words. -/

theorem wordOk_consttime_word : WordOk "consttime".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_budget_word : WordOk "budget".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_memlimit_word : WordOk "memlimit".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_holdlimit_word : WordOk "holdlimit".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_outside_word : WordOk "outside".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_domain_word : WordOk "domain".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_row_word : WordOk "row".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_recover_word : WordOk "recover".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_release_word : WordOk "release".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_level_word : WordOk "level".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_reveal_word : WordOk "reveal".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_deterministic_word : WordOk "deterministic".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_openfrequency_word : WordOk "openfrequency".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_opentiming_word : WordOk "opentiming".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_random_word : WordOk "random".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_ends_word : WordOk "ends".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_terminates_word : WordOk "terminates".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
theorem wordOk_endless_word : WordOk "endless".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)
theorem wordOk_items_word : WordOk "items".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_expected_word : WordOk "expected".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_privacy_word : WordOk "privacy".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_channel_word : WordOk "channel".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_guess_word : WordOk "guess".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_protocol_word : WordOk "protocol".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_device_word : WordOk "device".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_devicebase_word : WordOk "devicebase".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_session_word : WordOk "session".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_sends_word : WordOk "sends".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_asks_word : WordOk "asks".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_faults_word : WordOk "faults".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_os_word : WordOk "os".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_label_word : WordOk "label".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_durable_word : WordOk "durable".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_switch_word : WordOk "switch".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_entry_word : WordOk "entry".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_isolated_word : WordOk "isolated".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_declare_word : WordOk "declare".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_ne_word : WordOk "ne".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_le_word : WordOk "le".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_or_word : WordOk "or".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)


end Gabbro.Core.Ref
