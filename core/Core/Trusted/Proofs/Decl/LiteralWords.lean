module

public import Core.Trusted.Decl.PrintText
public import Core.Trusted.Proofs.Decl.PrintTextTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every literal word the printer emits (head words, order and arithmetic words, `none`, `x`) is
    a word: nonempty, with alphanumeric characters only. -/

theorem wordOk_const_word : WordOk "const".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_arith_word : WordOk "arith".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_jump_word : WordOk "jump".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_branch_word : WordOk "branch".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_alloc_word : WordOk "alloc".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_allocS_word : WordOk "allocS".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_free_word : WordOk "free".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_load_word : WordOk "load".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_store_word : WordOk "store".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_swap_word : WordOk "swap".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_fence_word : WordOk "fence".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_send_word : WordOk "send".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_ask_word : WordOk "ask".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_take_word : WordOk "take".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_grant_word : WordOk "grant".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_pick_word : WordOk "pick".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_quarantine_word : WordOk "quarantine".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_revoke_word : WordOk "revoke".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_erase_word : WordOk "erase".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_persist_word : WordOk "persist".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_protect_word : WordOk "protect".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_spawn_word : WordOk "spawn".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_join_word : WordOk "join".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_stop_word : WordOk "stop".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_switchDomain_word : WordOk "switchDomain".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_clock_word : WordOk "clock".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_crypto_word : WordOk "crypto".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_wrap_word : WordOk "wrap".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_lock_word : WordOk "lock".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_unlock_word : WordOk "unlock".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_ctEq_word : WordOk "ctEq".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_mark_word : WordOk "mark".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_require_word : WordOk "require".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_assert_word : WordOk "assert".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_msgPayload_word : WordOk "msgPayload".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_msgPresent_word : WordOk "msgPresent".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_share_word : WordOk "share".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_hash_word : WordOk "hash".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_mac_word : WordOk "mac".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_flushTiming_word : WordOk "flushTiming".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_preempt_word : WordOk "preempt".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_allocP_word : WordOk "allocP".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_none_word : WordOk "none".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_x_word : WordOk "x".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl <;> rfl)

theorem wordOk_na_word : WordOk "na".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_rlx_word : WordOk "rlx".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_acq_word : WordOk "acq".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_rel_word : WordOk "rel".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_acqRel_word : WordOk "acqRel".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_sc_word : WordOk "sc".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_add_word : WordOk "add".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_sub_word : WordOk "sub".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_mul_word : WordOk "mul".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_div_word : WordOk "div".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_mod_word : WordOk "mod".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

theorem wordOk_eq_word : WordOk "eq".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_lt_word : WordOk "lt".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl <;> rfl)

theorem wordOk_land_word : WordOk "land".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;> rfl)

theorem wordOk_lor_word : WordOk "lor".toList :=
  wordOk_of_all_isAlphanum (by simp only [String.reduceToList]; exact List.cons_ne_nil _ _)
    (by
      intro c hc
      simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl|rfl|rfl <;> rfl)

end Gabbro.Core.Ref
