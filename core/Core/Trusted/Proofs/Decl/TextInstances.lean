module

public import Core.Trusted.Proofs.Decl.LiteralWords
public import Core.Trusted.Proofs.Decl.PrintTextTheorems

@[expose] public section

namespace Gabbro.Core.Ref

/-
  Text-printable instances: every form has one with numeral operands throughout, so the
  premises of `parseLine_printStmt` hold jointly for each constructor.
-/

theorem stmtTextPrintable_const : StmtTextOk (.const (.num 0) 0) := by
  refine ⟨stmtPrintable_const, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_const_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_arith : StmtTextOk (.arith .add (.num 0) (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_arith, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact wordOk_arith_word
  · exact wordOk_add_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_jump : StmtTextOk (.jump 0) := by
  refine ⟨stmtPrintable_jump, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_jump_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_branch : StmtTextOk (.branch (.num 0) 0) := by
  refine ⟨stmtPrintable_branch, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_branch_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_alloc : StmtTextOk (.alloc (.num 0) (.num 0) 0 0 0 false) := by
  refine ⟨stmtPrintable_alloc, ?_⟩
  intro w hw
  simp only [printStmt, execSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_alloc_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_allocS : StmtTextOk (.allocS (.num 0) (.num 0) (.num 0) 0 0 0 false) := by
  refine ⟨stmtPrintable_allocS, ?_⟩
  intro w hw
  simp only [printStmt, execSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_allocS_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_free : StmtTextOk (.free (.num 0)) := by
  refine ⟨stmtPrintable_free, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_free_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_load : StmtTextOk (.load (.num 0) (.num 0) (.num 0) .na 0 0) := by
  refine ⟨stmtPrintable_load, ?_⟩
  intro w hw
  simp only [printStmt, partSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_load_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_na_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_store : StmtTextOk (.store (.num 0) (.num 0) (.num 0) .na 0 0 (some (.num 0))) := by
  refine ⟨stmtPrintable_store, ?_⟩
  intro w hw
  simp only [printStmt, storeSuffix, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_store_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_na_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_swap : StmtTextOk (.rmw .swap (.num 0) (.num 0) (.num 0) (.num 0) .na 0 0) := by
  refine ⟨stmtPrintable_swap, ?_⟩
  intro w hw
  simp only [printStmt, rmwWords, List.cons_append, List.nil_append, partSuffix, List.mem_cons, List.not_mem_nil,
    or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_swap_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_na_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_fence : StmtTextOk (.fence .na) := by
  refine ⟨stmtPrintable_fence, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_fence_word
  · exact wordOk_na_word

theorem stmtTextPrintable_send : StmtTextOk (.send (.num 0) (.num 0) 0 0 false (some (.num 0))) := by
  refine ⟨stmtPrintable_send, ?_⟩
  intro w hw
  simp only [printStmt, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_send_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_ask : StmtTextOk (.ask (.num 0)) := by
  refine ⟨stmtPrintable_ask, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_ask_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_take : StmtTextOk (.take (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_take, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_take_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_grant : StmtTextOk (.grant (.num 0) (.num 0) (some (.num 0))) := by
  refine ⟨stmtPrintable_grant, ?_⟩
  intro w hw
  simp only [printStmt, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact wordOk_grant_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_pick : StmtTextOk (.pick (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_pick, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_pick_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_quarantine : StmtTextOk (.quarantine (.num 0)) := by
  refine ⟨stmtPrintable_quarantine, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_quarantine_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_revoke : StmtTextOk (.revoke (.num 0)) := by
  refine ⟨stmtPrintable_revoke, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_revoke_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_erase : StmtTextOk (.erase (.num 0)) := by
  refine ⟨stmtPrintable_erase, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_erase_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_persist : StmtTextOk (.persist (.num 0)) := by
  refine ⟨stmtPrintable_persist, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_persist_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_protect : StmtTextOk (.protect (.num 0)) := by
  refine ⟨stmtPrintable_protect, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_protect_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_spawn : StmtTextOk (.spawn (.num 0) (.num 0) 0) := by
  refine ⟨stmtPrintable_spawn, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact wordOk_spawn_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_join : StmtTextOk (.join (.num 0)) := by
  refine ⟨stmtPrintable_join, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_join_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_stop : StmtTextOk (.stop) := by
  refine ⟨stmtPrintable_stop, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl
  · exact wordOk_stop_word

theorem stmtTextPrintable_switchDomain : StmtTextOk (.switchDomain 0) := by
  refine ⟨stmtPrintable_switchDomain, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_switchDomain_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_clock : StmtTextOk (.clock (.num 0)) := by
  refine ⟨stmtPrintable_clock, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_clock_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_crypto : StmtTextOk (.crypto (.num 0) (some (.num 0)) 0 (some (.num 0))) := by
  refine ⟨stmtPrintable_crypto, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact wordOk_crypto_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_wrap : StmtTextOk (.wrap (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_wrap, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_wrap_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_lock : StmtTextOk (.lock 0 0) := by
  refine ⟨stmtPrintable_lock, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_lock_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_unlock : StmtTextOk (.unlock 0) := by
  refine ⟨stmtPrintable_unlock, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_unlock_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_ctEq : StmtTextOk (.ctEq (.num 0) (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_ctEq, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact wordOk_ctEq_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_mark : StmtTextOk (.mark 0) := by
  refine ⟨stmtPrintable_mark, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_mark_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_require : StmtTextOk (.require 0) := by
  refine ⟨stmtPrintable_require, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_require_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_assert : StmtTextOk (.assert (.num 0)) := by
  refine ⟨stmtPrintable_assert, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_assert_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_msgPayload : StmtTextOk (.msgPayload (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_msgPayload, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_msgPayload_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_msgPresent : StmtTextOk (.msgPresent (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_msgPresent, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_msgPresent_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_share : StmtTextOk (.share (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_share, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact wordOk_share_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_hash : StmtTextOk (.hash (.num 0) (.num 0) (.num 0)) := by
  refine ⟨stmtPrintable_hash, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact wordOk_hash_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_mac : StmtTextOk (.mac (.num 0) (.num 0) (.num 0) 0) := by
  refine ⟨stmtPrintable_mac, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact wordOk_mac_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

theorem stmtTextPrintable_flushTiming : StmtTextOk (.flushTiming) := by
  refine ⟨stmtPrintable_flushTiming, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl
  · exact wordOk_flushTiming_word

theorem stmtTextPrintable_preempt : StmtTextOk (.preempt (.num 0)) := by
  refine ⟨stmtPrintable_preempt, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl
  · exact wordOk_preempt_word
  · exact wordOk_numWord 0

theorem stmtTextPrintable_allocP : StmtTextOk (.allocP (.num 0) (.num 0) (.num 0) 0 0) := by
  refine ⟨stmtPrintable_allocP, ?_⟩
  intro w hw
  simp only [printStmt, deviceSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
  · exact wordOk_allocP_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

end Gabbro.Core.Ref
