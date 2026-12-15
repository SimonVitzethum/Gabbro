module

public import Core.Trusted.Proofs.Decl.PrintTextTheorems

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The head words of printed forms differ from `declare`: the length argument for most, the
  head character for the four words of the same length as `declare`.
-/

/-- A word unequal to `declare` by its length does not compare equal to it. -/
theorem beq_declare_false_of_length_ne {w : List Char} (h : w.length ≠ 7) :
    (w == "declare".toList) = false := by
  cases hb : w == "declare".toList with
  | false => rfl
  | true =>
    have heq := beq_iff_eq.mp hb
    have hl := congrArg List.length heq
    change w.length = 7 at hl
    exact absurd hl h

/-- A word whose head is not `d` does not compare equal to `declare`. -/
theorem beq_declare_false_of_head_ne {w : List Char} (h : w.head? ≠ some 'd') :
    (w == "declare".toList) = false := by
  cases hb : w == "declare".toList with
  | false => rfl
  | true =>
    have heq := beq_iff_eq.mp hb
    have hh : w.head? = some 'd' := by
      rw [heq]
      simp only [String.reduceToList, List.head?_cons]
    exact absurd hh h

/-- The head word `const` differs from `declare`. -/
theorem beq_const_declare : ("const".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `arith` differs from `declare`. -/
theorem beq_arith_declare : ("arith".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `jump` differs from `declare`. -/
theorem beq_jump_declare : ("jump".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `branch` differs from `declare`. -/
theorem beq_branch_declare : ("branch".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `alloc` differs from `declare`. -/
theorem beq_alloc_declare : ("alloc".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `allocS` differs from `declare`. -/
theorem beq_allocS_declare : ("allocS".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `free` differs from `declare`. -/
theorem beq_free_declare : ("free".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `load` differs from `declare`. -/
theorem beq_load_declare : ("load".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `store` differs from `declare`. -/
theorem beq_store_declare : ("store".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `swap` differs from `declare`. -/
theorem beq_swap_declare : ("swap".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `fence` differs from `declare`. -/
theorem beq_fence_declare : ("fence".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `send` differs from `declare`. -/
theorem beq_send_declare : ("send".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `ask` differs from `declare`. -/
theorem beq_ask_declare : ("ask".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `take` differs from `declare`. -/
theorem beq_take_declare : ("take".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `grant` differs from `declare`. -/
theorem beq_grant_declare : ("grant".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `pick` differs from `declare`. -/
theorem beq_pick_declare : ("pick".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `quarantine` differs from `declare`. -/
theorem beq_quarantine_declare : ("quarantine".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `revoke` differs from `declare`. -/
theorem beq_revoke_declare : ("revoke".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `erase` differs from `declare`. -/
theorem beq_erase_declare : ("erase".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `persist` differs from `declare`. -/
theorem beq_persist_declare : ("persist".toList == "declare".toList) = false :=
  beq_declare_false_of_head_ne (by
    intro h
    simp only [String.reduceToList, List.head?_cons, Option.some.injEq] at h
    exact absurd h (char_ne_of_toNat_ne (by decide)))

/-- The head word `protect` differs from `declare`. -/
theorem beq_protect_declare : ("protect".toList == "declare".toList) = false :=
  beq_declare_false_of_head_ne (by
    intro h
    simp only [String.reduceToList, List.head?_cons, Option.some.injEq] at h
    exact absurd h (char_ne_of_toNat_ne (by decide)))

/-- The head word `spawn` differs from `declare`. -/
theorem beq_spawn_declare : ("spawn".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `join` differs from `declare`. -/
theorem beq_join_declare : ("join".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `stop` differs from `declare`. -/
theorem beq_stop_declare : ("stop".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `switchDomain` differs from `declare`. -/
theorem beq_switchDomain_declare : ("switchDomain".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `clock` differs from `declare`. -/
theorem beq_clock_declare : ("clock".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `crypto` differs from `declare`. -/
theorem beq_crypto_declare : ("crypto".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `wrap` differs from `declare`. -/
theorem beq_wrap_declare : ("wrap".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `lock` differs from `declare`. -/
theorem beq_lock_declare : ("lock".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `unlock` differs from `declare`. -/
theorem beq_unlock_declare : ("unlock".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `ctEq` differs from `declare`. -/
theorem beq_ctEq_declare : ("ctEq".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `mark` differs from `declare`. -/
theorem beq_mark_declare : ("mark".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `require` differs from `declare`. -/
theorem beq_require_declare : ("require".toList == "declare".toList) = false :=
  beq_declare_false_of_head_ne (by
    intro h
    simp only [String.reduceToList, List.head?_cons, Option.some.injEq] at h
    exact absurd h (char_ne_of_toNat_ne (by decide)))

/-- The head word `assert` differs from `declare`. -/
theorem beq_assert_declare : ("assert".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `msgPayload` differs from `declare`. -/
theorem beq_msgPayload_declare : ("msgPayload".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `msgPresent` differs from `declare`. -/
theorem beq_msgPresent_declare : ("msgPresent".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `share` differs from `declare`. -/
theorem beq_share_declare : ("share".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `hash` differs from `declare`. -/
theorem beq_hash_declare : ("hash".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `mac` differs from `declare`. -/
theorem beq_mac_declare : ("mac".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `flushTiming` differs from `declare`. -/
theorem beq_flushTiming_declare : ("flushTiming".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)

/-- The head word `preempt` differs from `declare`. -/
theorem beq_preempt_declare : ("preempt".toList == "declare".toList) = false :=
  beq_declare_false_of_head_ne (by
    intro h
    simp only [String.reduceToList, List.head?_cons, Option.some.injEq] at h
    exact absurd h (char_ne_of_toNat_ne (by decide)))

/-- The head word `allocP` differs from `declare`. -/
theorem beq_allocP_declare : ("allocP".toList == "declare".toList) = false :=
  beq_declare_false_of_length_ne (by simp only [String.reduceToList,
    List.length_cons, List.length_nil]; omega)
end Gabbro.Core.Goal.M1
