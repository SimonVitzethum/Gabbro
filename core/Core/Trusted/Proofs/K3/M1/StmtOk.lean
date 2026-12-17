module

public import Core.Trusted.Proofs.K3.Text
public import Core.Trusted.Proofs.Decl.PrintTextTheorems
public import Core.Trusted.Decl.PrintDecl

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  Printed forms with numeral operands are fit for printed lines, and their printed
  lines read back at their head word's site: the general constructor facts the
  eighteen programs of M1 instantiate.
-/

/-- The word of every arithmetic operation is a word. -/
theorem wordOk_wordOfArith (o : ArithOp) : WordOk (wordOfArith o) := by
  cases o <;> simp only [wordOfArith] <;> first
    | exact wordOk_add_word
    | exact wordOk_sub_word
    | exact wordOk_mul_word
    | exact wordOk_div_word
    | exact wordOk_mod_word
    | exact wordOk_eq_word
    | exact wordOk_lt_word
    | exact wordOk_land_word
    | exact wordOk_lor_word

/-- The word of every memory order is a word. -/
theorem wordOk_wordOfOrder (o : Order) : WordOk (wordOfOrder o) := by
  cases o <;> simp only [wordOfOrder] <;> first
    | exact wordOk_na_word
    | exact wordOk_rlx_word
    | exact wordOk_acq_word
    | exact wordOk_rel_word
    | exact wordOk_acqRel_word
    | exact wordOk_sc_word

/-- The word of a released flag is a word. -/
theorem wordOk_boolWord (b : Bool) : WordOk (boolWord b) := by
  cases b <;> exact wordOk_numWord _

/-- The form `.const (.num r) n` fits a printed line. -/
theorem stmtTextOk_const {r n : Nat} : StmtTextOk (.const (.num r) n) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_const_word
    · exact wordOk_numWord r
    · exact wordOk_numWord n

/-- The form `.arith o (.num r) (.num a) (.num b)` fits a printed line. -/
theorem stmtTextOk_arith {o : ArithOp} {r a b : Nat} : StmtTextOk (.arith o (.num r) (.num a) (.num b)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact wordOk_arith_word
    · exact wordOk_wordOfArith o
    · exact wordOk_numWord r
    · exact wordOk_numWord a
    · exact wordOk_numWord b

/-- The form `.jump t` fits a printed line. -/
theorem stmtTextOk_jump {t : Nat} : StmtTextOk (.jump t) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_jump_word
    · exact wordOk_numWord t

/-- The form `.branch (.num r) t` fits a printed line. -/
theorem stmtTextOk_branch {r t : Nat} : StmtTextOk (.branch (.num r) t) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_branch_word
    · exact wordOk_numWord r
    · exact wordOk_numWord t

/-- The form `.alloc (.num k) (.num size) label kind purpose false` fits a printed line. -/
theorem stmtTextOk_alloc {k size label kind purpose : Nat} :
    StmtTextOk (.alloc (.num k) (.num size) label kind purpose false) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, execSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_alloc_word
    · exact wordOk_numWord k
    · exact wordOk_numWord size
    · exact wordOk_numWord label
    · exact wordOk_numWord kind
    · exact wordOk_numWord purpose

/-- The form `.allocS (.num k) (.num st) (.num size) label kind purpose false` fits a
    printed line. -/
theorem stmtTextOk_allocS {k st size label kind purpose : Nat} :
    StmtTextOk (.allocS (.num k) (.num st) (.num size) label kind purpose false) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, execSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_allocS_word
    · exact wordOk_numWord k
    · exact wordOk_numWord st
    · exact wordOk_numWord size
    · exact wordOk_numWord label
    · exact wordOk_numWord kind
    · exact wordOk_numWord purpose

/-- The form `.load (.num r) (.num k) (.num off) o ty width` fits a printed line. -/
theorem stmtTextOk_load {r k off ty width : Nat} {o : Order} :
    StmtTextOk (.load (.num r) (.num k) (.num off) o ty width) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_load_word
    · exact wordOk_numWord r
    · exact wordOk_numWord k
    · exact wordOk_numWord off
    · exact wordOk_wordOfOrder o
    · exact wordOk_numWord ty
    · exact wordOk_numWord width

/-- The form `.store (.num k) (.num off) (.num v) o ty width none` fits a printed line. -/
theorem stmtTextOk_store {k off v ty width : Nat} {o : Order} :
    StmtTextOk (.store (.num k) (.num off) (.num v) o ty width none) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_store_word
    · exact wordOk_numWord k
    · exact wordOk_numWord off
    · exact wordOk_numWord v
    · exact wordOk_wordOfOrder o
    · exact wordOk_numWord ty
    · exact wordOk_numWord width

/-- The form `.swap (.num r) (.num k) (.num off) (.num v) o ty width` fits a printed line. -/
theorem stmtTextOk_swap {r k off v ty width : Nat} {o : Order} :
    StmtTextOk (.swap (.num r) (.num k) (.num off) (.num v) o ty width) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_swap_word
    · exact wordOk_numWord r
    · exact wordOk_numWord k
    · exact wordOk_numWord off
    · exact wordOk_numWord v
    · exact wordOk_wordOfOrder o
    · exact wordOk_numWord ty
    · exact wordOk_numWord width

/-- The form `.fence o` fits a printed line. -/
theorem stmtTextOk_fence {o : Order} : StmtTextOk (.fence o) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_fence_word
    · exact wordOk_wordOfOrder o

/-- The form `.send (.num a) (.num b) label channel rel none` fits a printed line. -/
theorem stmtTextOk_send_none {a b label channel : Nat} {rel : Bool} :
    StmtTextOk (.send (.num a) (.num b) label channel rel none) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_send_word
    · exact wordOk_numWord a
    · exact wordOk_numWord b
    · exact wordOk_numWord label
    · exact wordOk_numWord channel
    · exact wordOk_boolWord rel

/-- The form `.ask (.num q)` fits a printed line. -/
theorem stmtTextOk_ask {q : Nat} : StmtTextOk (.ask (.num q)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_ask_word
    · exact wordOk_numWord q

/-- The form `.take (.num m) (.num q)` fits a printed line. -/
theorem stmtTextOk_take {m q : Nat} : StmtTextOk (.take (.num m) (.num q)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_take_word
    · exact wordOk_numWord m
    · exact wordOk_numWord q

/-- The form `.grant (.num k) (.num dst) none` fits a printed line. -/
theorem stmtTextOk_grant_none {k dst : Nat} : StmtTextOk (.grant (.num k) (.num dst) none) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_grant_word
    · exact wordOk_numWord k
    · exact wordOk_numWord dst

/-- The form `.spawn (.num c) d` fits a printed line. -/
theorem stmtTextOk_spawn {c d : Nat} : StmtTextOk (.spawn (.num c) d) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_spawn_word
    · exact wordOk_numWord c
    · exact wordOk_numWord d

/-- The form `.join (.num c)` fits a printed line. -/
theorem stmtTextOk_join {c : Nat} : StmtTextOk (.join (.num c)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_join_word
    · exact wordOk_numWord c

/-- The form `.stop` fits a printed line. -/
theorem stmtTextOk_stop : StmtTextOk (.stop) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl
    · exact wordOk_stop_word

/-- The form `.switchDomain d` fits a printed line. -/
theorem stmtTextOk_switchDomain {d : Nat} : StmtTextOk (.switchDomain d) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_switchDomain_word
    · exact wordOk_numWord d

/-- The form `.lock l rank` fits a printed line. -/
theorem stmtTextOk_lock {l rank : Nat} : StmtTextOk (.lock l rank) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_lock_word
    · exact wordOk_numWord l
    · exact wordOk_numWord rank

/-- The form `.unlock l` fits a printed line. -/
theorem stmtTextOk_unlock {l : Nat} : StmtTextOk (.unlock l) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_unlock_word
    · exact wordOk_numWord l

/-- The form `.ctEq (.num r) (.num a) (.num b)` fits a printed line. -/
theorem stmtTextOk_ctEq {r a b : Nat} : StmtTextOk (.ctEq (.num r) (.num a) (.num b)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact wordOk_ctEq_word
    · exact wordOk_numWord r
    · exact wordOk_numWord a
    · exact wordOk_numWord b

/-- The form `.mark p` fits a printed line. -/
theorem stmtTextOk_mark {p : Nat} : StmtTextOk (.mark p) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_mark_word
    · exact wordOk_numWord p

/-- The form `.require p` fits a printed line. -/
theorem stmtTextOk_require {p : Nat} : StmtTextOk (.require p) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_require_word
    · exact wordOk_numWord p

/-- The form `.assert (.num r)` fits a printed line. -/
theorem stmtTextOk_assert {r : Nat} : StmtTextOk (.assert (.num r)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_assert_word
    · exact wordOk_numWord r

/-- The form `.msgPayload (.num r) (.num m)` fits a printed line. -/
theorem stmtTextOk_msgPayload {r m : Nat} : StmtTextOk (.msgPayload (.num r) (.num m)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_msgPayload_word
    · exact wordOk_numWord r
    · exact wordOk_numWord m

/-- The form `.share (.num k) (.num dst)` fits a printed line. -/
theorem stmtTextOk_share {k dst : Nat} : StmtTextOk (.share (.num k) (.num dst)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact wordOk_share_word
    · exact wordOk_numWord k
    · exact wordOk_numWord dst

/-- The form `.hash (.num r) (.num a) (.num b)` fits a printed line. -/
theorem stmtTextOk_hash {r a b : Nat} : StmtTextOk (.hash (.num r) (.num a) (.num b)) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact wordOk_hash_word
    · exact wordOk_numWord r
    · exact wordOk_numWord a
    · exact wordOk_numWord b

/-- The form `.mac (.num r) (.num key) (.num data) purpose` fits a printed line. -/
theorem stmtTextOk_mac {r key data purpose : Nat} : StmtTextOk (.mac (.num r) (.num key) (.num data) purpose) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact wordOk_mac_word
    · exact wordOk_numWord r
    · exact wordOk_numWord key
    · exact wordOk_numWord data
    · exact wordOk_numWord purpose

/-- The form `.free (.num k)` fits a printed line. -/
theorem stmtTextOk_free {k : Nat} : StmtTextOk (.free (.num k)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_free_word
    · exact wordOk_numWord k

/-- The form `.erase (.num k)` fits a printed line. -/
theorem stmtTextOk_erase {k : Nat} : StmtTextOk (.erase (.num k)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_erase_word
    · exact wordOk_numWord k

/-- The form `.persist (.num k)` fits a printed line. -/
theorem stmtTextOk_persist {k : Nat} : StmtTextOk (.persist (.num k)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_persist_word
    · exact wordOk_numWord k

/-- The form `.protect (.num k)` fits a printed line. -/
theorem stmtTextOk_protect {k : Nat} : StmtTextOk (.protect (.num k)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_protect_word
    · exact wordOk_numWord k

/-- The form `.revoke (.num k)` fits a printed line. -/
theorem stmtTextOk_revoke {k : Nat} : StmtTextOk (.revoke (.num k)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_revoke_word
    · exact wordOk_numWord k

/-- The form `.quarantine (.num k)` fits a printed line. -/
theorem stmtTextOk_quarantine {k : Nat} : StmtTextOk (.quarantine (.num k)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_quarantine_word
    · exact wordOk_numWord k

/-- The form `.preempt (.num r)` fits a printed line. -/
theorem stmtTextOk_preempt {r : Nat} : StmtTextOk (.preempt (.num r)) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_preempt_word
    · exact wordOk_numWord r

/-- The form `.send a b label channel released (some 0)` fits a printed line. -/
theorem stmtTextOk_send_some0 {a b label channel : Nat} {rel : Bool} :
    StmtTextOk (.send (.num a) (.num b) label channel rel (some (.num 0))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨True.intro, True.intro, True.intro, ?_⟩
    intro heq
    have h0 : numWord 0 = ['0'] := by simp only [numWord]
    change numWord 0 = "none".toList at heq
    rw [h0] at heq
    have hl := congrArg List.length heq
    change (1 : Nat) = 4 at hl
    omega
  · intro w hw
    simp only [printStmt, printOperand, optSuffix, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_send_word
    · exact wordOk_numWord a
    · exact wordOk_numWord b
    · exact wordOk_numWord label
    · exact wordOk_numWord channel
    · exact wordOk_boolWord rel
    · exact wordOk_numWord 0

theorem stmtTextOk_allocP {k st pages label purpose : Nat} :
    StmtTextOk (.allocP (.num k) (.num st) (.num pages) label purpose) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_allocP_word
    · exact wordOk_numWord k
    · exact wordOk_numWord st
    · exact wordOk_numWord pages
    · exact wordOk_numWord label
    · exact wordOk_numWord purpose

/-- The form `.allocS (.num k) (.num st) (.num size) label kind purpose false` fits a
    printed line. -/
theorem stmtTextOk_allocS {k st size label kind purpose : Nat} :
    StmtTextOk (.allocS (.num k) (.num st) (.num size) label kind purpose false) := by
  refine ⟨?_, ?_⟩
  · exact ⟨True.intro, True.intro, True.intro⟩
  · intro w hw
    simp only [printStmt, printOperand, execSuffix, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact wordOk_allocS_word
    · exact wordOk_numWord k
    · exact wordOk_numWord st
    · exact wordOk_numWord size
    · exact wordOk_numWord label
    · exact wordOk_numWord kind
    · exact wordOk_numWord purpose

end Gabbro.Core.Goal.M1
