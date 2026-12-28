module

public import Core.Trusted.Platform.S.System

/-!
  A look for an answer (`SysIO.looks`, `SStep.miss`): it may find none at every look, it may find any answer at any later
  one, and one that finds none is no input and no exchange.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- A host that never answers: at every look a thread may find no answer, and it goes on. -/
theorem look_may_miss {c : OsContract} {os : Os} (h : OsOk c os) {code : Nat → Option SInstr} {hw : SHw} {s : SState}
    {k : Nat} {t : Thread} (ht : s.threads k = some t) (hd : t.done = false) (hc : code t.rip = some .syscall)
    (hl : c.io.looks (t.reg .rax) t.args = true) (hs : k ∉ s.stopping.map Prod.fst) :
    ∃ s' t', SStep code os hw s (.miss k) s' ∧ s'.threads k = some t' ∧ t'.rip = t.rip + 1 ∧ t'.reg .rdx = 0 ∧
      t'.done = false ∧ s'.mem = s.mem ∧ s'.hist = s.hist := by
  refine ⟨_, _, SStep.miss ht hd hc (((h.looksAgree _ _).1).trans hl) hs, if_pos rfl, rfl, ?_, hd, rfl, rfl⟩
  exact Nat.zero_mod _

/-- A host that answers late: whatever happened before (`hist`), a look may find any answer. -/
theorem look_finds_any {c : OsContract} {os : Os} (h : OsOk c os) {n : Nat} {args : List Nat}
    (hl : c.io.looks n args = true) (hr : c.io.reads n args = none) (hist : HostHist) (view : Bytes)
    (mapped : List (Nat × Nat)) {r : Nat} (hw : r < 2 ^ 64) : os.answer hist n args view mapped r [] := by
  obtain ⟨r0, ps0, h0⟩ := h.total hist n args view mapped
  exact h.inputsFree hist n args view view mapped r0 r ps0 [] ((h.looksAgree n args).2 hl).1 h0
    (fun a len e => by rw [hr] at e; cases e) hw (fun p hp => absurd hp List.not_mem_nil) (Or.inr rfl)

/-- A thread that looks is never held up: a look does not block. -/
theorem look_never_blocks {c : OsContract} {os : Os} (h : OsOk c os) {n : Nat} {args : List Nat}
    (hl : c.io.looks n args = true) : os.blocks n args = false :=
  (h.blocksAgree n args).trans ((h.looksAgree n args).2 hl).2

/-- A look that finds none brings no input. -/
theorem miss_no_input {tr : STrace} {img : SImage} {i k k' q l r : Nat} {s : SState}
    (h : tr[i]? = some (s, .miss k)) : ¬ tr.input img i k' q l r := by
  rintro (⟨s', n, args, r', ps, h1, -⟩ | ⟨s', t, h1, -⟩) <;> rw [h] at h1 <;> cases h1

/-- Two functions that agree below `n` map the range alike. -/
theorem filterMap_range_congr {β : Type} {f g : Nat → Option β} : ∀ n, (∀ i, i < n → f i = g i) →
    (List.range n).filterMap f = (List.range n).filterMap g
  | 0, _ => rfl
  | n + 1, h => by
    rw [List.range_succ, List.filterMap_append, List.filterMap_append,
      filterMap_range_congr n fun i hi => h i (Nat.lt_succ_of_lt hi)]
    simp only [List.filterMap_cons, List.filterMap_nil, h n (Nat.lt_succ_self n)]

/-- A step that is no call, no crash and no trap exchanges nothing: neither a look that finds no answer nor a step in
    which the outside does nothing. -/
theorem exchangesAll_snoc {img : SImage} (tr : STrace) {s : SState} {e : SEv}
    (h : (∃ k, e = .miss k) ∨ (∃ k, e = .wait k) ∨ ∃ a b c d w, e = .giveWin a b c d w) :
    exchangesAll img (tr ++ [(s, e)]) = exchangesAll img tr := by
  unfold exchangesAll
  rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
  refine (congrArg₂ (· ++ ·) (filterMap_range_congr _ fun i hi => ?_) (show _ = [] from ?_)).trans (List.append_nil _)
  · rw [List.getElem?_append_left hi]
  · rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, c, d, w, rfl⟩ <;>
      simp only [List.filterMap_cons, List.filterMap_nil, List.getElem?_concat_length]

/-- The system calls the host sees: the number, what it reads in the registers, and when. -/
def SObs.isCall : SObs → Bool
  | .call .. => true
  | _ => false

/-- That an answer comes is public, and no more than that is: a run in which every answer above `ℓ` is zero makes the
    same system calls at the same times, with the same waits, looks and misses. So whether and when a program answers or
    asks, on a channel of any level, tells nothing of what a secret answer said. The host goes on from what it told. -/
theorem arrival_tells_no_secret {img : SImage} {os : Os} {hw : SHw} {ℓ : Nat} (h : Secure img os hw ℓ true) {tr : STrace}
    (hr : Runs img os hw tr) : ∃ tr',
      Runs img (holding img os ℓ (tr.getLast?.elim [] (·.1.hist))) { hw with freeTold := img.reveals } tr' ∧
      (∀ p ∈ inputs img false ℓ tr', p.2.1 = 0) ∧
      (observe img hw ℓ tr').filter SObs.isCall = (observe img hw ℓ tr).filter SObs.isCall ∧
      tr'.map (fun p => p.2.thread) = tr.map (fun p => p.2.thread) ∧ envIn img true ℓ tr' = envIn img true ℓ tr := by
  obtain ⟨tr', h1, -, -, h2, -, -, h3, h4, h5⟩ := h tr hr
  rw [if_pos rfl] at h3 h5
  exact ⟨tr', h1, fun p hp => (h2 p hp).1, congrArg (List.filter SObs.isCall) h5, h4 rfl, h3⟩

/-- A signal that ends the wait for a secret answer is no secret answer: no list of answers above `ℓ` holds it. -/
theorem interrupted_wait_known {img : SImage} {ℓ : Nat} {s : SState} {k : Nat} :
    inputs img false ℓ [(s, SEv.intr k)] = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun i hi => ?_
  have h0 : i = 0 := Nat.lt_one_iff.mp (List.mem_range.mp hi)
  subst h0
  show (match s.threads k with
    | some t => match img.io.input (t.reg .rax) t.args with
      | some q => if false = true then some (q, wordMod - 4, []) else none
      | none => none
    | none => none) = none
  cases s.threads k with
  | none => rfl
  | some t =>
    show (match img.io.input (t.reg .rax) t.args with
      | some q => if false = true then some (q, wordMod - 4, []) else none
      | none => none) = none
    cases img.io.input (t.reg .rax) t.args <;> rfl

end Gabbro.Core.S
