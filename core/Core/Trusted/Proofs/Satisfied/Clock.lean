module

public import Core.Trusted.Proofs.Satisfied.Hardware
public import Core.Trusted.Proofs.Platform.Drive

/-!
  The time a program reads on S: what the contract of the host promises (`OsOk.timeForward`) holds along every run,
  whichever threads read, and a host keeps it while a thread reads the clock twice and gets two different times.
-/

@[expose] public section

namespace Gabbro.Core.S

theorem readings_append (io : SysIO) (h : HostHist) (e : Nat × Nat × List Nat × Nat × List Pending) (c : Nat) :
    readings io (h ++ [e]) c = if e.2.1 = 2 ^ 64 then [] else if io.times e.2.1 = true ∧ e.2.2.1.getD 0 0 = c then
      readings io h c ++ [e.2.2.2.1] else readings io h c := by
  rw [readings, List.foldl_append]
  rfl

/-- A clock that goes on shows no less than it did. -/
theorem ClockGoes.le {n v r : Nat} {l : List Nat} (h : ClockGoes n l r) (hv : v ∈ l) (h64 : v < 2 ^ 64) : v ≤ r := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hv
  have h1 := h i v hi
  have h2 : v ≤ v + (l.length - i) / n := Nat.le_add_right _ _
  omega

theorem call_step {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {k n : Nat} {args : List Nat}
    {r : Nat} {ps : List Pending} (h : SStep code os hw s (.call k n args r ps) s') :
    s'.hist = s.hist ++ [(k, n, args, r, ps)] ∧ r < 2 ^ 64 ∧
      ∃ view : Bytes, os.answer s.hist n args view s.mapped r ps := by
  match h with
  | .call _ _ _ _ _ _ _ hlt _ ha _ _ => exact ⟨rfl, hlt, _, ha⟩

/-- What a step does to the history of the host: nothing, the mark of a new start, or the call it answers. -/
theorem hist_step {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {e : SEv}
    (hr : hw.noRestore = true) (h : SStep code os hw s e s') :
    s'.hist = s.hist ∨ (e = .crash ∨ e = .crashWarm) ∨
      ∃ k n args r ps, ∃ view : Bytes, e = .call k n args r ps ∧ s'.hist = s.hist ++ [(k, n, args, r, ps)] ∧
        r < 2 ^ 64 ∧ os.answer s.hist n args view s.mapped r ps := by
  cases h
  case call hlt _ ha _ _ => exact .inr (.inr ⟨_, _, _, _, _, _, rfl, rfl, hlt, ha⟩)
  case crash => exact .inr (.inl (.inl rfl))
  case crashWarm => exact .inr (.inl (.inr rfl))
  case restore h => rw [hr] at h; cases h
  all_goals exact .inl rfl

section Forward

variable {c : OsContract} {os : Os} {img : SImage} {hw : SHw}

/-- After a reading `v` of the clock `d`, every later reading of it in the same start is at least `v`. -/
theorem reads_after (ho : OsOk c os) (hc : c.clock = true) (hr : hw.noRestore = true) {v d : Nat} (hv : v < 2 ^ 64) :
    ∀ {tr : STrace} {s s' : SState}, SRun img os hw s tr s' → v ∈ readings c.io s.hist d →
      ∀ {j : Nat} {st : SState} {k n : Nat} {args : List Nat} {r : Nat} {ps : List Pending},
        tr[j]? = some (st, .call k n args r ps) → c.io.times n = true → args.getD 0 0 = d →
        (∀ m q, m < j → tr[m]? = some q → q.2 ≠ .crash ∧ q.2 ≠ .crashWarm ∧
          ∀ k' args' r' ps', q.2 ≠ .call k' (2 ^ 64) args' r' ps') → v ≤ r := by
  intro tr s s' h
  induction h with
  | nil => intro _ j _ _ _ _ _ _ hj; cases hj
  | @cons s s₁ s₂ e rest hstep _ ih =>
    intro hl j st k n args r ps hj hn hd hcr
    have hs := hist_step hr hstep
    match j with
    | 0 =>
      injection hj with hj
      injection hj with hj1 hj2
      subst hj1 hj2
      obtain ⟨-, -, view, ha⟩ := call_step hstep
      obtain ⟨_, -, h1⟩ := ho.timeForward hc
      exact (h1 _ _ _ _ _ _ _ hn ha).le (hd ▸ hl) hv
    | j + 1 =>
      refine ih ?_ hj hn hd fun m q hm hq => hcr (m + 1) q (Nat.succ_lt_succ hm) hq
      rcases hs with hs | hs | ⟨k', n', args', r', ps', view, he, hs, hlt, ha⟩
      · rw [hs]; exact hl
      · have h0 := hcr 0 _ (Nat.succ_pos j) rfl
        exact hs.elim (fun h => (h0.1 h).elim) fun h => (h0.2.1 h).elim
      · rw [hs, readings_append]
        split
        · next h1 =>
          have h1' : n' = 2 ^ 64 := h1
          subst h1'
          exact absurd he ((hcr 0 _ (Nat.succ_pos j) rfl).2.2 k' args' r' ps')
        · split
          · exact List.mem_append_left _ hl
          · exact hl

/-- **No clock goes back within a start, across threads too**: of two readings of the same clock, whichever threads
    make them, the later is not below the earlier. -/
theorem readings_forward (ho : OsOk c os) (hc : c.clock = true) (hr : hw.noRestore = true) :
    ∀ {tr : STrace} {s s' : SState}, SRun img os hw s tr s' →
      ∀ {i j : Nat} {st st' : SState} {k k' n n' : Nat} {args args' : List Nat} {r r' : Nat} {ps ps' : List Pending},
        i < j → tr[i]? = some (st, .call k n args r ps) → tr[j]? = some (st', .call k' n' args' r' ps') →
        c.io.times n = true → c.io.times n' = true → args.getD 0 0 = args'.getD 0 0 →
        (∀ m q, i ≤ m → m < j → tr[m]? = some q → q.2 ≠ .crash ∧ q.2 ≠ .crashWarm ∧
          ∀ k args r ps, q.2 ≠ .call k (2 ^ 64) args r ps) → r ≤ r' := by
  intro tr s s' h
  induction h with
  | nil => intro i _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi; cases hi
  | @cons s s₁ s₂ e rest hstep hrest ih =>
    intro i j st st' k k' n n' args args' r r' ps ps' hij hi hj hn hn' hd hcr
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    match i with
    | i + 1 =>
      exact ih (Nat.lt_of_succ_lt_succ hij) hi hj hn hn' hd fun m q h1 h2 hq =>
        hcr (m + 1) q (Nat.succ_le_succ h1) (Nat.succ_lt_succ h2) hq
    | 0 =>
      injection hi with hi
      injection hi with hi1 hi2
      subst hi1 hi2
      have h0 := hcr 0 _ le_rfl (Nat.succ_pos j) rfl
      have hs : s₁.hist = s.hist ++ [(k, n, args, r, ps)] ∧ r < 2 ^ 64 := by
        exact ⟨(call_step hstep).1, (call_step hstep).2.1⟩
      refine reads_after ho hc hr hs.2 hrest ?_ hj hn' hd.symm fun m q hm hq =>
        hcr (m + 1) q (Nat.zero_le _) (Nat.succ_lt_succ hm) hq
      rw [hs.1, readings_append, if_neg fun h => ?_, if_pos ⟨hn, rfl⟩]
      · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      have h' : n = 2 ^ 64 := h
      subst h'
      exact h0.2.2 k args r ps rfl

end Forward

/-! ### A run that reads the clock twice -/

/-- The contract with a blind output path, as a text that selects row 28 has it. -/
def clockContract : OsContract := { blindContract with
  persistent := fun _ => false, freshRandom := false, fairSched := false, zeroesMaps := true, signals := false,
  clock := true, loaded := [] }

/-- One thread that reads the common clock twice. -/
def clockCode : List SInstr := [.movRI .rdi 0, .movRI .rax 12, .syscall, .movRI .rax 12, .syscall]

def clockActs (r r' : Nat) : List LoneAct :=
  [.run (.movRI .rdi 0), .run (.movRI .rax 12), .answer r, .run (.movRI .rax 12), .answer r']

/-- **The promise can be kept**: a host that keeps the contract, and a run in which a thread reads the clock twice, with
    any two times that do not go back. -/
theorem timeForward_erfuellbar {r r' : Nat} (h : r ≤ r') (hr' : r' < 2 ^ 64) (hw : SHw) :
    ∃ (os : Os) (tr : STrace) (s : SState) (st st' : SState) (args args' : List Nat), clockContract.clock = true ∧
      OsOk clockContract os ∧
      (∀ D, SRun ⟨fun a => clockCode[a]?, fun _ => none, D, clockContract.io, [], true, true⟩ os hw (.start os) tr s) ∧
      clockContract.io.times 12 = true ∧ args.getD 0 0 = 0 ∧ args'.getD 0 0 = 0 ∧
      tr[2]? = some (st, .call 0 12 args r []) ∧ tr[4]? = some (st', .call 0 12 args' r' []) := by
  have hr : r < 2 ^ 64 := Nat.lt_of_le_of_lt h hr'
  have hgo : (⟨Thread.start (blindOs clockContract).startRegs (blindOs clockContract).startFlags, [], []⟩ : Lone).Goes
      (fun a => clockCode[a]?) (blindOs clockContract) hw (clockActs r r') := by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, rfl, hr, nofun, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => (nomatch h), hr⟩, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, rfl, hr', nofun, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hr'⟩, rfl, trivial⟩
    intro i v hi
    match i with
    | 0 =>
      injection hi with hi
      subst hi
      exact (Nat.min_le_left (r + 1 / 2) (2 ^ 64 - 1)).trans h
    | i + 1 => exact nomatch hi
  exact ⟨blindOs clockContract, _, _, _, _, _, _, rfl, osOk_blindOs _ _ _ _ _ _ _,
    fun D => Lone.run (img := ⟨fun a => clockCode[a]?, fun _ => none, D, clockContract.io, [], true, true⟩) hgo,
    rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.S
