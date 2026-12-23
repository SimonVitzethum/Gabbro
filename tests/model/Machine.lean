import Core.Trusted.Platform.S.Machine

/-
  Machine S as a program: one instruction, the steps of the environment and the interleavings of a small
  program, each proved to be steps of S (`SStep`). Whatever these functions compute the model allows, so a test
  that compares hardware with them never reports an agreement that the model does not have; what they miss shows
  as an alarm, never as silence.
-/

namespace Gabbro.Tests
open Gabbro.Core.S

/-- Hardware that selects no row: the environment may do all that S knows. -/
def hwOpen : SHw :=
  { shwZero with crashes := true, faults := true, cpuFaults := true, noUndeclaredAccess := false,
                 residentPrivate := false, noPhysicalObservation := false, noRestore := false }

/-- One instruction, with the free register and flag values the processor chose. -/
def execF (hw : SHw) (start : Nat) (m : Bytes) (t : Thread) (u : Nat × Nat × Flags) :
    SInstr → Option (Thread × Bytes)
  | .movRI d imm => some ((t.set d imm).next, m)
  | .movRR d s => some ((t.set d (t.reg s)).next, m)
  | .load d o => some ((t.set d (read64 (t.view m) (t.addr o))).next, m)
  | .store o s => some ({ t.next with buf := t.buf ++ [⟨t.addr o, bytesOf (t.reg s)⟩] }, m)
  | .alu o d s => some ({ (t.set d (o.eval (t.reg d) (t.reg s))).next with
      flags := aluFlags u.2.2 o (t.reg d) (t.reg s) }, m)
  | .div s => if t.reg s ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg s < wordMod then
      some ({ ((t.set .rax ((t.reg .rdx * wordMod + t.reg .rax) / t.reg s)).set .rdx
        ((t.reg .rdx * wordMod + t.reg .rax) % t.reg s)).next with flags := u.2.2 }, m) else none
  | .cmp a b => some ({ t.next with flags := cmpFlags (t.reg a) (t.reg b) }, m)
  | .jmp k => some ({ t with rip := k }, m)
  | .jcc cc k => if cc.holds t.flags = true then some ({ t with rip := k }, m) else some (t.next, m)
  | .xchg o r => if t.buf = [] then
      some ((t.set r (read64 m (t.addr o))).next, write64 m (t.addr o) (t.reg r)) else none
  | .cmpxchg o r => if t.buf = [] then
      if word (read64 m (t.addr o)) = word (t.reg .rax) then
        some ({ t.next with flags := cmpFlags (t.reg .rax) (read64 m (t.addr o)) },
          write64 m (t.addr o) (t.reg r))
      else some ({ (t.set .rax (read64 m (t.addr o))).next with
        flags := cmpFlags (t.reg .rax) (read64 m (t.addr o)) }, m) else none
  | .mfence => if t.buf = [] then some (t.next, m) else none
  | .hash d a b => some (t.afterRow u d (hw.hash (t.reg a) (t.reg b)), m)
  | .setcc d cc =>
      some ((t.set d (word (t.reg d / 256 * 256 + if cc.holds t.flags then 1 else 0))).next, m)
  | .mac d k a => some (t.afterRow u d (hw.mac (hw.keyOf (t.reg k) start) (t.reg a)), m)
  | .lfence => some (t.next, m)
  | .syscall | .clflush _ => none

instance : DecidableEq Pending := fun ⟨a, b⟩ ⟨c, d⟩ =>
  if h : a = c ∧ b = d then .isTrue (by rw [h.1, h.2]) else
    .isFalse fun e => h ⟨congrArg Pending.addr e, congrArg Pending.bytes e⟩

theorem execF_sound {hw : SHw} {start : Nat} {m m' : Bytes} {t t' : Thread} {u : Nat × Nat × Flags}
    {i : SInstr} (h : execF hw start m t u i = some (t', m')) : Exec hw start m t i t' m' := by
  cases i with
  | movRI d imm => cases h; exact .movRI d imm
  | movRR d s => cases h; exact .movRR d s
  | load d o => cases h; exact .load d o
  | store o s => cases h; exact .store o s
  | alu o d s => cases h; exact .alu o d s u.2.2
  | div s =>
    simp only [execF] at h; split at h
    · rename_i c; cases h; exact .div s u.2.2 c.1 c.2
    · cases h
  | cmp a b => cases h; exact .cmp a b
  | jmp k => cases h; exact .jmp k
  | jcc cc k =>
    simp only [execF] at h; split at h
    · rename_i c; cases h; exact .jccTaken cc k c
    · rename_i c; cases h; exact .jccNext cc k (Bool.eq_false_iff.mpr c)
  | xchg o r =>
    simp only [execF] at h; split at h
    · rename_i c; cases h; exact .xchg o r c
    · cases h
  | cmpxchg o r =>
    simp only [execF] at h; split at h
    · rename_i c; split at h
      · rename_i e; cases h; exact .cmpxchgEq o r c e
      · rename_i e; cases h; exact .cmpxchgNe o r c e
    · cases h
  | mfence =>
    simp only [execF] at h; split at h
    · rename_i c; cases h; exact .mfence c
    · cases h
  | hash d a b => cases h; exact .hash d a b u
  | setcc d cc => cases h; exact .setcc d cc _ (by split <;> decide) fun _ => rfl
  | mac d k a => cases h; exact .mac d k a u
  | lfence => cases h; exact .lfence
  | syscall => cases h
  | clflush o => cases h

/-- Thread `k` executes the instruction it stands at. -/
def stepExec (code : Nat → Option SInstr) (hw : SHw) (s : SState) (k : Nat) (u : Nat × Nat × Flags) :
    Option SState :=
  match s.threads k with
  | none => none
  | some t => match code t.rip with
    | none => none
    | some i => match execF hw s.starts s.mem t u i with
      | none => none
      | some (t', m') =>
        if t.done = false ∧ t.blocked = false ∧ i.encodable = true ∧ hw.bufLimit = none ∧ s.flushing = [] ∧
            s.stopping = [] ∧ hw.splitDetect = false then
          some ⟨fun j => if j = k then some t' else s.threads j, m', s.durable,
            (match i with
            | .xchg o _ | .cmpxchg o _ =>
              (wordsOf (t.addr o) 8).map (fun w => (some k, w, read64 s.mem w, [])) ++ s.stale
            | .lfence => s.stale.map fun e => (e.1, e.2.1, e.2.2.1, k :: e.2.2.2)
            | _ => s.stale), s.starts,
            (match i with
            | .div r => ((t.reg .rdx * wordMod + t.reg .rax) / t.reg r,
                (t.reg .rdx * wordMod + t.reg .rax) % t.reg r)
            | _ => s.quot), s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
        else none

theorem stepExec_sound {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {k : Nat}
    {u : Nat × Nat × Flags} (h : stepExec code hw s k u = some s') :
    ∃ rip, SStep code os hw s (.exec k rip) s' := by
  unfold stepExec at h
  split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i i hi; split at h
      · cases h
      · rename_i t' m' he; split at h
        · rename_i c; obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
          cases h
          refine ⟨t.rip, .exec ht c1 c2 hi c3 (execF_sound he) ?_ ?_ ?_ ?_⟩
          · intro n hn; rw [c4] at hn; cases hn
          · intro _ a ha; rw [c5] at ha; cases ha
          · intro _ _ _; exact .inl c7
          · intro ha; rw [c6] at ha; cases ha
        · cases h

/-- The oldest buffered store of thread `k` reaches memory. -/
def stepDrain (s : SState) (k : Nat) : Option SState :=
  match s.threads k with
  | none => none
  | some t => match t.buf with
    | [] => none
    | p :: rest => some
        ⟨fun j => if j = k then some { t with buf := rest } else s.threads j, p.apply s.mem, s.durable,
          staleOf k p s.mem ++ s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping,
          s.aliases⟩

theorem stepDrain_sound {code : Nat → Option SInstr} {os : Os} {hw : SHw} {s s' : SState} {k : Nat}
    (h : stepDrain s k = some s') : ∃ p, SStep code os hw s (.drain k p) s' := by
  unfold stepDrain at h
  split at h
  · cases h
  · rename_i t ht; split at h
    · cases h
    · rename_i p rest hb; cases h; exact ⟨p, .drain ht hb⟩

/-- The states reached from `s` by steps of the threads and their store buffers alone. -/
inductive Reach (code : Nat → Option SInstr) (os : Os) (hw : SHw) (s : SState) : SState → Prop where
  | refl : Reach code os hw s s
  | step {a b : SState} {e : SEv} : Reach code os hw s a → SStep code os hw a e b → Reach code os hw s b

/-- The free values of an instruction where the litmus programs leave them open. -/
def noFree : Nat × Nat × Flags := (0, 0, ⟨false, false, false, false, false, false⟩)

/-- The next states of the first `n` threads. -/
def succs (code : Nat → Option SInstr) (hw : SHw) (n : Nat) (s : SState) : List SState :=
  (List.range n).filterMap (fun k => stepExec code hw s k noFree) ++ (List.range n).filterMap (stepDrain s)

theorem succs_reach {code : Nat → Option SInstr} {os : Os} {hw : SHw} {n : Nat} {s₀ s s' : SState}
    (hr : Reach code os hw s₀ s) (h : s' ∈ succs code hw n s) : Reach code os hw s₀ s' := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp h
    obtain ⟨_, he⟩ := stepExec_sound (os := os) hk
    exact .step hr he
  · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp h
    obtain ⟨_, he⟩ := stepDrain_sound (code := code) (os := os) (hw := hw) hk
    exact .step hr he

/-- The first state of each key. -/
def dedup {K : Type} [BEq K] (key : SState → K) (l : List SState) : List SState :=
  l.foldl (fun acc s => if acc.any fun a => key a == key s then acc else s :: acc) []

theorem mem_dedup {K : Type} [BEq K] {key : SState → K} {l : List SState} {s : SState}
    (h : s ∈ dedup key l) : s ∈ l := by
  suffices H : ∀ (l acc : List SState), s ∈ l.foldl
      (fun acc s => if acc.any fun a => key a == key s then acc else s :: acc) acc → s ∈ acc ∨ s ∈ l by
    rcases H l [] h with h | h
    · cases h
    · exact h
  intro l
  induction l with
  | nil => intro acc h; exact .inl h
  | cons x l ih =>
    intro acc h
    rcases ih _ h with h | h
    · dsimp only at h; split at h
      · exact .inl h
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (h ▸ List.mem_cons_self)
        · exact .inl h
    · exact .inr (List.mem_cons_of_mem _ h)

/-- The states `n` threads end in after at most `fuel` steps: those that have no next step. -/
def finals {K : Type} [BEq K] (key : SState → K) (code : Nat → Option SInstr) (hw : SHw) (n : Nat) :
    Nat → List SState → List SState
  | 0, _ => []
  | fuel + 1, front =>
    front.filter (fun s => (succs code hw n s).isEmpty) ++
      finals key code hw n fuel (dedup key (front.flatMap (succs code hw n)))

/-- Every outcome the search reports is one the model allows. -/
theorem finals_reach {K : Type} [BEq K] {key : SState → K} {code : Nat → Option SInstr} {os : Os} {hw : SHw}
    {n : Nat} {s₀ : SState} : ∀ (fuel : Nat) (front : List SState), (∀ s ∈ front, Reach code os hw s₀ s) →
      ∀ s ∈ finals key code hw n fuel front, Reach code os hw s₀ s
  | 0, _, _, _, h => by cases h
  | fuel + 1, front, hf, s, h => by
    rcases List.mem_append.mp h with h | h
    · exact hf s (List.mem_filter.mp h).1
    · refine finals_reach fuel _ (fun x hx => ?_) s h
      obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp (mem_dedup hx)
      exact succs_reach (hf a ha) hx

end Gabbro.Tests
