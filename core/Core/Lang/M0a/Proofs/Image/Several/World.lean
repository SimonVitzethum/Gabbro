module

public import Core.Lang.M0a.Proofs.Image.Several.Legs
public import Core.Lang.M0a.Proofs.Image.Several.Buffered
public import Core.Lang.M0a.Proofs.Image.Sim.Word
public import Core.Lang.M0a.Proofs.Image.Run.Thread

/-
  The state of S beside the books (`World`): the buffers hold the stores the books name, the threads that run and those
  that ended are the ones of the books, and memory holds the words of each queue. And what a calm step of the machine
  changes: threads (`calm_thread`, `calm_none`) and memory (`calm_mem`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a.OnS (drainAll_fst)

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {g : Ring}
  {a b i j k l m n r w : Nat} {s s' : SState} {t t' : Thread} {p : Pending} {e : SEv}

/-- Memory holds the words of the queue `g` of the lock `l`: the tail names the last node, the node at the front holds
    zero, and no node of a thread in the queue does. -/
structure Words (W : Sites) (l : Nat) (g : Ring) (m : Bytes) : Prop where
  tail : ∀ p, g.nodes.getLast? = some p → wordOf m (W.tail l) = 8 * p
  front : wordOf m g.front = 0
  line : ∀ e ∈ g.line, wordOf m e.2 ≠ 0

/-- Thread `k` ended at the step `e`, in the start of the step `n`, and left its buffer empty. -/
def EndedAt (tr : STrace) (n : Nat) (s : SState) (k e : Nat) : Prop :=
  tr.ends e k ∧ e < n ∧ ¬ CrashBetween tr e n ∧ ∃ th th' u, tr.threadAt e k = some th ∧
    tr.threadAt (e + 1) k = some th' ∧ th'.buf = [] ∧ s.threads k = some u ∧ u.done = true ∧ u.entry = th.entry

/-- The state `s` before the step `n` is as the books say, and no buffered store is atomic. -/
structure World (tr : STrace) (img : SImage) (W : Sites) (n : Nat) (B : Book) (s : SState) : Prop where
  held : ∃ a ≤ n, (a = 0 ∨ ∃ u, tr[a - 1]? = some (u, SEv.crash)) ∧ ¬ CrashBetween tr (a - 1) n ∧
    ∀ k, Held tr img a n k (B.pend k) (bufOf s k)
  plain : ∀ k, ∀ m ∈ B.pend k, ∀ y ∈ tr.touches img m, y.atomic = false
  runs : ∀ k, B.live k ↔ ∃ t, s.threads k = some t ∧ t.done = false
  ended : ∀ k e, B.done k = some e → EndedAt tr n s k e
  words : ∀ l, (B.ring l).shared = true → Words W l (B.ring l) s.mem

theorem exec_same {start : Nat} {mem mem' : Bytes} {i : SInstr} (h : Exec hw start mem t i t' mem') :
    t'.entry = t.entry ∧ t'.done = t.done := by
  cases h <;> first | exact ⟨rfl, rfl⟩ | exact ⟨Thread.locked_entry, Thread.locked_done⟩

/-- A thread goes on through a calm step, and it ends only by its own call. -/
theorem calm_thread (hs : SStep img.code os hw s e s') (hc : Calm e) (h : s.threads j = some t) :
    ∃ t', s'.threads j = some t' ∧ t'.entry = t.entry ∧ (t'.done = t.done ∨
      ∃ n args r ps, e = .call j n args r ps ∧ os.exits n = true ∧ t.done = false) := by
  have upd : ∀ {k : Nat} {u u' : Thread} {z : SState}, s.threads k = some u →
      z.threads = (fun x => if x = k then some u' else s.threads x) → u'.entry = u.entry → u'.done = u.done →
      ∃ t', z.threads j = some t' ∧ t'.entry = t.entry ∧ (t'.done = t.done ∨
        ∃ n args r ps, e = .call j n args r ps ∧ os.exits n = true ∧ t.done = false) := by
    intro k u u' z h1 h3 h4 h5
    rw [h3]
    by_cases hj : j = k
    · subst hj
      cases h1.symm.trans h
      exact ⟨u', if_pos rfl, h4, .inl h5⟩
    · exact ⟨t, (if_neg hj).trans h, rfl, .inl rfl⟩
  cases hs with
  | exec h1 _ _ _ _ h6 => exact upd h1 (by rfl) (exec_same h6).1 (exec_same h6).2
  | drain h1 => exact upd h1 (by rfl) (by rfl) (by rfl)
  | @call k r t' ps h1 h2 =>
    by_cases hj : j = k
    · subst hj
      cases h1.symm.trans h
      refine ⟨_, if_pos rfl, rfl, ?_⟩
      cases h3 : os.exits (t.reg .rax) with
      | true => exact .inr ⟨_, _, _, _, rfl, h3, h2⟩
      | false => exact .inl h2.symm
    · refine ⟨t, (if_neg hj).trans ?_, rfl, .inl rfl⟩
      cases h7 : os.spawn s.hist (t'.reg .rax) t'.args with
      | none => exact h
      | some x =>
        refine (if_neg fun h8 => ?_).trans h
        rw [h] at h8
        cases h8.1
  | wait h1 => exact upd h1 (by rfl) (by rfl) (by rfl)
  | intr h1 => exact upd h1 (by rfl) (by rfl) (by rfl)
  | miss h1 => exact upd h1 (by rfl) (by rfl) (by rfl)
  | flush h1 => exact upd h1 (by rfl) (by rfl) (by rfl)
  | glitch _ _ h1 => exact upd h1 (by rfl) (by rfl) (by rfl)
  | _ => first | exact hc.elim | exact ⟨t, h, rfl, .inl rfl⟩

/-- A thread appears in a calm step only where a call starts it. -/
theorem calm_none (hs : SStep img.code os hw s e s') (hc : Calm e) (h : s.threads j = none) (h' : s'.threads j ≠ none) :
    ∃ k n args r ps, e = .call k n args r ps ∧ (os.spawn s.hist n args).isSome = true := by
  have upd : ∀ {k : Nat} {u u' : Thread} {z : SState}, s.threads k = some u →
      z.threads = (fun x => if x = k then some u' else s.threads x) → z.threads j = none := by
    intro k u u' z h1 h3
    rw [h3]
    refine (if_neg fun hj => ?_).trans h
    subst hj
    cases h1.symm.trans h
  cases hs with
  | exec h1 => exact absurd (upd h1 (by rfl)) h'
  | drain h1 => exact absurd (upd h1 (by rfl)) h'
  | @call k r t' ps h1 =>
    refine ⟨k, _, _, r, ps, rfl, ?_⟩
    cases h7 : os.spawn s.hist (t'.reg .rax) t'.args with
    | some x => rfl
    | none =>
      refine absurd ?_ h'
      refine (if_neg fun hj => ?_).trans ?_
      · subst hj
        cases h1.symm.trans h
      · rw [h7]
        exact h
  | wait h1 => exact absurd (upd h1 (by rfl)) h'
  | intr h1 => exact absurd (upd h1 (by rfl)) h'
  | miss h1 => exact absurd (upd h1 (by rfl)) h'
  | flush h1 => exact absurd (upd h1 (by rfl)) h'
  | glitch _ _ h1 => exact absurd (upd h1 (by rfl)) h'
  | _ => first | exact hc.elim | exact absurd h h'

theorem apply_apart {m : Bytes} (h : ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length)) : p.apply m b = m b := if_neg h

theorem fold_apart : ∀ {buf : List Pending} {m : Bytes}, (∀ p ∈ buf, ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length)) →
    buf.foldl (fun m p => p.apply m) m b = m b
  | [], _, _ => rfl
  | p :: _, _, h => (fold_apart fun q hq => h q (List.mem_cons_of_mem _ hq)).trans
    (apply_apart (h p List.mem_cons_self))

/-- A call that gives no memory back. -/
def Keeps (os : Os) (n : Nat) (args : List Nat) (r : Nat) : Prop :=
  os.unmaps n args = none ∨ r ≠ 0 ∨ os.leavesMapped n args = true

/-- The step is no locked instruction, and no call that starts or ends a thread, maps memory or gives it back. -/
def Free (img : SImage) (os : Os) (s : SState) : SEv → Prop
  | .exec _ rip => ∀ l o r, img.code rip ≠ some (.locked l o r)
  | .call _ n args r _ => os.exits n = false ∧ os.spawn s.hist n args = none ∧ os.maps n args r = none ∧
      Keeps os n args r
  | _ => True

/-- What a call that drains leaves of memory, outside what it maps. -/
theorem call_mem (h1 : s.threads k = some t)
    (h2 : ∀ a len, os.maps (t.reg .rax) t.args r = some (a, len) → ¬ (a ≤ b ∧ b < a + len))
    (h3 : ∀ p ∈ bufOf s k, ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length)) :
    (callState os hw s k t r []).mem b = s.mem b := by
  rw [bufOf_some h1] at h3
  have hd : ∀ c : Bool, (if c = true then (let d1 := drainAll k t.buf s.mem s.stale; drainAll k [] d1.1 d1.2)
      else (s.mem, s.stale)).1 b = s.mem b := by
    intro c
    cases c with
    | false => rfl
    | true =>
      show (drainAll k [] (drainAll k t.buf s.mem s.stale).1 _).1 b = _
      rw [drainAll_fst, drainAll_fst]
      exact fold_apart h3
  rw [callState]
  cases h4 : os.maps (t.reg .rax) t.args r with
  | none => exact hd _
  | some x =>
    obtain ⟨a, len⟩ := x
    show (if a ≤ b ∧ b < a + len ∧ _ then 0 else _) = _
    rw [if_neg fun h5 => h2 a len h4 ⟨h5.1, h5.2.1⟩]
    exact hd _

/-- A calm step that is free changes only bytes of stores its thread had buffered. -/
theorem calm_mem (hs : SStep img.code os hw s e s') (hc : Calm e) (hf : Free img os s e)
    (h : ∀ k, ∀ p ∈ bufOf s k, ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length)) : s'.mem b = s.mem b := by
  cases hs with
  | exec h1 _ _ h4 _ h6 =>
    cases h6 <;> first | rfl | exact absurd h4 (hf _ _ _)
  | @drain k t p rest h1 h2 => exact apply_apart (h k p (by rw [bufOf_some h1, h2]; exact List.mem_cons_self))
  | @call k r t ps h1 =>
    cases (show ps = [] from hc)
    exact call_mem h1 (fun a len h2 => by cases hf.2.2.1.symm.trans h2) (h k)
  | _ => first | exact hc.elim | rfl

/-- The words of a queue stay where the bytes stay. -/
theorem Words.stay {mem mem' : Bytes} (h : Words W l g mem)
    (h1 : ∀ w b, w = W.tail l ∨ w ∈ g.nodes → InWord w b → mem' b = mem b) : Words W l g mem' := by
  have h2 : ∀ w, w = W.tail l ∨ w ∈ g.nodes → wordOf mem' w = wordOf mem w :=
    fun w hw => read64_congr fun x a1 a2 => h1 w x hw ⟨a1, a2⟩
  refine ⟨fun p hp => (h2 _ (.inl rfl)).trans (h.tail p hp), (h2 _ (.inr List.mem_cons_self)).trans h.front,
    fun e he => ?_⟩
  rw [h2 e.2 (.inr (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩)))]
  exact h.line e he

/-- A store instruction touches the bytes of its store, all of them. -/
theorem puts_hits (h : PutsAt tr img k m p) (h1 : p.addr ≤ b) (h2 : b < p.addr + p.bytes.length) : Hits tr img m b := by
  obtain ⟨s, rip, o, r, t, a1, a2, a3, rfl⟩ := h
  rw [show (bytesOf (t.reg r)).length = 8 by rw [bytesOf, List.length_map, List.length_range]] at h2
  have h3 : tr.access img m = some ⟨k, t.addr o, true, t.reg r, false,
      isAtomicMark (img.ann rip) && t.addr o % 8 == 0⟩ := by
    rw [STrace.access, a1]
    show (s.threads k).bind _ = _
    rw [a3, Option.bind_some, a2]
  refine ⟨⟨k, false, t.addr o, 8, true, isAtomicMark (img.ann rip) && t.addr o % 8 == 0⟩, ?_, h1, h2⟩
  have h4 : tr.failed img m = false := by
    rw [STrace.failed, a1]
    show (s.threads k).any _ = false
    rw [a3, Option.any_some, a2]
  rw [STrace.touches, a1]
  show _ ∈ (tr.access img m).toList.map _
  rw [h3, h4]
  exact List.mem_singleton.mpr rfl

/-- Every buffered store lies in bytes its thread owns. -/
theorem World.buffered (hw' : World tr img W n B s) {x : Nat → Option Nat} (h : Ordered tr img W n B x)
    (hp : p ∈ bufOf s k)
    (h1 : p.addr ≤ b) (h2 : b < p.addr + p.bytes.length) : B.own b = some k := by
  obtain ⟨a, _, _, _, h3⟩ := hw'.held
  obtain ⟨i, hi, h4⟩ := List.getElem_of_mem hp
  have h5 : (B.pend k)[i]? = some ((B.pend k)[i]'((h3 k).len ▸ hi)) := List.getElem?_eq_getElem _
  obtain ⟨_, _, h6, _⟩ := (h3 k).puts i _ p h5 (by rw [List.getElem?_eq_getElem hi, h4])
  refine (h.pend k _ (List.mem_of_getElem? h5)).2.2.2 b (puts_hits h6 h1 h2)

end Gabbro.Core.S.Ledger
