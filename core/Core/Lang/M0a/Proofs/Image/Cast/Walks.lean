module

public import Core.Lang.M0a.Proofs.Image.Cast.Satisfiable

/-
  Single runs of the image of the two contexts of `Cast_erfuellbar`, instruction by instruction: what a thread does
  that nobody stops, and one whole taking and one whole giving back of the lock.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Both

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S (SInstr SState SEv Thread wordOf storeWord)
open Gabbro.Core.S.Ledger (imageOf firmHw)

/-- The host of `pairContract`. -/
def pairHost : S.Os :=
  { S.genericOs with
    persistent := pairContract.persistent, signals := pairContract.signals, loaded := pairContract.loaded }

theorem pair_host : S.OsOk pairContract pairHost := S.osOk_generic pairContract (.inl rfl) rfl rfl

/-- A step of a thread of the program itself, or of its store buffer. -/
def Inner : SEv → Prop
  | .exec .. | .call .. | .drain .. => True
  | _ => False

/-- The steps `es` lead from `s` to `s'`. -/
def Walks (s : SState) (es : List SEv) (s' : SState) : Prop :=
  ∃ tr, tr.map Prod.snd = es ∧ S.SRun (imageOf pairText) pairHost firmHw s tr s' ∧ ∀ e ∈ es, Inner e

theorem run_append {img : S.SImage} {os : S.Os} {hw : S.SHw} {s s' s'' : SState} {tr tr' : S.STrace}
    (h : S.SRun img os hw s tr s') (h' : S.SRun img os hw s' tr' s'') : S.SRun img os hw s (tr ++ tr') s'' := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

theorem Walks.append {s s' s'' : SState} {es es' : List SEv} (h : Walks s es s') (h' : Walks s' es' s'') :
    Walks s (es ++ es') s'' := by
  obtain ⟨tr, h1, h2, h3⟩ := h
  obtain ⟨tr', h1', h2', h3'⟩ := h'
  exact ⟨tr ++ tr', by rw [List.map_append, h1, h1'], run_append h2 h2', fun e he =>
    (List.mem_append.mp he).elim (h3 e) (h3' e)⟩

/-- Thread `k` is `t` over memory `m`, and no flush and no stop is on its way. -/
structure Sits (s : SState) (k : Nat) (t : Thread) (m : S.Bytes) : Prop where
  at_ : s.threads k = some t
  mem : s.mem = m
  flushing : s.flushing = []
  stopping : s.stopping = []

/-- Thread `k` alone goes by the steps `es` from `t` over `m` to `t'` over `m'`. -/
def Goes (k : Nat) (t : Thread) (m : S.Bytes) (es : List SEv) (t' : Thread) (m' : S.Bytes) : Prop :=
  ∀ s, Sits s k t m → ∃ s', Walks s es s' ∧ Sits s' k t' m' ∧ ∀ j, j ≠ k → s'.threads j = s.threads j

variable {k : Nat} {t t' t'' : Thread} {m m' m'' : S.Bytes} {es es' : List SEv}

theorem Goes.refl : Goes k t m [] t m := fun s h => ⟨s, ⟨[], rfl, .nil s, nofun⟩, h, fun _ _ => rfl⟩

theorem Goes.append (h : Goes k t m es t' m') (h' : Goes k t' m' es' t'' m'') : Goes k t m (es ++ es') t'' m'' := by
  intro s hs
  obtain ⟨s1, h1, h2, h3⟩ := h s hs
  obtain ⟨s2, h4, h5, h6⟩ := h' s1 h2
  exact ⟨s2, h1.append h4, h5, fun j hj => (h6 j hj).trans (h3 j hj)⟩

/-- A thread that goes on, with no store of its own under way. -/
structure Free (t : Thread) (a : Nat) : Prop where
  rip : t.rip = a
  done : t.done = false
  blocked : t.blocked = false
  buf : t.buf = []

theorem Goes.exec {i : SInstr} {o : Option S.SOp} {a : Nat} (hc : (pairImg 0).code a = some (i, o)) (ha : t.rip = a)
    (hd : t.done = false) (hl : t.blocked = false) (hx : ∀ n, S.Exec firmHw n m t i t' m') :
    Goes k t m [.exec k a] t' m' := by
  subst ha
  have h1 : (imageOf pairText).code t.rip = some i := congrArg (Option.map Prod.fst) hc
  refine fun s h => ⟨_, ⟨[(s, _)], rfl, .cons (.exec h.at_ hd hl h1 ((pair_firm pair_host).encodes _ _ h1)
    (h.mem ▸ hx _) (fun _ h2 => nomatch h2) (fun _ a h2 => ?_) (fun _ _ _ _ => .inl rfl) ?_) (.nil _), ?_⟩,
    ⟨if_pos rfl, rfl, h.flushing, h.stopping⟩, fun j hj => if_neg hj⟩
  · rw [h.flushing] at h2
    cases h2
  · rw [h.stopping]
    exact List.not_mem_nil
  · intro e he
    cases List.mem_singleton.mp he
    trivial

theorem Goes.drain {p : S.Pending} (hb : t.buf = [p]) : Goes k t m [.drain k p] { t with buf := [] } (p.apply m) :=
  fun s h => ⟨_, ⟨[(s, _)], rfl, .cons (.drain h.at_ hb) (.nil _), fun e he => by
    cases List.mem_singleton.mp he
    trivial⟩, ⟨if_pos rfl, by rw [h.mem], h.flushing, h.stopping⟩, fun j hj => if_neg hj⟩

/-- What an instruction that works with registers only makes of a thread. -/
def does (t : Thread) : SInstr → Thread
  | .movRI d n => (t.set d n).next
  | .movRR d s => (t.set d (t.reg s)).next
  | .cmp a b => { t.next with flags := S.cmpFlags (t.reg a) (t.reg b) }
  | _ => t

def Inward : SInstr → Prop
  | .movRI .. | .movRR .. | .cmp .. => True
  | _ => False

theorem does_exec {i : SInstr} (h : Inward i) (n : Nat) :
    S.Exec firmHw n m t i (does t i) m ∧ (does t i).rip = t.rip + 1 ∧ (does t i).done = t.done ∧
      (does t i).blocked = t.blocked ∧ (does t i).buf = t.buf := by
  cases i <;> first | exact h.elim | skip
  · exact ⟨.movRI _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨.movRR _ _, rfl, rfl, rfl, rfl⟩
  · exact ⟨.cmp _ _, rfl, rfl, rfl, rfl⟩

/-- Instructions that work with registers only follow each other. -/
theorem Goes.regs : ∀ (is : List SInstr) {t : Thread} {a : Nat}, (∀ i ∈ is, Inward i) → Stand (pairImg 0) a (plain is) →
    Free t a → ∃ es, Goes k t m es (is.foldl does t) m ∧ Free (is.foldl does t) (a + is.length)
  | [], _, _, _, _, hf => ⟨[], .refl, hf⟩
  | i :: is, t, a, h, hc, hf => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := does_exec (m := m) (t := t) (h i (.head _)) 0
    have h6 : Free (does t i) (a + 1) := ⟨by rw [h2, hf.rip], h3.trans hf.done, h4.trans hf.blocked, h5.trans hf.buf⟩
    obtain ⟨es, h7, h8⟩ := Goes.regs is (fun j hj => h j (.tail _ hj)) hc.2 h6
    refine ⟨_, (Goes.exec hc.1 hf.rip hf.done hf.blocked fun n =>
      (does_exec (h i (.head _)) n).1).append h7, ?_⟩
    rw [Nat.add_assoc, Nat.add_comm 1] at h8
    exact h8

variable {y : Yard} {a v : Nat}

theorem addr_of {t : Thread} {g : S.GReg} {w : Nat} (h : t.reg g = S.word (8 * w)) (hw : 8 * w < 2 ^ 64) :
    t.addr ⟨g, 0⟩ = 8 * w := by
  show S.word (t.reg g + 0) = _
  rw [h, Nat.add_zero, S.word, S.word, Nat.mod_mod, S.wordMod, Nat.mod_eq_of_lt hw]

/-- A thread that finds both words of the lock equal gets the lock. -/
theorem lock_goes (hc : Stand (pairImg 0) a (lockI y 0 0 a)) (hf : Free t a) (hn : 8 * y.next 0 < 2 ^ 64)
    (ht : 8 * y.turn 0 < 2 ^ 64) (hd : y.next 0 ≠ y.turn 0) (h1 : wordOf m (y.next 0) = v)
    (h2 : wordOf m (y.turn 0) = v) (hv : v + 1 < 2 ^ 64) :
    ∃ es t' t'' m', Goes k t m es t' m' ∧ Goes k t' m' [.exec k (a + 7)] t'' m' ∧ Free t'' (a + 8) ∧
      wordOf m' (y.next 0) = v + 1 ∧ wordOf m' (y.turn 0) = v := by
  have hv' : v < 2 ^ 64 := Nat.lt_of_succ_lt hv
  obtain ⟨e1, g1, f1⟩ := Goes.regs (k := k) (m := m) [.movRI .rdi (8 * y.next 0), .movRI .rsi 1]
    (fun i hi => by rcases List.mem_pair.mp hi with rfl | rfl <;> trivial)
    ⟨hc.get 0 _ rfl, hc.get 1 _ rfl, trivial⟩ hf
  generalize ht1 : [SInstr.movRI .rdi (8 * y.next 0), .movRI .rsi 1].foldl does t = t1 at g1 f1
  have r1 : t1.reg .rdi = S.word (8 * y.next 0) := ht1 ▸ rfl
  have r2 : t1.reg .rsi = 1 := ht1 ▸ rfl
  have x1 := fun n => S.Exec.locked (hw := firmHw) (start := n) (m := m) (t := t1) .xadd ⟨.rdi, 0⟩ .rsi ⟨false, false,
    false, false, false, false⟩ f1.buf
  rw [addr_of r1 hn, S.Ledger.write_word, r2, show S.read64 m (8 * y.next 0) = v from h1] at x1
  have g2 := Goes.exec (k := k) (hc.get 2 _ rfl) f1.rip f1.done f1.blocked x1
  generalize ht2 : t1.locked .xadd .rsi v ⟨false, false, false, false, false, false⟩ = t2 at g2
  have f2 : Free t2 (a + 3) := ht2 ▸ ⟨congrArg (· + 1) f1.rip, f1.done, f1.blocked, f1.buf⟩
  have r3 : t2.reg .rsi = v := (show t2.reg .rsi = S.word v from ht2 ▸ rfl).trans (Nat.mod_eq_of_lt hv')
  have m1 : wordOf (storeWord m (y.next 0) (v + 1)) (y.next 0) = v + 1 := S.wordOf_store hv
  have m2 : wordOf (storeWord m (y.next 0) (v + 1)) (y.turn 0) = v := (S.wordOf_other hd.symm).trans h2
  change Goes k t1 m [.exec k (a + 2)] t2 (storeWord m (y.next 0) (v + 1)) at g2
  generalize storeWord m (y.next 0) (v + 1) = m1' at g2 m1 m2
  obtain ⟨e3, g3, f3⟩ := Goes.regs (k := k) (m := m1') [.movRI .rdi (8 * y.turn 0), .movRR .rax .rsi]
    (fun i hi => by rcases List.mem_pair.mp hi with rfl | rfl <;> trivial)
    ⟨hc.get 3 _ rfl, hc.get 4 _ rfl, trivial⟩ f2
  generalize ht3 : [SInstr.movRI .rdi (8 * y.turn 0), .movRR .rax .rsi].foldl does t2 = t3 at g3 f3
  have r4 : t3.reg .rdi = S.word (8 * y.turn 0) := ht3 ▸ rfl
  have r5 : t3.reg .rsi = v := (show t3.reg .rsi = t2.reg .rsi from ht3 ▸ rfl).trans r3
  have r6 : t3.reg .rax = v := (show t3.reg .rax = S.word (t2.reg .rsi) from ht3 ▸ rfl).trans
    ((congrArg S.word r3).trans (Nat.mod_eq_of_lt hv'))
  have x2 := fun n => S.Exec.locked (hw := firmHw) (start := n) (m := m1') (t := t3) .cmpxchg ⟨.rdi, 0⟩ .rsi ⟨false,
    false, false, false, false, false⟩ f3.buf
  rw [addr_of r4 ht, S.Ledger.write_word, r5, r6, show S.read64 m1' (8 * y.turn 0) = v from m2,
    show S.LockOp.put .cmpxchg v v v = v from if_pos rfl] at x2
  have g4 := Goes.exec (k := k) (hc.get 5 _ rfl) f3.rip f3.done f3.blocked x2
  generalize ht4 : t3.locked .cmpxchg .rsi v ⟨false, false, false, false, false, false⟩ = t4 at g4
  have f4 : Free t4 (a + 6) := ht4 ▸ ⟨congrArg (· + 1) f3.rip, f3.done, f3.blocked, f3.buf⟩
  have r7 : S.Cond.holds .ne t4.flags = false := by
    rw [← ht4]
    show (!(decide (S.word (t3.reg .rax) = S.word v))) = false
    rw [r6, decide_eq_true rfl]
    rfl
  have g5 := Goes.exec (k := k) (m := storeWord m1' (y.turn 0) v) (hc.get 6 _ rfl) f4.rip f4.done f4.blocked
    fun n => .jccNext _ _ r7
  have f5 : Free t4.next (a + 7) := ⟨congrArg (· + 1) f4.rip, f4.done, f4.blocked, f4.buf⟩
  have g6 := Goes.exec (k := k) (m := storeWord m1' (y.turn 0) v) (hc.get 7 _ rfl) f5.rip f5.done f5.blocked
    fun n => .movRI _ _
  exact ⟨_, _, _, _, (((g1.append g2).append g3).append g4).append g5, g6,
    ⟨congrArg (· + 1) f5.rip, f5.done, f5.blocked, f5.buf⟩, (S.wordOf_other hd).trans m1, S.wordOf_store hv'⟩

/-- A thread gives the lock back: the next number is served. -/
theorem unlock_goes (hc : Stand (pairImg 0) a (unlockI y 0)) (hf : Free t a) (ht : 8 * y.turn 0 < 2 ^ 64)
    (hd : y.next 0 ≠ y.turn 0) (h2 : wordOf m (y.turn 0) = v) (hv : v + 1 < 2 ^ 64) :
    ∃ es t' t'' m', Goes k t m es t' m ∧ Goes k t' m [.exec k (a + 2)] t'' m' ∧
      wordOf m' (y.next 0) = wordOf m (y.next 0) ∧ wordOf m' (y.turn 0) = v + 1 := by
  obtain ⟨e1, g1, f1⟩ := Goes.regs (k := k) (m := m) [.movRI .rcx (8 * y.turn 0), .movRI .rax 1]
    (fun i hi => by rcases List.mem_pair.mp hi with rfl | rfl <;> trivial)
    ⟨hc.get 0 _ rfl, hc.get 1 _ rfl, trivial⟩ hf
  generalize ht1 : [SInstr.movRI .rcx (8 * y.turn 0), .movRI .rax 1].foldl does t = t1 at g1 f1
  have r1 : t1.reg .rcx = S.word (8 * y.turn 0) := ht1 ▸ rfl
  have r2 : t1.reg .rax = 1 := ht1 ▸ rfl
  have x1 := fun n => S.Exec.locked (hw := firmHw) (start := n) (m := m) (t := t1) .xadd ⟨.rcx, 0⟩ .rax ⟨false, false,
    false, false, false, false⟩ f1.buf
  rw [addr_of r1 ht, S.Ledger.write_word, r2, show S.read64 m (8 * y.turn 0) = v from h2] at x1
  exact ⟨_, _, _, _, g1, Goes.exec (hc.get 2 _ rfl) f1.rip f1.done f1.blocked x1, S.wordOf_other hd, S.wordOf_store hv⟩

end Gabbro.Core.Lang.M0a.OnS.Both
