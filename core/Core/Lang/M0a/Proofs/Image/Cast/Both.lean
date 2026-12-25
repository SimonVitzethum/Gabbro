module

public import Core.Lang.M0a.Proofs.Image.Cast.Walks
public import Core.Trusted.Proofs.Platform.S.Whole.Buffered

/-
  The premises of `Cast.legs` hold together with a run in which both contexts get the lock (`Cast_both_erfuellbar`):
  context 0 starts context 1, takes the lock and gives it back, and context 1 takes it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Both

open Gabbro.Core Gabbro.Core.Ref
open Gabbro.Core.S (SInstr SState SEv Thread wordOf storeWord)
open Gabbro.Core.S.Ledger (imageOf firmHw)

variable {k a : Nat} {t : Thread} {m : S.Bytes} {s : SState}

/-- The registers context 0 has written when it asks the host for a thread. -/
def before : List SInstr :=
  (prologueAt (.movRI .rbp (8 * (ownWord + 16 * 0))) 0).map Prod.fst ++ [.movRI .rax 1, .movRR .rbx .rax,
    .movRI .rdi pairEntry, .movRI .rsi (8 * (ownWord + 16 * 1)), .movRI .rdx 0]

/-- What it does from there on until it takes the lock. -/
def behind : SCode :=
  plain [.mfence, .movRI .rax 3, .syscall, .store (slotMem 0) .rax, .movRI .rcx (2 ^ 64 - 1), .cmp .rax .rcx,
    .movRI .rax 0, .jcc .e 31, .movRI .rax 1, .movRR .r12 .rax]

/-- The registers context 1 writes first. -/
def first : List SInstr := (prologueAt (.movRR .rbp .rsp) 0).map Prod.fst

theorem pair_parts : pairText = plain before ++ (behind ++ (lockI (pairYard 0) 0 0 32 ++ (unlockI (pairYard 0) 0 ++
    ((pairText.drop 43).take 7 ++ (plain first ++ (lockI (pairYard 1) 0 0 67 ++ pairText.drop 75)))))) := rfl

theorem pair_whole : Stand (pairImg 0) 0 pairText :=
  .of_get fun i x h => (congrArg (pairText[·]?) (Nat.zero_add i)).trans h

theorem pair_codes : Stand (pairImg 0) 0 (plain before) ∧ Stand (pairImg 0) 22 behind ∧
    Stand (pairImg 0) 32 (lockI (pairYard 0) 0 0 32) ∧ Stand (pairImg 0) 40 (unlockI (pairYard 0) 0) ∧
    Stand (pairImg 0) pairEntry (plain first) ∧ Stand (pairImg 0) 67 (lockI (pairYard 1) 0 0 67) := by
  have h := pair_whole
  rw [pair_parts] at h
  obtain ⟨h1, h⟩ := AllAt.append.mp h
  obtain ⟨h2, h⟩ := AllAt.append.mp h
  obtain ⟨h3, h⟩ := AllAt.append.mp h
  obtain ⟨h4, h⟩ := AllAt.append.mp h
  obtain ⟨_, h⟩ := AllAt.append.mp h
  obtain ⟨h5, h⟩ := AllAt.append.mp h
  exact ⟨h1, h2, h3, h4, h5, (AllAt.append.mp h).1⟩

/-- The host starts a thread for the asking one. -/
theorem spawn_walks (h : Sits s 0 t m) (h1 : s.threads 1 = none) (hf : Free t a)
    (hc : (pairImg 0).code a = some (.syscall, none)) (h3 : t.reg .rax = 3) :
    ∃ es s' t' u, Walks s es s' ∧ Sits s' 0 t' m ∧ s'.threads 1 = some u ∧ Free t' (a + 1) ∧ t'.reg .rax = 1 ∧
      t'.reg .rbp = S.word (t.reg .rbp) ∧ Free u (t.reg .rdi) := by
  have e1 : pairHost.spawn s.hist (t.reg .rax) t.args = some (t.reg .rdi, t.reg .rsi) := by
    rw [h3]
    rfl
  have e2 : pairHost.maps (t.reg .rax) t.args 1 = none := by
    rw [h3]
    show (if ((3 : Nat) = 2 ∨ (3 : Nat) = 5 ∧ 1 = t.args.getD 0 0) ∧ 2 ^ 32 ≤ 1 ∧ 1 % 4096 = 0 ∧
      1 + t.args.getD (if (3 : Nat) = 2 then 0 else 1) 0 ≤ 2 ^ 47 then
        some (1, t.args.getD (if (3 : Nat) = 2 then 0 else 1) 0) else none) = none
    exact if_neg fun h => h.1.elim nofun fun h => nomatch h.1
  have e3 : pairHost.unmaps (t.reg .rax) t.args = none := by
    rw [h3]
    rfl
  have e4 : pairHost.exits (t.reg .rax) = false := by
    rw [h3]
    rfl
  have hm : (S.callState pairHost firmHw s 0 t 1 []).mem = m := by
    simp only [S.callState, e2, e3, Option.isSome_none, Bool.false_and, Bool.or_false, Bool.false_eq_true,
      if_false, h.mem]
  have hg : (S.callState pairHost firmHw s 0 t 1 []).stopping = [] := by
    have h5 : s.stopped pairHost 0 t = none := by
      show (match pairHost.stops (t.reg .rax) t.args with | some _ => _ | none => _) = none
      rw [h3]
      rfl
    simp only [S.callState, h5, h.stopping]
  have hn : S.SStep (imageOf pairText).code pairHost firmHw s (.call 0 (t.reg .rax) t.args 1 [])
      (S.callState pairHost firmHw s 0 t 1 []) := by
    refine .call h.at_ hf.done ?_ ?_ (fun _ => ⟨hf.buf, fun j h5 h6 => ?_⟩) (fun _ h5 => nomatch h5) ?_
      (Nat.le_of_ble_eq_true rfl) nofun ?_ ?_ ?_
    · rw [hf.rip]
      exact congrArg (Option.map Prod.fst) hc
    · rw [h3]
      exact nofun
    · match j with
      | 0 =>
        rw [h.at_] at h5
        cases h5
      | 1 => exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩
      | j + 2 =>
        have h7 := h6 1 (Nat.succ_lt_succ (Nat.succ_pos _))
        rw [h1] at h7
        cases h7
    · rw [h3]
      exact nofun
    · rw [h3]
      exact ⟨rfl, Nat.le_of_ble_eq_true rfl⟩
    · rw [h.stopping]
      exact List.not_mem_nil
    · rw [h3]
      exact nofun
  have ht : ∃ t', (S.callState pairHost firmHw s 0 t 1 []).threads 0 = some t' ∧ Free t' (a + 1) ∧ t'.reg .rax = 1 ∧
      t'.reg .rbp = S.word (t.reg .rbp) := by
    refine ⟨_, rfl, ⟨congrArg (· + 1) hf.rip, e4, rfl, ?_⟩, rfl, rfl⟩
    show (if _ then _ else t.buf ++ S.wordPendings []) = _
    rw [hf.buf]
    exact ite_self _
  have hu : ∃ u, (S.callState pairHost firmHw s 0 t 1 []).threads 1 = some u ∧ Free u (t.reg .rdi) := by
    simp only [S.callState, Nat.one_ne_zero, if_false, e1]
    rw [if_pos ⟨by rw [h1]; rfl, fun j hj => by
      cases Nat.lt_one_iff.mp hj
      rw [h.at_]
      rfl⟩]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨t', h4, h5, h6, h7⟩ := ht
  obtain ⟨u, h8, h9⟩ := hu
  refine ⟨_, _, t', u, ⟨[(s, _)], rfl, .cons hn (.nil _), fun e he => ?_⟩, ⟨h4, hm, h.flushing, hg⟩, h8, h5, h6, h7, h9⟩
  cases List.mem_singleton.mp he
  trivial

theorem Free.of_eq {t t' : Thread} (h : Free t a) (h1 : t'.rip = t.rip) (h2 : t'.done = t.done)
    (h3 : t'.blocked = t.blocked) (h4 : t'.buf = t.buf) : Free t' a :=
  ⟨h1.trans h.rip, h2.trans h.done, h3.trans h.blocked, h4.trans h.buf⟩

theorem small_eight {n : Nat} (h : n < 128) : S.word (8 * (ownWord + n)) = 8 * (ownWord + n) :=
  Nat.mod_eq_of_lt (pair_small h)

/-- The number of a started thread is not the answer of a start that failed. -/
theorem not_failed {n : Nat} (h : n = 1) : decide (S.word n = S.word (S.word (2 ^ 64 - 1))) = false := by
  have h1 : (2 : Nat) ^ 64 - 1 < 2 ^ 64 := Nat.sub_lt (Nat.two_pow_pos 64) Nat.one_pos
  refine decide_eq_false fun h2 => ?_
  rw [h, word_small one_word, word_small h1, word_small h1] at h2
  exact absurd h2 (Nat.ne_of_lt (Nat.le_of_ble_eq_true rfl))

/-- Context 0 goes from its first instruction until it has started context 1, and stands before its lock. -/
theorem starts_walks (h : Sits s 0 t m) (h1 : s.threads 1 = none) (hf : Free t 0) :
    ∃ es s' t' u n, Walks s es s' ∧ Sits s' 0 t' (storeWord m ownWord n) ∧ s'.threads 1 = some u ∧ Free t' 32 ∧
      Free u pairEntry := by
  obtain ⟨c1, c2, _⟩ := pair_codes
  obtain ⟨e1, g1, f1⟩ := Goes.regs (k := 0) (m := m) before (fun i hi => by
    unfold before prologueAt at hi
    simp only [plain, if_true, List.append_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> trivial) c1 hf
  have r1 : (before.foldl does t).reg .rbp = S.word (8 * (ownWord + 16 * 0)) := rfl
  have r2 : (before.foldl does t).reg .rdi = S.word pairEntry := rfl
  generalize before.foldl does t = t1 at g1 f1 r1 r2
  replace f1 : Free t1 22 := f1
  have g2 := Goes.exec (k := 0) (m := m) (c2.get 0 _ rfl) f1.rip f1.done f1.blocked fun n => .mfence f1.buf
  have f2 : Free t1.next 23 := ⟨congrArg (· + 1) f1.rip, f1.done, f1.blocked, f1.buf⟩
  have g3 := Goes.exec (k := 0) (m := m) (c2.get 1 _ rfl) f2.rip f2.done f2.blocked fun n => .movRI _ _
  have f3 : Free (t1.next.set .rax 3).next 24 := ⟨congrArg (· + 1) f2.rip, f2.done, f2.blocked, f2.buf⟩
  obtain ⟨s3, w3, h3, o3⟩ := (g1.append (g2.append g3)) s h
  obtain ⟨e4, s4, t4, u, w4, h4, hu, f4, r3, r4, f5⟩ := spawn_walks h3 ((o3 1 Nat.one_ne_zero).trans h1) f3
    (c2.get 2 _ rfl) rfl
  have r5 : t4.addr (slotMem 0) = 8 * ownWord := by
    show S.word (t4.reg .rbp + 8 * 0) = _
    rw [r4]
    show S.word (S.word (t1.reg .rbp) + 0) = _
    rw [r1, Nat.add_zero, word_word, word_word]
    exact small_eight (n := 0) (by decide)
  have g5 := Goes.exec (k := 0) (m := m) (c2.get 3 _ rfl) f4.rip f4.done f4.blocked fun n => .store _ _
  have g6 := g5.append (Goes.drain (k := 0) (m := m) (p := ⟨t4.addr (slotMem 0), S.bytesOf (t4.reg .rax)⟩) (by
    show t4.buf ++ [_] = _
    rw [f4.buf]
    rfl))
  rw [r5] at g6
  obtain ⟨e7, g7, f7⟩ := Goes.regs (k := 0) (m := storeWord m ownWord (t4.reg .rax)) (a := 26)
    (t := { t4.next with buf := [] }) [.movRI .rcx (2 ^ 64 - 1), .cmp .rax .rcx, .movRI .rax 0]
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> trivial)
    ⟨c2.get 4 _ rfl, c2.get 5 _ rfl, c2.get 6 _ rfl, trivial⟩ ⟨congrArg (· + 1) f4.rip, f4.done, f4.blocked, rfl⟩
  have r6 : S.Cond.holds .e ([SInstr.movRI .rcx (2 ^ 64 - 1), .cmp .rax .rcx, .movRI .rax 0].foldl does
      { t4.next with buf := [] }).flags = false := by
    exact not_failed r3
  generalize [SInstr.movRI .rcx (2 ^ 64 - 1), .cmp .rax .rcx, .movRI .rax 0].foldl does _ = t7 at g7 f7 r6
  have g8 := Goes.exec (k := 0) (m := storeWord m ownWord (t4.reg .rax)) (c2.get 7 _ rfl) f7.rip f7.done f7.blocked
    fun n => .jccNext _ _ r6
  obtain ⟨e9, g9, f9⟩ := Goes.regs (k := 0) (m := storeWord m ownWord (t4.reg .rax)) (a := 30)
    (t := t7.next) [.movRI .rax 1, .movRR .r12 .rax]
    (fun i hi => by rcases List.mem_pair.mp hi with rfl | rfl <;> trivial)
    ⟨c2.get 8 _ rfl, c2.get 9 _ rfl, trivial⟩ ⟨congrArg (· + 1) f7.rip, f7.done, f7.blocked, f7.buf⟩
  obtain ⟨s9, w9, h9, o9⟩ := (((g6.append g7).append g8).append g9) s4 h4
  replace f5 : Free u (t1.reg .rdi) := f5
  rw [r2] at f5
  exact ⟨_, s9, _, u, _, (w3.append w4).append w9, h9, (o9 1 Nat.one_ne_zero).trans hu, f9, f5⟩

/-- The step at `i` is the instruction of thread `k` with the mark `o`. -/
def Marks (tr : S.STrace) (i k : Nat) (o : S.SOpV) : Prop :=
  tr.thread i = some k ∧ tr.op (imageOf pairText) i = some o

theorem at_place {α : Type} {l d r : List α} {x : α} (h : d = l ++ ([x] ++ r)) : d[l.length]? = some x := by
  rw [h, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem marks_of {s s' : SState} {tr : S.STrace} (hr : S.SRun (imageOf pairText) pairHost firmHw s tr s') {k a : Nat}
    (l r : List SEv) (o : S.SOp) (h : tr.map Prod.snd = l ++ ([.exec k a] ++ r))
    (ho : (imageOf pairText).ann a = some o) : ∃ t, Marks tr l.length k (o.read t) := by
  have hi := at_place h
  rw [List.getElem?_map] at hi
  obtain ⟨⟨s1, e⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hi
  cases (show e = .exec k a from h2)
  obtain ⟨_, h3, _⟩ := hr.at_ h1
  obtain ⟨t, h4⟩ : ∃ t, s1.threads k = some t := by
    cases h3 with
    | exec h4 => exact ⟨_, h4⟩
  refine ⟨t, by rw [S.STrace.thread, h1]; rfl, ?_⟩
  rw [S.STrace.op, h1]
  dsimp only
  rw [ho, h4]
  rfl

theorem longer {α : Type} (l : List α) (x : α) (r : List α) : l.length < (l ++ ([x] ++ r)).length := by
  rw [List.length_append]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

/-- From the start of the image both contexts get the lock one after the other. -/
theorem both_walks : ∃ (tr : S.STrace) (s' : SState),
    S.SRun (imageOf pairText) pairHost firmHw (SState.start pairHost) tr s' ∧ (∀ e ∈ tr.map Prod.snd, Inner e) ∧
    ∃ i j n, i < j ∧ j < n ∧ Marks tr i 0 (.acquire 0 0) ∧
      Marks tr j 0 (.release 0) ∧ Marks tr n 1 (.acquire 0 0) := by
  obtain ⟨_, _, c3, c4, c5, c6⟩ := pair_codes
  have n0 : 8 * (pairYard 0).next 0 < 2 ^ 64 := pair_small (n := 2) (by decide)
  have n1 : 8 * (pairYard 0).turn 0 < 2 ^ 64 := pair_small (n := 3) (by decide)
  have n2 : (pairYard 0).next 0 ≠ (pairYard 0).turn 0 := fun h => absurd (Nat.add_left_cancel h) (by decide)
  have zero : ∀ l, wordOf (SState.start pairHost).mem l = 0 := fun l =>
    S.wordOf_empty fun _ => rfl
  obtain ⟨e1, s1, t1, u, n, w1, h1, hu, f1, f2⟩ := starts_walks (s := SState.start pairHost) ⟨rfl, rfl, rfl, rfl⟩ rfl
    ⟨rfl, rfl, rfl, rfl⟩
  have z1 : wordOf (storeWord (SState.start pairHost).mem ownWord n) ((pairYard 0).next 0) = 0 :=
    (S.wordOf_other (Nat.ne_of_gt (Nat.lt_add_of_pos_right Nat.two_pos))).trans (zero _)
  have z2 : wordOf (storeWord (SState.start pairHost).mem ownWord n) ((pairYard 0).turn 0) = 0 :=
    (S.wordOf_other (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos 2)))).trans (zero _)
  obtain ⟨e2, t2, t3, m2, g2, g3, f3, y1, y2⟩ := lock_goes (k := 0) c3 f1 n0 n1 n2 z1 z2 one_word
  obtain ⟨e4, t4, t5, m3, g4, g5, y3, y4⟩ := unlock_goes (k := 0) c4 f3 n1 n2 y2 one_word
  obtain ⟨s2, w2, h2, o2⟩ := (((g2.append g3).append g4).append g5) s1 h1
  obtain ⟨e6, g6, f6⟩ := Goes.regs (k := 1) (m := m3) first (fun i hi => by
    unfold first prologueAt at hi
    simp only [plain, if_true, List.append_nil, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> trivial) c5 f2
  obtain ⟨e7, t7, t8, m4, g7, g8, _⟩ := lock_goes (k := 1) (y := pairYard 1) c6 f6 n0 n1 n2 (y3.trans y1) y4
    (Nat.le_of_ble_eq_true rfl)
  obtain ⟨s3, w3, -⟩ := ((g6.append g7).append g8) s2
    ⟨(o2 1 Nat.one_ne_zero).trans hu, h2.mem, h2.flushing, h2.stopping⟩
  obtain ⟨tr, h3, h4, h5⟩ := (w1.append w2).append w3
  have p1 := marks_of (k := 0) (a := 39) h4 (e1 ++ e2) (e4 ++ ([.exec 0 42] ++ (e6 ++ (e7 ++ [.exec 1 74]))))
    (.acquire 0 0) (h3.trans (by simp only [List.append_assoc])) rfl
  have p2 := marks_of (k := 0) (a := 42) h4 ((e1 ++ e2) ++ ([.exec 0 39] ++ e4)) (e6 ++ (e7 ++ [.exec 1 74]))
    (.release 0) (h3.trans (by simp only [List.append_assoc])) rfl
  have p3 := marks_of (k := 1) (a := 74) h4 ((e1 ++ e2) ++ ([.exec 0 39] ++ e4) ++ ([.exec 0 42] ++ (e6 ++ e7))) []
    (.acquire 0 0) (h3.trans (by simp only [List.append_assoc, List.append_nil])) rfl
  refine ⟨tr, s3, h4, h3 ▸ h5, _, _, _, ?_, ?_, p1.elim fun _ h => h, p2.elim fun _ h => h, p3.elim fun _ h => h⟩
  all_goals exact longer _ _ _

/-- **The premises of `Cast.legs` hold together with a run in which both contexts really get the same lock**, context 1
    after context 0 has given it back. -/
theorem Cast_both_erfuellbar : ∃ (Z : Cast) (img : S.SImage) (os : S.Os) (hw : S.SHw) (W : S.Ledger.Sites),
    Z.Ok img os hw W ∧ Z.entry 0 = 0 ∧ S.Ledger.Firm img os hw ∧ (∀ n args r, os.maps n args r = img.io.maps n args r) ∧
    (∀ n args, os.unmaps n args = img.io.unmaps n args) ∧ S.Ledger.Apart os ∧ Z.mem 0 ∧ Z.mem 1 ∧
    ∃ (tr : S.STrace) (s' : SState), S.SRun img os hw (SState.start os) tr s' ∧ S.OutsideKeeps tr img hw hw.confined ∧
      ∃ i j n, i < j ∧ j < n ∧ (tr.thread i = some 0 ∧ tr.op img i = some (.acquire 0 0)) ∧
        (tr.thread j = some 0 ∧ tr.op img j = some (.release 0)) ∧
        tr.thread n = some 1 ∧ tr.op img n = some (.acquire 0 0) := by
  have hos := pair_host
  obtain ⟨tr, s', h1, h2, h3⟩ := both_walks
  refine ⟨pairCast, _, pairHost, _, _, pair_ok hos, rfl, pair_firm hos, hos.mapsAgree, hos.unmapsAgree,
    hos.disjointMaps, (by decide : 0 < 2), (by decide : 1 < 2), tr, s', h1,
    ⟨fun i s q a v h => ?_, fun i s q a h => ?_⟩, h3⟩
  all_goals exact (h2 _ (List.mem_map_of_mem (List.mem_of_getElem? h))).elim

end Gabbro.Core.Lang.M0a.OnS.Both
