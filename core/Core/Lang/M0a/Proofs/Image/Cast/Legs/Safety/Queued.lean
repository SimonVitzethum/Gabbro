module

public import Core.Lang.M0a.Proofs.Image.Cast.Legs.Safety.Roomed

/-
  Work on a lock (`Cast.on_lock`): each locked instruction lies in the words of one lock of the image, and the next thing
  its thread shows is that it takes this lock or gives it back, for it stands in the queue until then
  (`Cast.queued`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {os : Os} {W : Sites} {B B' : Book} {k l n : Nat} {s s' : SState} {e : SEv}

/-- **A thread that waits for a lock waits on**, or this step is its take of the lock. -/
theorem Act.waiting (h : Act tr img os W n B s e s' B') (ho : Ordered tr img W n B) (hc : e ≠ .crash)
    (hw : (B.ring l).Waits k) : (B'.ring l).Waits k ∨ tr.thread n = some k ∧ ∃ r, tr.op img n = some (.acquire l r) := by
  have first : ∀ {j}, (B.ring l).First j → (B.ring l).First k → j = k := fun ⟨_, h1⟩ ⟨_, h2⟩ =>
    (List.cons.inj (h1.symm.trans h2)).1
  cases h with
  | @enter l' j =>
    by_cases hl : l = l'
    · subst hl
      rw [turn_same]
      refine .inl ⟨List.mem_append_left _ hw.1, fun ⟨h1, r, h2⟩ => hw.2 ⟨h1, ?_⟩⟩
      replace h2 : (B.ring l).line ++ [j] = k :: r := h2
      cases h3 : (B.ring l).line with
      | nil => exact absurd h3 ((ho.ring l).used h1)
      | cons a m =>
        rw [h3] at h2
        exact ⟨m, h3.trans (congrArg (· :: m) (List.cons.inj h2).1)⟩
    · rw [turn_other hl]
      exact .inl hw
  | @take l' j _ _ _ _ h5 h6 h7 =>
    by_cases hl : l = l'
    · subst hl
      by_cases hj : j = k
      · subst hj
        exact .inr ⟨h5, _, h6⟩
      · rw [turn_same]
        exact .inl ⟨hw.1, fun h1 => hj (first h7 h1.2)⟩
    · rw [turn_other hl]
      exact .inl hw
  | @leave l' j _ _ _ _ _ _ _ _ _ _ h6 h7 =>
    by_cases hl : l = l'
    · subst hl
      rw [turn_same]
      obtain ⟨r, h8⟩ := h6
      refine .inl ⟨?_, fun h1 => Bool.false_ne_true h1.1⟩
      show k ∈ (B.ring l).line.tail
      have h9 := hw.1
      rw [h8] at h9 ⊢
      exact (List.mem_cons.mp h9).resolve_left fun h1 => hw.2 ⟨h7, r, h1 ▸ h8⟩
    · rw [turn_other hl]
      exact .inl hw
  | crash h1 => exact absurd h1 hc
  | _ => exact .inl hw

end Gabbro.Core.S.Ledger

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal
open Gabbro.Core.S.Ledger (How Sites Sight Few Book Annals howOf)

/-- The private memory a context marks as its own has the words its lines use, that of context `0` also the words for
    the numbers of the threads it starts; the locks of the image are those of the program, and lock `0` has no place. -/
structure Cast.Grounds (Z : Cast) (locks : List (Nat × Nat × Nat)) : Prop where
  own : ∀ c, Z.mem c → (Z.img c).own ≤ (Z.img c).marked
  kid : ∀ e, Z.mem e → e ≠ 0 → (Z.img 0).base ≤ Z.kid e ∧ Z.kid e < (Z.img 0).base + (Z.img 0).marked
  locks : ∀ q, q ∈ locks ↔ ∃ l ∈ Z.locks, q = (l, 8 * Z.latch (.next l), 16)
  gate : (Z.img 0).cell 0 = none

variable {Z : Cast} {img : S.SImage} {os : S.Os} {hw : S.SHw} {Q : Sites} {i j k l m n : Nat} {x : S.SAccess}
  {tr : S.STrace} {needs : Nat → List Nat} {ls : List (Nat × Nat × Nat)} {γ : Nat → Nat → Tale} {K : Nat → Book}
  {V : Nat → S.SState}

/-- What a step that accesses memory is. -/
theorem access_exec (h : tr.access img i = some x) : ∃ s rip t c, tr[i]? = some (s, .exec x.thread rip) ∧
    s.threads x.thread = some t ∧ img.code rip = some c ∧ ((x.locked = true ∧ ∃ l o d, c = .locked l o d ∧
      x.addr = t.addr o) ∨ x.locked = false ∧ S.Ledger.reach t c = some x.addr) := by
  rw [S.STrace.access] at h
  split at h
  · rename_i s k rip hq
    obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2
    · rename_i h3
      cases h2
      exact ⟨s, rip, t, _, hq, h1, h3, .inr ⟨rfl, rfl⟩⟩
    · rename_i h3
      cases h2
      exact ⟨s, rip, t, _, hq, h1, h3, .inr ⟨rfl, rfl⟩⟩
    · rename_i h3
      cases h2
      exact ⟨s, rip, t, _, hq, h1, h3, .inl ⟨rfl, _, _, _, rfl, rfl⟩⟩
    · cases h2
  · cases h

variable (O : Z.Ok img os hw Q) (R : Z.Orders needs) (P : Z.Plots ls) (N : Z.Racked) (hap : S.Ledger.Apart os)
  (h : Annals (Z.trail img os Q) tr img os hw Q (Z.start 0) tr.length γ K V)

include h

/-- A thread stands in the queue until it takes the lock. -/
theorem Cast.queued (h1 : ((K n).ring l).Waits k) (h2 : n ≤ j) (h3 : j ≤ tr.length) (h4 : Smooth tr n j) :
    ((K j).ring l).Waits k ∨ ∃ m, n ≤ m ∧ m < j ∧ tr.thread m = some k ∧ ∃ r, tr.op img m = some (.acquire l r) := by
  induction j, h2 using Nat.le_induction with
  | base => exact .inl h1
  | succ j h2 ih =>
    rcases ih (Nat.le_of_succ_le h3) (h4.sub (Nat.le_refl n) (Nat.le_succ j)) with h5 | ⟨m, h5, h6, h7⟩
    · obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[j]? = some q := ⟨_, List.getElem?_eq_getElem h3⟩
      obtain ⟨rfl, hp⟩ := h.passed j h3 _ _ hq
      have hc : e ≠ .crash := fun h6 => h4 j _ h2 (Nat.lt_succ_self j) (h6 ▸ hq)
      rcases hp.goes with ⟨h6, _⟩ | ⟨_, h6, h7, _⟩
      · exact absurd h6 hc
      · exact (h7.waiting h6 hc h5).imp_right fun h8 => ⟨j, h2, Nat.lt_succ_self j, h8⟩
    · exact .inr ⟨m, h5, Nat.lt_succ_of_lt h6, h7⟩

/-- A thread that waits for a lock shows nothing before it takes the lock. -/
theorem Cast.takes (h1 : ((K j).ring l).Waits k) (h2 : tr.thread j = some k)
    (h3 : (∃ s n args r ps, tr[j]? = some (s, S.SEv.call k n args r ps)) ∨ (tr.op img j).isSome) :
    ∃ r, tr.op img j = some (.acquire l r) := by
  have hj := S.Ledger.thread_lt h2
  obtain ⟨⟨s, e⟩, hq⟩ : ∃ q, tr[j]? = some q := ⟨_, List.getElem?_eq_getElem hj⟩
  obtain ⟨rfl, hp⟩ := h.passed j hj _ _ hq
  rcases hp.goes with ⟨rfl, _⟩ | ⟨h4, _, _, h5⟩
  · rw [S.STrace.thread, hq] at h2
    cases h2
  rcases Cast.turn h5 hp.step h4 with ⟨h6, h7, _⟩ | ⟨_, o, μ, ν, t, t', T, hs, _⟩
  · rcases h3 with ⟨_, _, _, _, _, h3⟩ | h3
    · cases hq.symm.trans h3
      cases h6
    · rw [S.Ledger.op_idle hq h6] at h3
      cases h3
  cases h2.symm.trans (thread_how hq T.stepped.how)
  have h8 := S.Ledger.op_read (img := img) hq T.stepped.step T.stepped.before T.stepped.how
  have h9 : μ.t.rip = t.rip := by rw [T.sees]; rfl
  rcases T.poise with h6 | h6
  · obtain ⟨⟨h6, h7⟩, _⟩ := h6
    rw [h9] at h6 h7
    rcases h3 with ⟨_, _, _, _, _, h3⟩ | h3
    · cases hq.symm.trans h3
      cases (show _ = [] from T.stepped.tame)
      have b0 := T.stepped.step
      generalize V (j + 1) = s' at b0
      cases b0 with
      | call b1 =>
        cases b1.symm.trans T.stepped.before
        exact absurd (by assumption) h7
    · rw [h8, h6] at h3
      cases h3
  · have h10 := hs.stand l
    rcases h6 l with ⟨r, h7⟩ | h7 | h7
    · rw [h9] at h7
      exact ⟨r, by rw [h8, h7]; rfl⟩
    · rw [h7] at h10
      exact absurd h1.1 h10
    · rw [h7] at h10
      exact absurd ⟨h10.2, h10.1⟩ h1.2

include O R P N hap

/-- **A locked instruction works on a lock.** -/
theorem Cast.on_lock (H : Z.Grounds img.decl.locks) (hl : img.loaded = os.loaded)
    (hd : ∀ x, S.Taint.inDurable img x = false) (hw : S.LFlows (tr.writeLabel img i) 0)
    (hx : tr.access img i = some x) (h1 : x.locked = true) : S.OnLock tr img i x := by
  obtain ⟨s, rip, t, c, hq, h2, h3, ⟨_, lk, o, d, rfl, h5⟩ | ⟨h4, _⟩⟩ := access_exec hx
  swap
  · cases h1.symm.trans h4
  have hi := (List.getElem?_eq_some_iff.mp hq).1
  have hk : tr.thread i = some x.thread := by rw [S.STrace.thread, hq]; rfl
  have small : x.addr < 2 ^ 64 := h5 ▸ Nat.mod_lt _ (Nat.two_pow_pos 64)
  -- the word is one of a lock, and the thread goes on to take or leave it
  have key : ∃ l w, Q.Word l w ∧ x.addr = 8 * w ∧ (tr.op img i = some (.release l) ∨ ((K (i + 1)).ring l).Waits x.thread
      ∧ tr.op img i = none) := by
    obtain ⟨rfl, hp⟩ := h.passed i hi _ _ hq
    rcases hp.goes with ⟨h6, _⟩ | ⟨_, h6, h7, _⟩
    · cases h6
    have free : ∀ {B : Prop}, S.Ledger.Free img os (V i) (.exec x.thread rip) → B := fun h8 => absurd h3 (h8 _ _ _)
    have mine : ∀ {j r c u}, S.SEv.exec x.thread rip = .exec j r → img.code r = some (.locked c o d) →
        (V i).threads j = some u → j = x.thread ∧ u = t := fun h8 _ h9 => by
      cases h8
      exact ⟨rfl, Option.some.inj (h9.symm.trans h2)⟩
    generalize hB : K (i + 1) = B at h7
    generalize K i = B0 at h7 h6
    generalize hv : V (i + 1) = s' at h7
    cases h7 with
    | run _ _ h8 | take _ _ h8 | join _ _ h8 => exact free h8
    | drain h8 | start _ h8 | finish h8 | gain h8 | crash h8 | lose h8 => cases h8
    | @look l j v rip' o' d' u h8 h9 h10 h11 _ _ _ h12 h13 =>
      cases h8
      cases h3.symm.trans h9
      cases h2.symm.trans h10
      exact ⟨l, _, .inr rfl, h5.trans h11, .inr ⟨h13, h12⟩⟩
    | @enter l j rip' o' d' u h8 h9 h10 h11 h12 h13 _ h14 =>
      cases h8
      cases h3.symm.trans h9
      cases h2.symm.trans h10
      refine ⟨l, _, .inl rfl, h5.trans h11, .inr ⟨?_, h14⟩⟩
      rw [S.Ledger.turn_same]
      refine ⟨List.mem_append_right _ (List.mem_singleton.mpr rfl), fun ⟨h15, r, h16⟩ => ?_⟩
      replace h16 : (B0.ring l).line ++ [x.thread] = x.thread :: r := h16
      cases h17 : (B0.ring l).line with
      | nil => exact absurd h17 ((h6.ring l).used h15)
      | cons a m =>
        rw [h17] at h16 h13
        exact h13 (List.mem_cons.mpr (.inl (List.cons.inj h16).1.symm))
    | @leave l j rip' o' d' u h8 h9 h10 h11 _ h12 =>
      cases h8
      cases h3.symm.trans h9
      cases h2.symm.trans h10
      exact ⟨l, _, .inr rfl, h5.trans h11, .inl h12⟩
  obtain ⟨l, w, h6, h7, h8⟩ := key
  have hm : l ∈ Z.locks := by_contra fun h9 => by
    have h10 := (O.latched.far l h9 w h6).2
    rw [h7] at small
    exact absurd small (Nat.not_lt_of_le (Nat.mul_le_mul_left 8 h10 : 8 * 2 ^ 61 ≤ _))
  have pair : ∀ {l}, l ∈ Z.locks → ∀ {w}, Q.Word l w ↔ (w = Z.latch (.next l) ∨ w = Z.latch (.next l) + 1) :=
    fun {l} h9 {w} => by
      obtain ⟨h10, h11⟩ := O.latched.sites l h9
      rw [S.Ledger.Sites.Word, h10, h11, P.pair l h9]
  have h9 := (pair hm).mp h6
  have low : Z.latch (.next l) ≤ w ∧ w ≤ Z.latch (.next l) + 1 := by
    rcases h9 with rfl | rfl
    · exact ⟨Nat.le_refl _, Nat.le_succ _⟩
    · exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  have hend : 8 * Z.latch (.next l) + 16 = 8 * (Z.latch (.next l) + 2) := by rw [Nat.mul_add]
  have hend' : x.addr + 8 = 8 * (w + 1) := by rw [h7, Nat.mul_add]
  refine ⟨h1, by rw [h7]; exact Nat.mul_mod_right 8 w, hw, l, _, _, (H.locks _).mpr ⟨l, hm, rfl⟩, ?_, ?_, ?_, ?_, ?_,
    fun j h10 h11 h12 h13 => ?_⟩
  · rw [h7]
    exact Nat.mul_le_mul_left 8 low.1
  · rw [hend, hend']
    exact Nat.mul_le_mul_left 8 (Nat.succ_le_succ low.2)
  · intro q hq h10 h11
    obtain ⟨l', h12, rfl⟩ := (H.locks q).mp hq
    replace h10 : 8 * Z.latch (.next l') < x.addr + 8 := h10
    replace h11 : x.addr < 8 * Z.latch (.next l') + 16 := h11
    rw [hend'] at h10
    rw [h7, show 8 * Z.latch (.next l') + 16 = 8 * (Z.latch (.next l') + 2) by rw [Nat.mul_add]] at h11
    have h13 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h10)
    have h14 := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h11)
    have two : ∀ {l}, l ∈ Z.locks → (w = Z.latch (.next l) ∨ w = Z.latch (.next l) + 1) →
        ∃ y : Latch, Z.Has y ∧ y.lock = l ∧ w = Z.latch y := fun {l} h15 h16 => by
      rcases h16 with h16 | h16
      · exact ⟨.next l, h15, rfl, h16⟩
      · exact ⟨.turn l, h15, rfl, h16.trans (P.pair l h15).symm⟩
    obtain ⟨y, b1, b2, b3⟩ := two hm h9
    obtain ⟨y', c1, c2, c3⟩ := two h12 ((Nat.lt_or_eq_of_le h13).elim (fun h => .inr (Nat.le_antisymm h14 h))
      fun h => .inl h.symm)
    cases O.latched.single y y' b1 c1 (b3.symm.trans c3)
    exact c2.symm.trans b2
  · obtain ⟨z, h10, h11⟩ := O.loaded
    have h12 := O.latched.under (.next l) hm
    have h13 := (O.latched.under (.turn l) hm).2.1
    rw [P.pair l hm] at h13
    refine ⟨_, hl ▸ h11, Nat.mul_le_mul_left 8 h12.1, ?_, fun u _ h14 => ?_⟩
    · rw [hend]
      exact Nat.le_trans (Nat.mul_le_mul_left 8 h13) h10
    · exact absurd (Cast.stays_loaded O R P N hap h h14)
        (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left O.some_ (Nat.succ_pos 7)))
  · intro y _ _ h10
    exact Bool.false_ne_true ((hd y).symm.trans h10)
  · rcases h8 with h8 | ⟨h8, h14⟩
    · exact ⟨i, Nat.le_refl i, h10, hk, .inl h8⟩
    have h15 : i < j := (Nat.lt_or_eq_of_le h10).resolve_right fun h15 => by
      subst h15
      rcases h13 with ⟨_, _, _, _, _, h13⟩ | h13
      · cases hq.symm.trans h13
      · rw [h14] at h13
        cases h13
    have hj := S.Ledger.thread_lt h11
    rcases Cast.queued h h8 h15 (Nat.le_of_lt hj) fun m z b1 b2 b3 => h12 ⟨m, z, b1, b2, b3⟩ with
      h16 | ⟨m, h16, h17, h18, h19⟩
    · exact ⟨j, h10, Nat.le_refl j, h11, .inr (Cast.takes h h16 h11 h13)⟩
    · exact ⟨m, Nat.le_of_succ_le h16, Nat.le_of_lt h17, h18, .inr h19⟩

end Gabbro.Core.Lang.M0a.OnS
