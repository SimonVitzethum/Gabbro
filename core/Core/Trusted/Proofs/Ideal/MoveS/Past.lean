module

public import Core.Trusted.Proofs.Ideal.MoveS.Shadow

/-
  A step of S beside the hidden step of another thread: the hidden step changes its own thread alone, so the other step
  leaves it what it reads (`kept`, `mem_kept`), and is made as well where the hidden step came first (`SStep.past`).
-/

@[expose] public section

namespace Gabbro.Core.S

open IdealRun

variable {img : SImage} {os : Os} {hw : SHw}

/-- The thread whose step the event is, or whose store or flush it completes. -/
def SEv.owner : SEv → Option Nat
  | .intr k | .drain k _ | .flushDone k _ | .flushTorn k _ _ => some k
  | e => e.thread

/-- No fault of memory or of a processor, no act of an undeclared party on a thread, no reset of one thread and no
    restored snapshot. -/
def SEv.Ruled : SEv → Prop
  | .fault .. | .glitch .. | .glitchPc .. | .undWrite .. | .undSet .. | .undRip .. | .undRegRead .. | .undFlagsRead ..
  | .undFlagsSet .. | .physObsCF .. | .resetDev _ | .restore => False
  | _ => True

/-- The state with thread `c` as `t`. -/
def SState.put (s : SState) (c : Nat) (t : Thread) : SState :=
  { s with threads := fun j => if j = c then some t else s.threads j }

theorem put_ne {s : SState} {c k : Nat} {t : Thread} (h : k ≠ c) : (s.put c t).threads k = s.threads k := if_neg h
theorem put_eq {s : SState} {c : Nat} {t : Thread} : (s.put c t).threads c = some t := if_pos rfl

theorem put_some {s : SState} {c : Nat} {t t' : Thread} (h : s.threads c = some t) (j : Nat) :
    ((s.put c t').threads j).isSome = (s.threads j).isSome := by
  by_cases hj : j = c
  · subst hj; rw [put_eq, h]; rfl
  · rw [put_ne hj]

theorem put_none {s : SState} {c : Nat} {t t' : Thread} (h : s.threads c = some t) (j : Nat) :
    ((s.put c t').threads j).isNone = (s.threads j).isNone := by
  by_cases hj : j = c
  · subst hj; rw [put_eq, h]; rfl
  · rw [put_ne hj]

/-- Changes of two threads commute. -/
theorem put_comm {f : Nat → Option Thread} {c k : Nat} {t : Thread} {r : Option Thread} (h : k ≠ c) :
    (fun j => if j = k then r else if j = c then some t else f j) =
      fun j => if j = c then some t else if j = k then r else f j := by
  funext j
  by_cases h1 : j = k
  · subst h1; rw [if_pos rfl, if_neg h, if_pos rfl]
  · rw [if_neg h1]
    by_cases h2 : j = c
    · rw [if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h1]

/-- What the neighbour's step leaves of thread `c`. -/
structure Kept (u v : SState) (c : Nat) (t : Thread) : Prop where
  thread : v.threads c = some t
  stopping : c ∈ u.stopping.map Prod.fst → c ∈ v.stopping.map Prod.fst
  flushing : ∀ a, (c, a) ∈ u.flushing → (c, a) ∈ v.flushing
  starts : v.starts = u.starts

theorem SStep.kept {u v : SState} {y : SEv} (h : SStep img.code os hw u y v) (hr : y.Ruled) {c : Nat} {t : Thread}
    (hc : u.threads c = some t) (hm : y.owner ≠ some c)
    (he : (implS img os hw).ends (some (y, [])) c = false) : Kept u v c t := by
  have ne : ∀ {k : Nat}, y.owner = some k → k ≠ c := fun h1 h2 => hm (h2 ▸ h1)
  have upd : ∀ {k : Nat} {r : Option Thread}, y.owner = some k → (if c = k then r else u.threads c) = some t :=
    fun h1 => (if_neg (ne h1).symm).trans hc
  cases h with
  | exec => exact ⟨upd rfl, id, fun _ => id, rfl⟩
  | drain => exact ⟨upd rfl, id, fun _ => id, rfl⟩
  | @call k r th ps =>
      refine ⟨?_, fun h => ?_, fun _ => id, rfl⟩
      · show (if c = k then _ else _) = some t
        rw [if_neg (ne rfl).symm]
        split
        · rw [if_neg (fun h => by rw [hc] at h; cases h.1)]; exact hc
        · exact hc
      · show c ∈ List.map Prod.fst (match u.stopped os k th with
          | some (j, _) => (j, k) :: u.stopping
          | none => u.stopping)
        split
        · exact List.mem_cons_of_mem _ h
        · exact h
  | flush => exact ⟨upd rfl, id, fun _ h => List.mem_append_left _ h, rfl⟩
  | crash => cases he
  | crashWarm => cases he
  | trap => cases he
  | splitTrap => cases he
  | udTrap => cases he
  | memTrap => cases he
  | flushDone => exact ⟨hc, id, fun a h => (List.mem_erase_of_ne (fun h' => ne rfl (Prod.mk.inj h').1.symm)).mpr h, rfl⟩
  | flushTorn => exact ⟨hc, id, fun a h => (List.mem_erase_of_ne (fun h' => ne rfl (Prod.mk.inj h').1.symm)).mpr h, rfl⟩
  | wait => exact ⟨upd rfl, id, fun _ => id, rfl⟩
  | intr => exact ⟨upd rfl, id, fun _ => id, rfl⟩
  | miss => exact ⟨upd rfl, id, fun _ => id, rfl⟩
  | @stopNow k j th h1 h2 h3 h4 =>
      have hj : j ≠ c := ne rfl
      refine ⟨upd rfl, fun h => ?_, fun _ => id, rfl⟩
      obtain ⟨p, h5, h6⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨h5, (@decide_eq_true_iff _ (_)).mpr fun h7 => hj (h7.symm.trans
        h6)⟩, h6⟩
  | fault => cases hr
  | glitch => cases hr
  | glitchPc => cases hr
  | undWrite => cases hr
  | undSet => cases hr
  | undRip => cases hr
  | undRegRead => cases hr
  | undFlagsRead => cases hr
  | undFlagsSet => cases hr
  | physObsCF => cases hr
  | resetDev => cases hr
  | restore => cases hr
  | _ => exact ⟨hc, id, fun _ => id, rfl⟩

theorem applyAll_ne {a : Nat} : ∀ {bs : List Pending} {m : Bytes},
    (∀ p ∈ bs, ¬ (p.addr ≤ a ∧ a < p.addr + p.bytes.length)) → applyAll bs m a = m a
  | [], _, _ => rfl
  | p :: bs, m, h => (applyAll_ne (bs := bs) (m := p.apply m) fun q hq => h q (List.mem_cons_of_mem _ hq)).trans
      (if_neg (h p List.mem_cons_self))

theorem word_any {ps : List Pending} {p : Pending} {a : Nat} (hp : p ∈ ps) (h : p.addr ≤ a ∧ a < p.addr +
    p.bytes.length) :
    (ps.flatMap Pending.toWords).any (fun w => w.1 == 0 && w.2.1 == a) = true := by
  refine List.any_eq_true.mpr ⟨(0, p.addr + (a - p.addr), p.bytes.getD (a - p.addr) 0), List.mem_flatMap.mpr ⟨p, hp,
    List.mem_map.mpr ⟨a - p.addr, List.mem_range.mpr (by omega), rfl⟩⟩, ?_⟩
  show (true && (p.addr + (a - p.addr) == a)) = true
  rw [Nat.add_sub_cancel' h.1, beq_self_eq_true]; rfl

/-- A step that does not touch a byte leaves it in memory. -/
theorem SStep.mem_kept {u v : SState} {y : SEv} (h : SStep img.code os hw u y v) (hr : y.Ruled) {a c : Nat}
    (he : (implS img os hw).ends (some (y, [])) c = false)
    (ht : (implS img os hw).touches u (some (y, touchedWords img os u y)) a = false) : v.mem a = u.mem a := by
  cases h with
  | @exec k t t' i m' h1 _ _ h2 _ h3 =>
      rw [touched_exec h1 h2] at ht
      change (match img.code t.rip with
        | some (.mac ..) | some .lfence => false
        | _ => (i.micro t u.mem).any fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) = false at ht
      rw [h2] at ht
      have out : ∀ {x : Nat} {l : List (Nat × Nat × Nat)}, ((0, x, 0) :: l).any
          (fun w => w.1 == 0 && decide (w.2.1 ≤ a ∧ a < w.2.1 + 8)) = false → ¬ (x ≤ a ∧ a < x + 8) := fun h => by
        rw [List.any_cons] at h
        have h4 := (Bool.or_eq_false_iff.mp h).1
        exact (@decide_eq_false_iff_not _ (_)).mp h4
      cases h3 with
      | xchg o r => exact if_neg (out ht)
      | cmpxchgEq o r => exact if_neg (out ht)
      | _ => rfl
  | drain => exact if_neg ((@decide_eq_false_iff_not _ (_)).mp ht)
  | @call k r t ps h1 =>
      rw [callState_mem]
      have h2 := (Bool.or_eq_false_iff.mp ht).1
      obtain ⟨h2, -⟩ := Bool.or_eq_false_iff.mp h2
      have h3 : (ps.flatMap Pending.toWords ++ ((if os.drains (t.reg .rax) t.args r then
          ((u.threads k).map fun t => t.buf.flatMap Pending.toWords).getD [] else []) ++
          (match os.maps (t.reg .rax) t.args r with
          | some (aa, len) => (List.range len).map fun i => (0, aa + i, 0)
          | none => []))).any (fun w => w.1 == 0 && w.2.1 == a) = false := h2
      rw [List.any_append, List.any_append, h1] at h3
      obtain ⟨h4, h5⟩ := Bool.or_eq_false_iff.mp h3
      obtain ⟨h7, h8⟩ := Bool.or_eq_false_iff.mp h5
      have kept : os.drains (t.reg .rax) t.args r = true → applyAll ps (applyAll t.buf u.mem) a = u.mem a := fun hd => by
        rw [if_pos hd] at h7
        exact (applyAll_ne fun p hp h => by rw [word_any hp h] at h4; cases h4).trans
          (applyAll_ne fun p hp h => Bool.false_ne_true (h7.symm.trans (word_any hp h)))
      cases hm : os.maps (t.reg .rax) t.args r with
      | none =>
          by_cases hd : os.drains (t.reg .rax) t.args r = true
          · show (if os.drains (t.reg .rax) t.args r = true then _ else _ : Bytes) a = _
            rw [if_pos hd]; exact kept hd
          · show (if os.drains (t.reg .rax) t.args r = true then _ else _ : Bytes) a = _
            rw [if_neg hd]
      | some q =>
          obtain ⟨b, len⟩ := q
          rw [hm] at h8
          have h9 : ¬ (b ≤ a ∧ a < b + len ∧ os.persistent a = false ∧ os.zeroesMaps = true) := fun h => by
            have h10 : ((List.range len).map fun i => (0, b + i, 0)).any (fun w : Nat × Nat × Nat => w.1 == 0 &&
                w.2.1 == a) = true := List.any_eq_true.mpr ⟨(0, b + (a - b), 0), List.mem_map.mpr ⟨a - b,
                  List.mem_range.mpr (by omega), rfl⟩, by
                show (true && (b + (a - b) == a)) = true
                rw [Nat.add_sub_cancel' h.1, beq_self_eq_true]; rfl⟩
            exact Bool.false_ne_true (h8.symm.trans h10)
          show (if b ≤ a ∧ a < b + len ∧ os.persistent a = false ∧ os.zeroesMaps = true then 0
            else applyAll ps (applyAll t.buf u.mem) a) = u.mem a
          rw [if_neg h9]
          exact kept (by unfold Os.drains; rw [hm]; rfl)
  | outside =>
      refine if_neg fun h => ?_
      have h1 : (_ == a) = false := ht
      rw [h, beq_self_eq_true] at h1; cases h1
  | crash => cases he
  | crashWarm => cases he
  | trap => cases he
  | splitTrap => cases he
  | udTrap => cases he
  | memTrap => cases he
  | fault => cases hr
  | undWrite => cases hr
  | restore => cases hr
  | _ => rfl

/-- Whom a stop call names is read off alike where another thread stepped on. -/
theorem stopped_put {s : SState} {c k : Nat} {t t' th : Thread} {l : List (Nat × Nat)} (h : s.threads c = some t)
    (hd : t.done = false) (hd' : t'.done = false) :
    (match (s.put c t').stopped os k th with | some (j, _) => (j, k) :: l | none => l) =
      match s.stopped os k th with | some (j, _) => (j, k) :: l | none => l := by
  unfold SState.stopped
  cases os.stops (th.reg .rax) th.args with
  | none => rfl
  | some j =>
      show (match (if j = k then none else if decide (j ∈ s.stopping.map Prod.fst) then none else
        ((s.put c t').threads j).bind fun u => if u.done then none else some (j, u)) with
        | some (j, _) => (j, k) :: l | none => l) = (match (if j = k then none else
        if decide (j ∈ s.stopping.map Prod.fst) then none else
        (s.threads j).bind fun u => if u.done then none else some (j, u)) with
        | some (j, _) => (j, k) :: l | none => l)
      by_cases h1 : j = k
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h3 : decide (j ∈ s.stopping.map Prod.fst) = true
        · rw [if_pos h3, if_pos h3]
        · rw [if_neg h3, if_neg h3]
          by_cases h2 : j = c
          · subst h2
            rw [put_eq, h]
            show (match (if t'.done then none else some (j, t')) with | some (j, _) => (j, k) :: l | none => l) =
              match (if t.done then none else some (j, t)) with | some (j, _) => (j, k) :: l | none => l
            rw [hd, hd']; rfl
          · rw [put_ne h2]

/-- **The neighbour after the hidden step.** A step of the hardware, the outside or another thread is made as well where
    thread `c` stands one instruction further, and leads to the same state but for what the program cannot read. -/
theorem SStep.past {u v : SState} {y : SEv} {c : Nat} {t t' : Thread} {i : SInstr} (h29 : hw.stableHw = true)
    (h : SStep img.code os hw u y v)
    (hr : y.Ruled) (hc : u.threads c = some t) (hm : y.owner ≠ some c)
    (he : (implS img os hw).ends (some (y, [])) c = false) (hi : img.code t.rip = some i) (hsys : i ≠ .syscall)
    (hd : t.done = false) (hd' : t'.done = false) (hb' : t'.blocked = false) :
    ∃ y' w, SStep img.code os hw (u.put c t') y' w ∧ LikeS (v.put c t') w ∧ SameEv (img := img) y y' := by
  have ne : ∀ {k : Nat}, y.owner = some k → k ≠ c := fun h1 h2 => hm (h2 ▸ h1)
  have at_ : ∀ {k : Nat} {th : Thread}, y.owner = some k → u.threads k = some th → (u.put c t').threads k = some th :=
    fun h1 h2 => (put_ne (ne h1)).trans h2
  have like : ∀ {w : SState}, SStep img.code os hw (u.put c t') y w → LikeS (v.put c t') w →
      ∃ y' w, SStep img.code os hw (u.put c t') y' w ∧ LikeS (v.put c t') w ∧ SameEv (img := img) y y' :=
    fun h1 h2 => ⟨y, _, h1, h2, Or.inl rfl⟩
  cases h with
  | exec h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      exact like (.exec (at_ rfl h1) h2 h3 h4 h5 h6 h7 h8 h9 h10)
        ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | drain h1 h2 =>
      exact like (.drain (at_ rfl h1) h2) ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @call k r th ps h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ha =>
      refine like (.call (at_ rfl h1) h2 h3 h4 (fun h => ⟨(h5 h).1, fun j hj hj' => (h5 h).2 j ?_ fun j' h' => ?_⟩)
        h6 h7 h8 h9 h10 h11 fun j hj => ?_) ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      · rw [← put_none (t' := t') hc]; exact hj
      · rw [← put_some (t' := t') hc]; exact hj' j' h'
      · have h12 := ha j hj
        by_cases h13 : j = c
        · subst h13
          rw [hc] at h12
          exact absurd (hd.symm.trans h12) Bool.false_ne_true
        · rw [put_ne h13]; exact h12
      · have kc : k ≠ c := ne rfl
        funext j
        show (if j = k then _ else match os.spawn u.hist (th.reg .rax) th.args with
            | some (entry, sp) => if ((u.put c t').threads j).isNone ∧ (∀ j', j' < j →
                ((u.put c t').threads j').isSome) then _ else (u.put c t').threads j
            | none => (u.put c t').threads j) =
          if j = c then some t' else if j = k then _ else match os.spawn u.hist (th.reg .rax) th.args with
            | some (entry, sp) => if (u.threads j).isNone ∧ (∀ j', j' < j → (u.threads j').isSome) then _
                else u.threads j
            | none => u.threads j
        by_cases h12 : j = c
        · subst h12
          rw [if_neg kc.symm, if_pos rfl]
          split
          · rw [if_neg fun h => by rw [put_eq] at h; cases h.1]; exact put_eq
          · exact put_eq
        · rw [if_neg h12]
          by_cases h13 : j = k
          · rw [if_pos h13, if_pos h13]
          · rw [if_neg h13, if_neg h13]
            split
            · simp only [put_some hc, put_none hc, put_ne h12]
            · exact put_ne h12
      · show (callState os hw (u.put c t') k th r ps).mem = (callState os hw u k th r ps).mem
        rw [callState_mem, callState_mem]; rfl
      · exact stopped_put hc hd hd'
  | flush h1 h2 h3 h4 h5 h6 =>
      exact like (.flush (at_ rfl h1) h2 h3 h4 h5 h6)
        ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | evict => exact like .evict ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | crash => cases he
  | crashWarm => cases he
  | trap => cases he
  | splitTrap => cases he
  | udTrap => cases he
  | memTrap => cases he
  | @spec k th sc obs h1 h2 h3 h4 h5 =>
      obtain ⟨th', h6, h7, h8⟩ : ∃ th', (u.put c t').threads k = some th' ∧ th'.done = false ∧ th'.blocked = false := by
        by_cases h6 : k = c
        · exact ⟨t', h6 ▸ put_eq, hd', hb'⟩
        · exact ⟨th, (put_ne h6).trans h1, h2, h3⟩
      exact ⟨.spec k [] [], _, .spec h6 h7 h8 (Or.inl (.stop _ _)) h5,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨k, sc, obs, [], [], rfl, rfl⟩)⟩
  | outside h1 => exact like (.outside h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | outsideRead => exact like .outsideRead ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sampled h1 h2 h3 h4 =>
      obtain ⟨src', v', h5, h6⟩ := sampled_again (s' := u.put c t') h29
        (SStep.sampled (code := img.code) (os := os) h1 h2 h3 h4)
      exact ⟨_, _, h5, .refl _, Or.inr (Or.inr ⟨_, _, src', v', rfl, rfl, h6⟩)⟩
  | flushDone h1 => exact like (.flushDone h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | evictTorn h1 => exact like (.evictTorn h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | flushTorn h1 h2 => exact like (.flushTorn h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | wait h1 h2 h3 h4 h5 h6 =>
      exact like (.wait (at_ rfl h1) h2 h3 h4 h5 h6)
        ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @outsideOffer k th h1 h2 h3 h4 h5 =>
      by_cases h6 : k = c
      · subst h6
        cases h1.symm.trans hc
        exact absurd (Option.some.inj (hi.symm.trans h3)) hsys
      · exact like (.outsideOffer ((put_ne h6).trans h1) h2 h3 h4 h5)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | stopNow h1 h2 h3 h4 h5 =>
      exact like (.stopNow (at_ rfl h1) h2 h3 h4 h5) ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | clockJump h1 => exact like (.clockJump h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | undRead h1 => exact like (.undRead h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | copyOut h1 h2 => exact like (.copyOut h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | physObs h1 h2 => exact like (.physObs h1 h2) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | giveWin => exact like .giveWin ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | aliasPage h1 h2 h3 h4 h5 =>
      exact like (.aliasPage h1 h2 h3 h4 h5) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | miss h1 h2 h3 h4 h5 =>
      exact like (.miss (at_ rfl h1) h2 h3 h4 h5)
        ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | intr h1 h2 h3 h4 h5 h6 h7 =>
      exact like (.intr (at_ rfl h1) h2 h3 h4 h5 h6 h7)
        ⟨put_comm (ne rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | hwFlip h1 => exact like (.hwFlip h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | fork h1 => exact like (.fork h1) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | fault => cases hr
  | glitch => cases hr
  | glitchPc => cases hr
  | undWrite => cases hr
  | undSet => cases hr
  | undRip => cases hr
  | undRegRead => cases hr
  | undFlagsRead => cases hr
  | undFlagsSet => cases hr
  | physObsCF => cases hr
  | resetDev => cases hr
  | restore => cases hr

end Gabbro.Core.S
