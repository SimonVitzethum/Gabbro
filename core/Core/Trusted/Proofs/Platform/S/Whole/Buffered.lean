module

public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps
public import Core.Trusted.Platform.S.IdealS
public import Core.Trusted.Proofs.Platform.Locked

/-
  Where what the hardware completes on S comes from: every buffered store was put there by an access or a call of its
  thread that S's trace shows, and every pending write-back by a flush of its thread.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw}

/-- The step at every place of a run, and the state after it. -/
theorem SRun.at_ {s t : SState} {tr : STrace} (h : SRun img os hw s tr t) : ∀ {i : Nat} {u : SState} {e : SEv},
    tr[i]? = some (u, e) → ∃ v, SStep img.code os hw u e v ∧ ∀ v' e', tr[i + 1]? = some (v', e') → v' = v := by
  induction h with
  | nil => intro i u e h; cases h
  | @cons s s' s'' e rest h1 h2 ih =>
      intro i u e' h
      cases i with
      | zero =>
          cases h
          refine ⟨_, h1, fun v' e'' h3 => ?_⟩
          cases h2 with
          | nil => cases h3
          | cons h4 h5 => cases h3; rfl
      | succ n => exact ih h

theorem SRun.head {s t : SState} {tr : STrace} (h : SRun img os hw s tr t) {u : SState} {e : SEv}
    (h0 : tr[0]? = some (u, e)) : u = s := by
  cases h with
  | nil => cases h0
  | cons h1 h2 => cases h0; rfl

/-- The step `e` of thread `k` in `u` puts the store `p` into the buffer. -/
def Born (img : SImage) (u : SState) (e : SEv) (k : Nat) (p : Pending) : Prop :=
  (∃ t o r, e = .exec k t.rip ∧ u.threads k = some t ∧ img.code t.rip = some (.store o r) ∧
    p = ⟨t.addr o, bytesOf (t.reg r)⟩) ∨
  ∃ n args r ps, e = .call k n args r ps ∧ p ∈ wordPendings ps

theorem buf_same {s : SState} {k j : Nat} {t t' th : Thread} (ht : s.threads k = some t)
    (h : (if j = k then some t' else s.threads j) = some th) {p : Pending} (hp : p ∈ th.buf)
    (hb : ∀ q ∈ t'.buf, q ∈ t.buf) : ∃ u, s.threads j = some u ∧ p ∈ u.buf := by
  split at h
  · rename_i h1
    cases h
    exact ⟨t, h1 ▸ ht, hb p hp⟩
  · exact ⟨th, h, hp⟩

theorem buf_dead {s : SState} {k j : Nat} {th : Thread}
    (h : ((s.threads j).map fun u => ({ u with
      done := true, buf := if j = k then [] else u.buf, reg := fun _ => 0, flags := cmpFlags 0 0 } : Thread)) = some th)
    {p : Pending} (hp : p ∈ th.buf) : ∃ u, s.threads j = some u ∧ p ∈ u.buf := by
  cases h1 : s.threads j with
  | none => rw [h1] at h; cases h
  | some u =>
      rw [h1] at h
      cases h
      refine ⟨u, rfl, ?_⟩
      have h2 : p ∈ (if j = k then [] else u.buf) := hp
      split at h2
      · cases h2
      · exact h2

/-- Every buffered store after a step was buffered before it, or the step put it there. -/
theorem SStep.buffered {u v : SState} {e : SEv} (h : SStep img.code os hw u e v) (hr : e ≠ .restore) {k : Nat}
    {th : Thread} (hth : v.threads k = some th) {p : Pending} (hp : p ∈ th.buf) :
    (∃ t, u.threads k = some t ∧ p ∈ t.buf) ∨ Born img u e k p := by
  cases h with
  | @exec k₀ t t' i m' h1 _ _ h2 _ h3 _ _ _ _ =>
      have h4 : (if k = k₀ then some t' else u.threads k) = some th := hth
      split at h4
      · rename_i h5
        cases h4
        subst h5
        have keep : (∀ q ∈ th.buf, q ∈ t.buf) → (∃ t, u.threads k = some t ∧ p ∈ t.buf) ∨ Born img u (.exec k t.rip) k
            p :=
          fun h => Or.inl ⟨t, h1, h p hp⟩
        cases h3 with
        | store o r =>
            rcases List.mem_append.mp (show p ∈ t.buf ++ [_] from hp) with h6 | h6
            · exact Or.inl ⟨t, h1, h6⟩
            · exact Or.inr (Or.inl ⟨t, o, r, rfl, h1, h2, List.mem_singleton.mp h6⟩)
        | locked => exact keep fun q h => Thread.locked_buf ▸ h
        | _ => exact keep fun q h => h
      · exact Or.inl ⟨th, h4, hp⟩
  | @drain k₀ t q rest h1 h2 =>
      exact Or.inl (buf_same h1 hth hp fun q h => by rw [h2]; exact List.mem_cons_of_mem _ h)
  | @call k₀ r t ps h1 =>
      have h4 : (if k = k₀ then _ else _) = some th := hth
      split at h4
      · rename_i h5
        cases h4
        subst h5
        have h6 : p ∈ (if ((os.maps (t.reg .rax) t.args r).isSome ||
            ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)) = true then [] else t.buf ++ wordPendings ps) := hp
        split at h6
        · cases h6
        · rcases List.mem_append.mp h6 with h7 | h7
          · exact Or.inl ⟨t, h1, h7⟩
          · exact Or.inr (Or.inr ⟨_, _, _, _, rfl, h7⟩)
      · split at h4
        · split at h4
          · cases h4; cases hp
          · exact Or.inl ⟨th, h4, hp⟩
        · exact Or.inl ⟨th, h4, hp⟩
  | flush h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | crash =>
      have h4 : (if k = 0 then some _ else none) = some th := hth
      split at h4
      · cases h4; cases hp
      · cases h4
  | crashWarm =>
      have h4 : (if k = 0 then some _ else none) = some th := hth
      split at h4
      · cases h4; cases hp
      · cases h4
  | glitch _ _ h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | glitchPc _ _ _ h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | wait h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | stopNow h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | resetDev _ h1 => exact Or.inl (buf_same h1 hth hp fun q h => by cases h)
  | undSet _ _ h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | undRip _ h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | undFlagsSet _ _ h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | intr h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | miss h1 => exact Or.inl (buf_same h1 hth hp fun q h => h)
  | trap => exact Or.inl (buf_dead hth hp)
  | splitTrap => exact Or.inl (buf_dead hth hp)
  | udTrap => exact Or.inl (buf_dead hth hp)
  | memTrap => exact Or.inl (buf_dead hth hp)
  | restore => exact absurd rfl hr
  | _ => exact Or.inl ⟨th, hth, hp⟩

/-- Every write-back pending after a step was pending before it, or the step is the flush that asks for it. -/
theorem SStep.flushes {u v : SState} {e : SEv} (h : SStep img.code os hw u e v) (hr : e ≠ .restore) {k a : Nat}
    (ha : (k, a) ∈ v.flushing) : (k, a) ∈ u.flushing ∨ ∃ b w, e = .flush k b ∧ w < 8 ∧ a = b / 64 * 64 + 8 * w := by
  cases h with
  | flush =>
      rcases List.mem_append.mp (show (k, a) ∈ u.flushing ++ _ from ha) with h | h
      · exact Or.inl h
      · obtain ⟨w, h1, h2⟩ := List.mem_map.mp h
        cases h2
        exact Or.inr ⟨_, w, rfl, List.mem_range.mp h1, rfl⟩
  | crash => cases ha
  | crashWarm => cases ha
  | flushDone => exact Or.inl (List.mem_of_mem_erase ha)
  | flushTorn => exact Or.inl (List.mem_of_mem_erase ha)
  | resetDev => exact Or.inl (List.mem_filter.mp ha).1
  | restore => exact absurd rfl hr
  | _ => exact Or.inl ha

/-- What the trace shows of the instruction a step executes. -/
theorem STrace.access_exec {tr : STrace} {i k : Nat} {s : SState} {t : Thread} {ins : SInstr}
    (hi : tr[i]? = some (s, SEv.exec k t.rip)) (h1 : s.threads k = some t) (h2 : img.code t.rip = some ins) :
    tr.access img i = (match ins with
      | .load _ o => some (⟨k, t.addr o, false, 0, false, isAtomicMark (img.ann t.rip) && t.addr o % 8 == 0⟩ : SAccess)
      | .store o r => some ⟨k, t.addr o, true, t.reg r, false, isAtomicMark (img.ann t.rip) && t.addr o % 8 == 0⟩
      | .locked l o r => some ⟨k, t.addr o, true, l.put (read64 s.mem (t.addr o)) (t.reg r) (t.reg .rax), true, true⟩
      | _ => none) := by
  simp only [STrace.access, hi, h1, h2, Option.bind_some]
  cases ins <;> rfl

/-- An access of an instruction is one the trace's race freedom sees. -/
theorem STrace.access_touches {tr : STrace} {i : Nat} {a : SAccess} (h : tr.access img i = some a) :
    (⟨a.thread, false, a.addr, 8, a.writes && !tr.failed img i, a.atomic⟩ : STouch) ∈ tr.touches img i := by
  have h1 : tr.touches img i = (tr.access img i).toList.map fun a =>
      ⟨a.thread, false, a.addr, 8, a.writes && !tr.failed img i, a.atomic⟩ := by
    unfold STrace.touches
    unfold STrace.access at h
    split
    all_goals first | rfl | (rename_i h2; rw [h2] at h; cases h)
  rw [h1, h]
  exact List.mem_singleton.mpr rfl

theorem wordPendings_inside {ps : List Pending} {p : Pending} (h : p ∈ wordPendings ps) :
    ∃ q ∈ ps, q.addr ≤ p.addr ∧ p.addr + p.bytes.length ≤ q.addr + q.bytes.length := by
  obtain ⟨q, h1, h2⟩ := List.mem_flatMap.mp h
  obtain ⟨i, h3, rfl⟩ := List.mem_map.mp h2
  have h4 : 8 * i ≤ q.bytes.length := by
    have h5 := (Nat.le_div_iff_mul_le (Nat.succ_pos 7)).mp (List.mem_range.mp h3)
    rw [Nat.succ_mul, Nat.mul_comm] at h5
    exact Nat.le_of_succ_le (Nat.le_of_add_le_add_right (b := 7) h5)
  refine ⟨q, h1, Nat.le_add_right _ _, ?_⟩
  show q.addr + 8 * i + ((q.bytes.drop (8 * i)).take 8).length ≤ _
  rw [List.length_take, List.length_drop, Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left (Nat.min_le_right _ _) _).trans
    (Nat.le_of_eq (Nat.add_sub_cancel' h4))) _

/-- A step of thread `k` that the trace shows touches the bytes of the store `p`. -/
def Backed (tr : STrace) (img : SImage) (k : Nat) (p : Pending) : Prop :=
  ∃ i y, y ∈ tr.touches img i ∧ y.outside = false ∧ y.who = k ∧ y.addr ≤ p.addr ∧
    p.addr + p.bytes.length ≤ y.addr + y.len

theorem Born.backed {tr : STrace} {i k : Nat} {u : SState} {e : SEv} {p : Pending} (hi : tr[i]? = some (u, e))
    (h : Born img u e k p) : Backed tr img k p := by
  rcases h with ⟨t, o, r, rfl, h1, h2, rfl⟩ | ⟨n, args, r, ps, rfl, h1⟩
  · have h3 := STrace.access_exec hi h1 h2
    refine ⟨i, _, STrace.access_touches h3, rfl, rfl, Nat.le_refl _, Nat.add_le_add_left ?_ _⟩
    show ((List.range 8).map _).length ≤ 8
    rw [List.length_map, List.length_range]
  · obtain ⟨q, h2, h3, h4⟩ := wordPendings_inside h1
    refine ⟨i, ⟨k, false, q.addr, q.bytes.length, true, false⟩, ?_, rfl, rfl, h3, h4⟩
    unfold STrace.touches
    rw [hi]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨q, h2, rfl⟩)

/-- **Buffered stores come from the trace.** Every store a thread buffers was issued by a step of it. -/
theorem SRun.backed {tr : STrace} {t : SState} (h : SRun img os hw (SState.start os) tr t)
    (hr : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore)) : ∀ (n : Nat) {s : SState} {e : SEv}, tr[n]? =
        some (s, e) →
      ∀ {k : Nat} {th : Thread}, s.threads k = some th → ∀ {p : Pending}, p ∈ th.buf → Backed tr img k p := by
  intro n
  induction n with
  | zero =>
      intro s e h0 k th h1 p h2
      rw [h.head h0] at h1
      have h3 : (if k = 0 then some (Thread.start os.startRegs os.startFlags) else none) = some th := h1
      split at h3
      · cases h3; cases h2
      · cases h3
  | succ n ih =>
      intro s e h0 k th h1 p h2
      have h3 : n < tr.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp h0).1
      obtain ⟨⟨u, e'⟩, h4⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem h3⟩
      obtain ⟨v, h5, h6⟩ := h.at_ h4
      cases h6 _ _ h0
      rcases h5.buffered (fun h => hr n u (h ▸ h4)) h1 h2 with ⟨t', h7, h8⟩ | h7
      · exact ih h4 h7 h8
      · exact h7.backed h4

/-- **Write-backs come from flushes.** Every pending write-back was asked for by a flush of its thread. -/
theorem SRun.flushed {tr : STrace} {t : SState} (h : SRun img os hw (SState.start os) tr t)
    (hr : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore)) : ∀ (n : Nat) {s : SState} {e : SEv}, tr[n]? =
        some (s, e) →
      ∀ {k a : Nat}, (k, a) ∈ s.flushing →
        ∃ (i : Nat) (u : SState) (b w : Nat), tr[i]? = some (u, SEv.flush k b) ∧ w < 8 ∧ a = b / 64 * 64 + 8 * w := by
  intro n
  induction n with
  | zero =>
      intro s e h0 k a h1
      rw [h.head h0] at h1
      cases h1
  | succ n ih =>
      intro s e h0 k a h1
      have h3 : n < tr.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp h0).1
      obtain ⟨⟨u, e'⟩, h4⟩ : ∃ q, tr[n]? = some q := ⟨_, List.getElem?_eq_getElem h3⟩
      obtain ⟨v, h5, h6⟩ := h.at_ h4
      cases h6 _ _ h0
      rcases h5.flushes (fun h => hr n u (h ▸ h4)) h1 with h7 | ⟨b, w, h7, h8, h9⟩
      · exact ih h4 h7
      · exact ⟨n, u, b, w, h7 ▸ h4, h8, h9⟩

end Gabbro.Core.S
