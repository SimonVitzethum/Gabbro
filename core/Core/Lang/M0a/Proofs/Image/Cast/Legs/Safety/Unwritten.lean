module

public import Core.Lang.M0a.Proofs.Image.Several.Next
public import Core.Lang.M0a.Proofs.Image.Several.Sight
public import Core.Lang.M0a.Proofs.Image.Run.Thread

/-
  A byte of memory that is zero, with no store of it on its way (`Unwritten`): so every start begins, a call that maps
  memory makes its bytes so, and a step that writes none of them leaves them so.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

open Gabbro.Core.Lang.M0a.OnS (drainAll_fst)

/-- The byte is zero in memory, and no thread has buffered a store of it. -/
def Unwritten (s : SState) (b : Nat) : Prop :=
  s.mem b = 0 ∧ ∀ k, ∀ p ∈ bufOf s k, ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length)

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {b k n : Nat} {s s' : SState} {t t' : Thread} {e : SEv}

/-- Every thread sees a zero there. -/
theorem Unwritten.view (h : Unwritten s b) (ht : s.threads k = some t) : t.view s.mem b = 0 :=
  (fold_apart fun p hp => h.2 k p (by rw [bufOf_some ht]; exact hp)).trans h.1

theorem bufOf_same (h : s'.threads k = s.threads k) : bufOf s' k = bufOf s k := by rw [bufOf, h, bufOf]

/-- A thread that is changed at `k` alone has the buffer it gets, and each other one what it had. -/
theorem buf_upd {j : Nat} {p : Pending} (h1 : s'.threads = fun j => if j = k then some t' else s.threads j)
    (hp : p ∈ bufOf s' j) : j = k ∧ p ∈ t'.buf ∨ p ∈ bufOf s j := by
  by_cases hj : j = k
  · subst hj
    rw [bufOf_upd h1] at hp
    exact .inl ⟨rfl, hp⟩
  · rw [bufOf_same (s := s) (s' := s') (by rw [h1]; exact if_neg hj)] at hp
    exact .inr hp

/-- A call leaves in the buffers nothing new. -/
theorem call_buf (ht : s.threads k = some t) {j r : Nat} {p : Pending}
    (hp : p ∈ bufOf (callState os hw s k t r []) j) : p ∈ bufOf s j := by
  by_cases hj : j = k
  · subst hj
    rw [bufOf_some (s := callState os hw s j t r []) (if_pos rfl)] at hp
    dsimp only at hp
    split at hp
    · cases hp
    · rw [show wordPendings [] = [] from rfl, List.append_nil] at hp
      rw [bufOf_some ht]
      exact hp
  · have h1 : (callState os hw s k t r []).threads j = (match os.spawn s.hist (t.reg .rax) t.args with
        | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
            some ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
              os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, (entry, t.args.getD 2 0), false⟩
          else s.threads j
        | none => s.threads j) := if_neg hj
    split at h1
    · split at h1
      · rw [bufOf_some h1] at hp
        cases hp
      · rwa [bufOf_same h1] at hp
    · rwa [bufOf_same h1] at hp

/-- The access of an instruction. -/
theorem access_at {i : SInstr} (hn : tr[n]? = some (s, .exec k t.rip)) (ht : s.threads k = some t)
    (hi : img.code t.rip = some i) : tr.access img n = match i with
      | .load _ o => some ⟨k, t.addr o, false, 0, false, isAtomicMark (img.ann t.rip) && t.addr o % 8 == 0⟩
      | .store o r => some ⟨k, t.addr o, true, t.reg r, false, isAtomicMark (img.ann t.rip) && t.addr o % 8 == 0⟩
      | .locked l o r => some ⟨k, t.addr o, true, l.put (read64 s.mem (t.addr o)) (t.reg r) (t.reg .rax), true, true⟩
      | _ => none := by
  have acc : tr.access img n = match img.code t.rip with
      | some (.load _ o) => some ⟨k, t.addr o, false, 0, false, isAtomicMark (img.ann t.rip) && t.addr o % 8 == 0⟩
      | some (.store o r) => some ⟨k, t.addr o, true, t.reg r, false,
          isAtomicMark (img.ann t.rip) && t.addr o % 8 == 0⟩
      | some (.locked l o r) => some ⟨k, t.addr o, true, l.put (read64 s.mem (t.addr o)) (t.reg r) (t.reg .rax),
          true, true⟩
      | _ => none := by
    rw [STrace.access, hn]
    show (s.threads k).bind _ = _
    rw [ht]
    rfl
  rw [hi] at acc
  rw [acc]
  cases i <;> rfl

/-- **What a thread has in its buffer it had there, or this step is its store.** -/
theorem buf_step (hs : SStep img.code os hw s e s') (he : Tame e) (hn : tr[n]? = some (s, e)) {j : Nat} {p : Pending}
    (hp : p ∈ bufOf s' j) : p ∈ bufOf s j ∨ ∃ x, tr.access img n = some x ∧ x.thread = j ∧ x.locked = false ∧
      x.writes = true ∧ p.addr = x.addr ∧ p.bytes.length = 8 := by
  have keep : ∀ {k t t'}, s.threads k = some t →
      s'.threads = (fun j => if j = k then some t' else s.threads j) → (∀ q ∈ t'.buf, q ∈ t.buf) → p ∈ bufOf s j :=
    fun a1 h2 h1 =>
    (buf_upd h2 hp).elim (fun ⟨h3, h4⟩ => by rw [h3, bufOf_some a1]; exact h1 p h4) id
  cases hs with
  | @exec k t t' i m' a1 a2 a3 a4 a5 a6 =>
    have acc := access_at (img := img) hn a1 a4
    cases a6 with
    | store o c =>
      rcases buf_upd rfl hp with ⟨rfl, h1⟩ | h1
      · rcases List.mem_append.mp h1 with h1 | h1
        · exact .inl (by rw [bufOf_some a1]; exact h1)
        · cases List.mem_singleton.mp h1
          exact .inr ⟨_, acc, rfl, rfl, rfl, rfl, by
            show (bytesOf (t.reg c)).length = 8
            rw [bytesOf, List.length_map, List.length_range]⟩
      · exact .inl h1
    | locked l o r free a7 =>
      refine .inl (keep a1 rfl fun q hq => ?_)
      have h4 : (t.locked l r (read64 s.mem (t.addr o)) free).buf = t.buf := by
        cases l <;> rfl
      rwa [h4] at hq
    | _ => exact .inl (keep a1 rfl fun _ => id)
  | @drain k t p rest a1 a2 => exact .inl (keep a1 rfl fun q hq => by rw [a2]; exact .tail _ hq)
  | @call k r t ps a1 =>
    cases (show ps = [] from he)
    exact .inl (call_buf a1 hp)
  | _ =>
    first
      | exact he.elim
      | exact .inl hp
      | (left
         apply keep
         on_goal 2 => rfl
         · assumption
         · exact fun _ => id)

/-- **A step that writes a byte not leaves it unwritten.** -/
theorem Unwritten.step (h : Unwritten s b) (hs : SStep img.code os hw s e s') (he : Tame e)
    (hn : tr[n]? = some (s, e))
    (hw' : ∀ x, tr.access img n = some x → x.writes = true → ¬ (x.addr ≤ b ∧ b < x.addr + 8)) : Unwritten s' b := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun j p hp => (buf_step hs he hn hp).elim (h2 j p) fun ⟨x, h3, _, _, h4, h5, h6⟩ => by
    rw [h5, h6]
    exact hw' x h3 h4⟩
  cases hs with
  | @exec k t t' i m' a1 a2 a3 a4 a5 a6 =>
    have acc := access_at (img := img) hn a1 a4
    cases a6 with
    | locked l o r free a7 => exact (if_neg (hw' _ acc rfl)).trans h1
    | _ => exact h1
  | @drain k t p rest a1 a2 => exact (apply_apart (h2 k p (by rw [bufOf_some a1, a2]; exact .head _))).trans h1
  | @call k r t ps a1 =>
    cases (show ps = [] from he)
    by_cases h3 : ∃ a len, os.maps (t.reg .rax) t.args r = some (a, len) ∧ a ≤ b ∧ b < a + len
    · obtain ⟨a, len, h3, h4⟩ := h3
      have h5 : (drainAll k [] (drainAll k t.buf s.mem s.stale).1 (drainAll k t.buf s.mem s.stale).2).1 b = 0 := by
        rw [drainAll_fst, drainAll_fst]
        show t.buf.foldl (fun m p => p.apply m) s.mem b = 0
        exact (fold_apart fun p hp => h2 k p (by rw [bufOf_some a1]; exact hp)).trans h1
      rw [callState, h3]
      show (if a ≤ b ∧ b < a + len ∧ _ then 0 else _) = 0
      split
      · rfl
      · exact h5
    · exact (call_mem a1 (fun a len h4 h5 => h3 ⟨a, len, h4, h5⟩) (h2 k)).trans h1
  | _ =>
    first
      | exact he.elim
      | exact h1

/-- **The bytes a call maps are unwritten**, if no store of them is on its way. -/
theorem maps_unwritten {a len r : Nat} {args : List Nat} (hs : SStep img.code os hw s (.call k n args r []) s')
    (hp : os.persistent b = false) (hz : os.zeroesMaps = true) (hm : os.maps n args r = some (a, len))
    (h1 : a ≤ b ∧ b < a + len) (h2 : ∀ k, ∀ p ∈ bufOf s k, ¬ (p.addr ≤ b ∧ b < p.addr + p.bytes.length)) :
    Unwritten s' b := by
  cases hs with
  | call a1 =>
    refine ⟨?_, fun j p hp => h2 j p (call_buf a1 hp)⟩
    rw [callState, hm]
    exact if_pos ⟨h1.1, h1.2, hp, hz⟩

/-- Behind a crash every buffer is empty, and so where a run starts. -/
theorem crash_buf (hs : SStep img.code os hw s .crash s') {p : Pending} : p ∉ bufOf s' k := fun h => by
  cases hs with
  | crash =>
    by_cases hk : k = 0
    · subst hk
      cases h
    · replace h : p ∈ (if k = 0 then some _ else none : Option Thread).elim [] (·.buf) := h
      rw [if_neg hk] at h
      cases h

theorem start_buf {p : Pending} : p ∉ bufOf (SState.start os) k := fun h => by
  by_cases hk : k = 0
  · subst hk
    cases h
  · rw [bufOf, show (SState.start os).threads k = none from if_neg hk] at h
    cases h

/-- Every start begins with every byte unwritten. -/
theorem crash_unwritten (hs : SStep img.code os hw s .crash s') (hp : ∀ x, os.persistent x = false) :
    Unwritten s' b := by
  refine ⟨?_, fun k p h => (crash_buf hs h).elim⟩
  cases hs with
  | crash => exact if_neg (by rw [hp]; exact nofun)

theorem start_unwritten (hp : ∀ x, os.persistent x = false) : Unwritten (SState.start os) b :=
  ⟨if_neg (by rw [hp]; exact nofun), fun _ _ h => (start_buf h).elim⟩

end Gabbro.Core.S.Ledger
