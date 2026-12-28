module

public import Core.Trusted.Proofs.Platform.S.Whole.Buffered
public import Core.Trusted.Proofs.Platform.S.Whole.Stands

/-
  The clauses of memory safety over S by name, and the memory that is mapped at a step: a mapping stays mapped until a
  call gives it back or a crash ends the start (`SRun.still_mapped`, `SRun.still_loaded`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

/-- No new mapping overlaps one that is still mapped. -/
theorem MemSafe.mapsApart (h : MemSafe tr img) {j : Nat} {s : SState} {k n r a len : Nat} {args : List Nat}
    {ps : List Pending} (hj : tr[j]? = some (s, SEv.call k n args r ps)) (hm : img.io.maps n args r = some (a, len)) :
    ∀ q ∈ s.mapped, a + len ≤ q.1 ∨ q.1 + q.2 ≤ a :=
  h.2.2.2.1 j s k n args r ps a len hj hm

/-- Every region in memory an unmap gives back has ended before it. -/
theorem MemSafe.unmapEnds (h : MemSafe tr img) {u c base size label : Nat} {p : Nat × Nat} (hu : Unmaps tr img u p)
    (hc : Allocates tr img c base size label) (h1 : c ≤ u) (h2 : ¬ CrashBetween tr c u) (h3 : base < p.1 + p.2)
    (h4 : p.1 < base + size) : ∃ f, c < f ∧ EndsRegion tr img f base ∧ SHb tr img f u ∧
      ∀ m s' l', c < m → m < f → ¬ Allocates tr img m base s' l' := by
  obtain ⟨s, k, n, args, ps, h5, h6⟩ := hu
  obtain ⟨f, ⟨h7, h8, h9⟩, h10⟩ := (h.2.2.2.2.1 u s k n args 0 ps p.1 p.2 h5 h6).2.2 c base size label hc h1 h2 h3 h4
  exact ⟨f, h7, h8.elim (fun h => Or.inl ⟨_, h⟩) fun h => Or.inr (Or.inr h), h10, h9⟩

/-- Every access but a locked one and the wipe of a revoked region lies in a live, mapped region. -/
theorem MemSafe.accessLive (h : MemSafe tr img) {i : Nat} {a : SAccess} (ha : tr.access img i = some a)
    (hl : a.locked = false) (hw : ¬ Wipes tr img i a) :
    ∃ c base size label, Allocates tr img c base size label ∧ base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧
      LiveAt tr img c i ∧ Mapped tr img c ∧ HoldsWith tr img a.thread base i a.writes :=
  (h.2.2.2.2.2.2.1 i a ha).resolve_right fun h' =>
    h'.elim (fun h' => Bool.false_ne_true (hl.symm.trans h'.1)) hw

/-- Every access but a locked one lies in memory that is still its region's. -/
theorem MemSafe.accessStands (h : MemSafe tr img) {i : Nat} {a : SAccess} (ha : tr.access img i = some a)
    (hl : a.locked = false) : ∃ c base size label, Allocates tr img c base size label ∧ base ≤ a.addr ∧
      a.addr + 8 ≤ base + size ∧ Stands tr img c base i := by
  by_cases hw : Wipes tr img i a
  · obtain ⟨c, b, s, l, h1, h2, h3, -, h4⟩ := hw.stands
    exact ⟨c, b, s, l, h1, h2, h3, h4⟩
  · obtain ⟨c, b, s, l, h1, h2, h3, h4, -⟩ := h.accessLive ha hl hw
    exact ⟨c, b, s, l, h1, h2, h3, h4.stands h1⟩

/-- No undeclared party touches the state of the run. -/
structure Untouched (tr : STrace) : Prop where
  write : ∀ (i : Nat) (s : SState) party a v, tr[i]? ≠ some (s, SEv.undWrite party a v)
  read : ∀ (i : Nat) (s : SState) party a, tr[i]? ≠ some (s, SEv.undRead party a)
  set : ∀ (i : Nat) (s : SState) k r v, tr[i]? ≠ some (s, SEv.undSet k r v)
  rip : ∀ (i : Nat) (s : SState) k npc, tr[i]? ≠ some (s, SEv.undRip k npc)
  regRead : ∀ (i : Nat) (s : SState) k r v, tr[i]? ≠ some (s, SEv.undRegRead k r v)
  flagsRead : ∀ (i : Nat) (s : SState) k v, tr[i]? ≠ some (s, SEv.undFlagsRead k v)
  flagsSet : ∀ (i : Nat) (s : SState) k v, tr[i]? ≠ some (s, SEv.undFlagsSet k v)
  flow : ∀ (i : Nat) (s : SState) k rip nxt, tr[i]? ≠ some (s, SEv.physObsCF k rip nxt)

theorem MemSafe.untouched (h : MemSafe tr img) : Untouched tr := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4, -, -, h5, h6, h7, h8, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- A step but a crash, a restored state and the unmap of the range leaves a mapped range mapped. -/
theorem SStep.keeps_mapped {u v : SState} {e : SEv} {p : Nat × Nat} (h : SStep img.code os hw u e v)
    (hr : e ≠ .restore) (hc : e ≠ .crash) (hp : p ∈ u.mapped)
    (hu : ∀ k n args ps, e = .call k n args 0 ps → os.unmaps n args ≠ some p) : p ∈ v.mapped := by
  cases h with
  | @call k r t ps =>
      show p ∈ (match os.maps (t.reg .rax) t.args r with
        | some (a, len) => (a, len) :: u.mapped
        | none => ((os.unmaps (t.reg .rax) t.args).filter fun _ => r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim
          u.mapped u.mapped.erase)
      split
      · exact List.mem_cons_of_mem _ hp
      · cases h1 : (os.unmaps (t.reg .rax) t.args).filter fun _ =>
            r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false with
        | none => exact hp
        | some q =>
            obtain ⟨h2, h3⟩ := Option.filter_eq_some_iff.mp h1
            have h4 : r = 0 := ((@decide_eq_true_iff _ (_)).mp h3).1
            subst h4
            exact (List.mem_erase_of_ne fun h => hu _ _ _ _ rfl (by rw [h2, h])).mpr hp
  | crash => exact (hc rfl).elim
  | restore => exact (hr rfl).elim
  | _ => exact hp

/-- A mapping call leaves the range it answers mapped. -/
theorem SStep.maps {u v : SState} {k n r : Nat} {args : List Nat} {ps : List Pending} {p : Nat × Nat}
    (h : SStep img.code os hw u (.call k n args r ps) v) (hm : os.maps n args r = some p) : p ∈ v.mapped := by
  cases h with
  | @call _ _ t =>
      show p ∈ (match os.maps (t.reg .rax) t.args r with
        | some (a, len) => (a, len) :: u.mapped
        | none => ((os.unmaps (t.reg .rax) t.args).filter fun _ => r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim
          u.mapped u.mapped.erase)
      rw [hm]
      exact List.mem_cons_self

theorem SStep.crash_mapped {u v : SState} (h : SStep img.code os hw u .crash v) : v.mapped = os.loaded := by
  cases h; rfl

/-- What a call mapped at `m` is mapped at `n`, with no crash and no unmap of it between the two. -/
theorem SRun.still_mapped {t : SState} (h : SRun img os hw (SState.start os) tr t)
    (hr : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore))
    (hun : ∀ n args p, os.unmaps n args = some p → img.io.unmaps n args = some p) {m k n r : Nat} {args : List Nat}
    {ps : List Pending} {p : Nat × Nat} {u : SState} (hm : tr[m]? = some (u, SEv.call k n args r ps))
    (hp : os.maps n args r = some p) : ∀ (j : Nat) {s : SState} {e : SEv}, tr[j]? = some (s, e) → m < j →
      ¬ CrashBetween tr m j → (∀ i, m < i → i < j → ¬ Unmaps tr img i p) → p ∈ s.mapped := by
  intro j
  induction j with
  | zero => intro s e _ h1; exact absurd h1 (Nat.not_lt_zero _)
  | succ j ih =>
      intro s e hj h1 h2 h3
      obtain ⟨⟨s', e'⟩, h4⟩ : ∃ z, tr[j]? = some z :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hj).1)⟩
      obtain ⟨v, h5, h6⟩ := h.at_ h4
      rw [h6 _ _ hj]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h7 | rfl
      · refine h5.keeps_mapped (fun h => hr j s' (h ▸ h4)) (fun h => h2 ⟨j, s', h7, Nat.lt_succ_self _, h ▸ h4⟩)
          (ih h4 h7 (fun ⟨d, sd, d1, d2, d3⟩ => h2 ⟨d, sd, d1, Nat.lt_succ_of_lt d2, d3⟩)
            fun i i1 i2 => h3 i i1 (Nat.lt_succ_of_lt i2)) fun k' n' args' ps' h8 h9 => ?_
        exact h3 j h7 (Nat.lt_succ_self _) ⟨s', k', n', args', ps', h8 ▸ h4, hun _ _ _ h9⟩
      · cases hm.symm.trans h4
        exact h5.maps hp

/-- What the loader mapped is mapped at `j`, where no call of the same start gave it back. -/
theorem SRun.still_loaded {t : SState} (h : SRun img os hw (SState.start os) tr t)
    (hr : ∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore))
    (hun : ∀ n args p, os.unmaps n args = some p → img.io.unmaps n args = some p) {p : Nat × Nat}
    (hp : p ∈ os.loaded) : ∀ (j : Nat) {s : SState} {e : SEv}, tr[j]? = some (s, e) →
      (∀ i, i < j → Unmaps tr img i p → CrashBetween tr i j) → p ∈ s.mapped := by
  intro j
  induction j with
  | zero => intro s e h0 _; rw [h.head h0]; exact hp
  | succ j ih =>
      intro s e hj h1
      obtain ⟨⟨s', e'⟩, h4⟩ : ∃ z, tr[j]? = some z :=
        ⟨_, List.getElem?_eq_getElem (Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hj).1)⟩
      obtain ⟨v, h5, h6⟩ := h.at_ h4
      rw [h6 _ _ hj]
      by_cases hc : e' = .crash
      · subst hc; rw [h5.crash_mapped]; exact hp
      · refine h5.keeps_mapped (fun h => hr j s' (h ▸ h4)) hc (ih h4 fun i i1 i2 => ?_) fun k' n' args' ps' h8 h9 => ?_
        · obtain ⟨d, sd, d1, d2, d3⟩ := h1 i (Nat.lt_succ_of_lt i1) i2
          refine ⟨d, sd, d1, ?_, d3⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ d2) with h | rfl
          · exact h
          · cases d3.symm.trans h4; exact (hc rfl).elim
        · obtain ⟨d, sd, d1, d2, -⟩ := h1 j (Nat.lt_succ_self _) ⟨s', k', n', args', ps', h8 ▸ h4, hun _ _ _ h9⟩
          exact absurd (Nat.le_of_lt_succ d2) (Nat.not_le_of_lt d1)

end Gabbro.Core.S
