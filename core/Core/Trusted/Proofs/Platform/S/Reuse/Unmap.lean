module

public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps
public import Core.Trusted.Platform.S.Live
public import Core.Trusted.Proofs.Platform.S.Whole.Stands

/-!
  Giving a mapping back to the host. After the unmap the range is as if it had never been mapped: the host may map
  there again (`map_unmap_mapped`), and an access to it traps (`unmapped_access_traps`); a refused unmap, or a host that
  answers and unmaps nothing, leaves it mapped (`unmap_refused_keeps`, `unmap_ignored_keeps`). In a memory-safe run an
  access after the unmap lies in a region allocated after it (`access_after_unmap`), and no unmap comes before the
  regions in its range have ended (`unmap_of_live_region_refused`). The clause is satisfiable (`unmap_erfuellbar`).
  Another thread may map the range again without a word to the one that gave it back: what the first did there happens
  before what the second does (`unmap_before_remap`, `reused_range_ordered`), since the unmap leaves no store of its
  thread on its way (`unmap_drains`), and an atomic store there before the unmap orders no load of the fresh zero after
  the new mapping (`mapping_writes`).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What a call that maps nothing leaves mapped. -/
theorem callState_mapped {os : Os} {hw : SHw} {s : SState} {k r : Nat} {t : Thread} {ps : List Pending}
    (hm : os.maps (t.reg .rax) t.args r = none) : (callState os hw s k t r ps).mapped =
      ((os.unmaps (t.reg .rax) t.args).filter fun _ => r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim
        s.mapped s.mapped.erase := by
  show (match os.maps (t.reg .rax) t.args r with
    | some (a, len) => (a, len) :: s.mapped
    | none => ((os.unmaps (t.reg .rax) t.args).filter fun _ => r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim
      s.mapped s.mapped.erase) = _
  rw [hm]

/-- An unmap answered with zero takes its mapping out, on a host that does what it says. -/
theorem unmap_erases {os : Os} {hw : SHw} {s : SState} {k : Nat} {t : Thread} {ps : List Pending} {p : Nat × Nat}
    (hm : os.maps (t.reg .rax) t.args 0 = none) (hu : os.unmaps (t.reg .rax) t.args = some p)
    (hl : os.leavesMapped (t.reg .rax) t.args = false) :
    (callState os hw s k t 0 ps).mapped = s.mapped.erase p := by
  rw [callState_mapped hm, hu, hl]
  rfl

/-- A refused unmap changes no mapping. -/
theorem unmap_refused_keeps {os : Os} {hw : SHw} {s : SState} {k r : Nat} {t : Thread} {ps : List Pending}
    (hm : os.maps (t.reg .rax) t.args r = none) (hr : r ≠ 0) : (callState os hw s k t r ps).mapped = s.mapped := by
  rw [callState_mapped hm]
  cases os.unmaps (t.reg .rax) t.args with
  | none => rfl
  | some q =>
    show Option.elim (if decide (r = 0 ∧ _) = true then some q else none) _ _ = _
    have hf : ¬ (decide (r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false) = true) := by
      rw [decide_eq_true_eq]; exact fun h => hr h.1
    rw [if_neg hf]
    rfl

/-- A host that answers an unmap and unmaps nothing keeps the range mapped, and so maps nothing else there. -/
theorem unmap_ignored_keeps {os : Os} {hw : SHw} {s : SState} {k r : Nat} {t : Thread} {ps : List Pending}
    (hm : os.maps (t.reg .rax) t.args r = none) (hl : os.leavesMapped (t.reg .rax) t.args = true) :
    (callState os hw s k t r ps).mapped = s.mapped := by
  rw [callState_mapped hm, hl]
  cases os.unmaps (t.reg .rax) t.args with
  | none => rfl
  | some q =>
    show Option.elim (if decide (r = 0 ∧ true = false) = true then some q else none) _ _ = _
    have hf : ¬ (decide (r = 0 ∧ true = false) = true) := by
      rw [decide_eq_true_eq]; exact fun h => Bool.noConfusion h.2
    rw [if_neg hf]
    rfl

/-- An unmap answered with zero leaves no store of its thread on its way to memory, whatever the host did. -/
theorem unmap_drains {os : Os} {hw : SHw} {s : SState} {k : Nat} {t : Thread} {ps : List Pending}
    (hu : (os.unmaps (t.reg .rax) t.args).isSome = true) :
    ((callState os hw s k t 0 ps).threads k).map Thread.buf = some [] := by
  have hd : ((os.maps (t.reg .rax) t.args 0).isSome || ((os.unmaps (t.reg .rax) t.args).isSome && (0 : Nat) == 0)) = true := by
    rw [hu]; exact Bool.or_true _
  show Option.map Thread.buf (if k = k then some _ else _) = _
  rw [if_pos rfl]
  show some (if _ = true then [] else _) = some []
  rw [if_pos hd]

/-- A mapping and its unmap leave the mapped ranges as they were, so a program may allocate and free without end. -/
theorem map_unmap_mapped {os : Os} {hw : SHw} {s : SState} {k k' r : Nat} {t t' : Thread} {ps ps' : List Pending}
    {p : Nat × Nat} (h : os.maps (t.reg .rax) t.args r = some p) (hm : os.maps (t'.reg .rax) t'.args 0 = none)
    (hu : os.unmaps (t'.reg .rax) t'.args = some p) (hl : os.leavesMapped (t'.reg .rax) t'.args = false) :
    (callState os hw (callState os hw s k t r ps) k' t' 0 ps').mapped = s.mapped := by
  rw [unmap_erases hm hu hl]
  have h1 : (callState os hw s k t r ps).mapped = p :: s.mapped := by
    show (match os.maps (t.reg .rax) t.args r with
      | some (a, len) => (a, len) :: s.mapped
      | none => ((os.unmaps (t.reg .rax) t.args).filter fun _ =>
          r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim s.mapped s.mapped.erase) = _
    rw [h]
  rw [h1, List.erase_cons_head]

/-- After the unmap no byte of the range is present, when the other mapped ranges lie apart from it: an access there
    traps (`SStep.memTrap`). -/
theorem unmapped_access_traps {os : Os} {hw : SHw} {s : SState} {k : Nat} {t : Thread} {ps : List Pending} {p : Nat × Nat}
    (hm : os.maps (t.reg .rax) t.args 0 = none) (hu : os.unmaps (t.reg .rax) t.args = some p)
    (hl : os.leavesMapped (t.reg .rax) t.args = false)
    (hd : ∀ q ∈ s.mapped.erase p, p.1 + p.2 ≤ q.1 ∨ q.1 + q.2 ≤ p.1) {a : Nat} (h1 : p.1 ≤ a) (h2 : a < p.1 + p.2) :
    badAddr (callState os hw s k t 0 ps) a := by
  refine .inr ?_
  rintro ⟨b, len, hq, h3, h4⟩
  rw [unmap_erases hm hu hl] at hq
  rcases hd _ hq with h | h
  · have h' : p.1 + p.2 ≤ b := h
    omega
  · have h' : b + len ≤ p.1 := h
    omega

section
variable {tr : STrace} {img : SImage}

/-- In a memory-safe run an access to a range unmapped before it lies in a region allocated after the unmap, or is work
    on a lock, whose words are never unmapped (`OnLock`). -/
theorem access_after_unmap (hM : MemSafe tr img) {u i : Nat} {p : Nat × Nat} {x : SAccess} (hu : Unmaps tr img u p)
    (hx : tr.access img i = some x) (hui : u < i) (h1 : p.1 < x.addr + 8) (h2 : x.addr < p.1 + p.2) :
    (∃ c base size label, u < c ∧ Allocates tr img c base size label ∧ base ≤ x.addr ∧ x.addr + 8 ≤ base + size ∧
      Mapped tr img c) ∨ OnLock tr img i x := by
  obtain ⟨s, k, n, args, ps, hc, hp⟩ := hu
  obtain ⟨-, -, -, -, hun, -, hacc, -⟩ := hM
  have late : ∀ {c base size label}, Allocates tr img c base size label → base ≤ x.addr → x.addr + 8 ≤ base + size →
      Stands tr img c base i → u < c := fun {c base size label} hA h3 h4 hs => by
    by_contra hcu
    obtain ⟨f, hf, hfu⟩ := (hun u s k n args 0 ps p.1 p.2 hc hp).2.2 c base size label hA (by omega)
      (fun ⟨m, q, h5, h6, h7⟩ => hs.calm ⟨m, q, h5, by omega, h7⟩) (by omega) (by omega)
    have := shb_lt hfu
    rcases hs.kept f hf with h | h
    · omega
    · have := shb_lt h
      omega
  rcases hacc i x hx with ⟨c, base, size, label, hA, h3, h4, hlive, hmap, -⟩ | h | h
  · exact .inl ⟨c, base, size, label, late hA h3 h4 (hlive.stands hA), hA, h3, h4, hmap⟩
  · exact .inr h
  · obtain ⟨c, base, size, label, hA, h3, h4, hmap, hs⟩ := h.stands
    exact .inl ⟨c, base, size, label, late hA h3 h4 hs, hA, h3, h4, hmap⟩

/-- No memory-safe run unmaps a range in which a region is live. -/
theorem unmap_of_live_region_refused (hM : MemSafe tr img) {u c base size label : Nat} {s : SState} {k n r : Nat}
    {args : List Nat} {ps : List Pending} {p : Nat × Nat} (hc : tr[u]? = some (s, SEv.call k n args r ps))
    (hp : img.io.unmaps n args = some p) (hA : Allocates tr img c base size label) (hl : LiveAt tr img c u)
    (h1 : base < p.1 + p.2) (h2 : p.1 < base + size) : False := by
  obtain ⟨-, -, -, -, hun, -⟩ := hM
  obtain ⟨b', s', l', hA', hcu, hnc, hend⟩ := hl
  obtain ⟨f, ⟨hcf, hE, hno⟩, hfu⟩ := (hun u s k n args r ps p.1 p.2 hc hp).2.2 c base size label hA
    (Nat.le_of_lt (shb_lt hcu)) hnc h1 h2
  have hbb : b' = base := by
    obtain ⟨_, _, _, e1⟩ := hA
    obtain ⟨_, _, _, e2⟩ := hA'
    rw [e1] at e2
    injection e2 with e2
    injection e2 with e2
    exact e2.symm
  subst hbb
  have hf := shb_lt hfu
  rcases hend f hcf (hE.elim (fun h => .inl ⟨_, h⟩) fun h => .inr (.inr h)) hno with h | h
  · omega
  · have := shb_lt h
    omega

/-- An unmap answered with zero happens before every later mapping over its range in the same start, by whatever
    thread. -/
theorem unmap_before_remap {u m : Nat} {p : Nat × Nat} (hu : Unmaps tr img u p) {s : SState} {k n r : Nat}
    {args : List Nat} {ps : List Pending} {q : Nat × Nat} (hm : tr[m]? = some (s, SEv.call k n args r ps))
    (hq : img.io.maps n args r = some q) (hum : u < m) (h1 : p.1 < q.1 + q.2) (h2 : q.1 < p.1 + p.2)
    (hnc : ¬ CrashBetween tr u m) : SHb tr img u m := by
  obtain ⟨s', k', n', args', ps', hc, hp⟩ := hu
  exact .sync ⟨hum, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨s', k', n', args', ps', p, s, k, n, args, r, ps, q, hc, hp, hm, hq, h1, h2, hnc⟩))))))))⟩

/-- One thread uses a range and gives it back, another maps it again and uses it, and the two never synchronise: what the
    first did (`i`, before the end `f` of its region) happens before what the second does (`j`, after its allocation `c`),
    so the two race nowhere. -/
theorem reused_range_ordered {i f u m c j : Nat} {p : Nat × Nat} (h1 : SHb tr img i f) (h2 : SHb tr img f u)
    (hu : Unmaps tr img u p) {s : SState} {k n r : Nat} {args : List Nat} {ps : List Pending} {q : Nat × Nat}
    (hm : tr[m]? = some (s, SEv.call k n args r ps)) (hq : img.io.maps n args r = some q) (hum : u < m)
    (h3 : p.1 < q.1 + q.2) (h4 : q.1 < p.1 + p.2) (hnc : ¬ CrashBetween tr u m) (h5 : SHb tr img m c)
    (h6 : SHb tr img c j) : SHb tr img i j :=
  .trans h1 (.trans h2 (.trans (unmap_before_remap hu hm hq hum h3 h4 hnc) (.trans h5 h6)))

/-- A mapping writes every byte of its range outside the durable region, so no atomic store from before it is what an
    atomic load after it reads there. -/
theorem mapping_writes {m : Nat} {s : SState} {k n r : Nat} {args : List Nat} {ps : List Pending} {p : Nat × Nat}
    (hm : tr[m]? = some (s, SEv.call k n args r ps)) (hp : img.io.maps n args r = some p) {a : Nat} (h1 : p.1 ≤ a)
    (h2 : a < p.1 + p.2) (hd : ∀ b l, img.decl.durable = some (b, l) → a < 8 * b ∨ 8 * b + 8 * l ≤ a) :
    tr.WritesMem img m a := by
  refine .inr (.inr (.inr (.inr ⟨s, k, n, args, r, ps, hm, ?_, .inl ⟨p, hp, h1, h2, hd⟩⟩)))
  unfold SysIO.drains
  rw [hp]
  rfl

end

/-- A thread gives its one mapping back. -/
def unmapTrace : STrace :=
  [({ witState 2 with mapped := [(2 ^ 32, 4096)] }, .call 0 10 [2 ^ 32, 4096] 0 [])]

theorem unmapTrace_event {i : Nat} {s : SState} {e : SEv} (h : unmapTrace[i]? = some (s, e)) :
    i = 0 ∧ s.mapped = [(2 ^ 32, 4096)] ∧ e = .call 0 10 [2 ^ 32, 4096] 0 [] := by
  cases i with
  | zero => cases h; exact ⟨rfl, rfl, rfl⟩
  | succ i => cases h

/-- Satisfiable: an unmap of a mapping in which no region lives keeps memory safety. -/
theorem unmap_erfuellbar : ∃ tr img u p, MemSafe tr img ∧ Unmaps tr img u p := by
  have hop : ∀ i, unmapTrace.op witImg i = none := by
    intro i
    cases i <;> rfl
  have halloc : ∀ {c b s l}, ¬ Allocates unmapTrace witImg c b s l := by
    rintro c b s l ⟨_, _, _, h⟩
    rw [hop] at h
    cases h
  have hacc : ∀ i, unmapTrace.access witImg i = none := by
    intro i
    cases i <;> rfl
  have hev : ∀ {i : Nat} {s : SState} {e : SEv}, (∀ n args r ps, e ≠ .call 0 n args r ps) →
      unmapTrace[i]? ≠ some (s, e) := fun he h => he _ _ _ _ (unmapTrace_event h).2.2
  refine ⟨unmapTrace, witImg, 0, (2 ^ 32, 4096), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨_, _, _, _, _, rfl, rfl⟩⟩
  · exact fun c base size label s e k t h => absurd h halloc
  · exact fun c base size label b n h => absurd h halloc
  · intro c c' b n size l k p ly size' l' k' p' ly' hd
    cases (show (none : Option (Nat × Nat)) = some (b, n) from hd)
  · intro j s k n args r ps a len hj hm
    obtain ⟨-, -, h⟩ := unmapTrace_event hj
    cases h
    cases (show (none : Option (Nat × Nat)) = some (a, len) from hm)
  · intro u s k n args r ps a len hj hm
    obtain ⟨-, hs, h⟩ := unmapTrace_event hj
    cases h
    cases (show some ((2 : Nat) ^ 32, 4096) = some (a, len) from hm)
    refine ⟨by rw [hs]; exact List.mem_singleton_self _, ?_, fun c base size label h => absurd h halloc⟩
    intro b m hd
    cases (show (none : Option (Nat × Nat)) = some (b, m) from hd)
  · intro i s k n args r ps a len b m _ _ hd
    cases (show (none : Option (Nat × Nat)) = some (b, m) from hd)
  · intro i a h
    rw [hacc] at h
    cases h
  · intro i s k n args r ps a len hi w hw
    obtain ⟨-, -, h⟩ := unmapTrace_event hi
    cases h
    rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> cases (show (none : Option (Nat × Nat)) = some (a, len) from h1)
  · exact fun i s k a h => (hev (fun _ _ _ _ h => by cases h) h).elim
  · intro f k b _ hend
    unfold EndsRegion at hend
    rw [hop] at hend
    rcases hend with ⟨_, h⟩ | h | h <;> cases h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    on_goal 13 => intro i s e a _ h; rw [hacc] at h; cases h
    on_goal 13 =>
      intro i s e x hi _ vp ps sz hal
      cases i with
      | zero => cases hi; cases hal
      | succ i => cases hi
    all_goals intros; exact hev fun _ _ _ _ h => by cases h

/-! ### Addresses compared by their mapping -/

/-- In a list, the element at `j` is, among those like it, the one with as many before it as before `j`. -/
theorem filter_getElem?_take {α : Type} (q : α → Bool) (l : List α) {j : Nat} {p : α} (h : l[j]? = some p)
    (hq : q p = true) : (l.filter q)[((l.take j).filter q).length]? = some p := by
  induction l generalizing j with
  | nil => cases h
  | cons x l ih =>
    cases j with
    | zero =>
      cases h
      rw [List.filter_cons, if_pos hq]
      rfl
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [List.take_succ_cons, List.filter_cons, List.filter_cons]
      by_cases hx : q x = true
      · rw [if_pos hx, if_pos hx, List.length_cons, List.getElem?_cons_succ]
        exact ih h
      · rw [if_neg hx, if_neg hx]
        exact ih h

/-- Compared with the run itself, every address is where it is. -/
theorem placed_self (img : SImage) (tr : STrace) (n a : Nat) {i : Nat} (hi : i ≤ tr.length) :
    placed img tr tr n i a = a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
  have happ : ∃ r, mappedRanges img tr n tr.length = mappedRanges img tr n i ++ r := by
    unfold mappedRanges
    rw [hd, List.range_add, List.filterMap_append]
    exact ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := happ
  unfold placed
  generalize mappedRanges img tr n i = rs at hr ⊢
  rw [hr]
  dsimp only
  cases hf : (List.range rs.length).reverse.findSome? _ with
  | none => rfl
  | some b =>
    obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hf
    cases hp : rs[j]? with
    | none => rw [hp] at hj; cases hj
    | some p =>
      rw [hp, Option.bind_some] at hj
      split at hj
      · rename_i hc
        have hlt : j < rs.length := (List.getElem?_eq_some_iff.mp hp).1
        have h1 := filter_getElem?_take (fun x => x.1 == p.1) (rs ++ r) (j := j) (p := p)
          (by rw [List.getElem?_append_left hlt]; exact hp) (beq_self_eq_true _)
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at h1
        rw [h1] at hj
        have h2 : p.2.1 + (a - p.2.1) = b := Option.some.inj hj
        show b = a
        omega
      · cases hj

end Gabbro.Core.S
