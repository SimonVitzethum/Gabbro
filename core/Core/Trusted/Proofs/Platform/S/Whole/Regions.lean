module

public import Core.Trusted.Proofs.Platform.S.Whole.Units

/-
  Whole units over S against the steps that make and end regions (`SRun.regionsWhole`): an access that stays hidden lies
  in a region its own thread allocated and nobody else ends, and memory is allocated again only after its region was
  freed (`Disjoint`). A plain store into durable memory may stay hidden on S: it fills the store buffer, and what a
  crash leaves changes only where the store drains, which is a visible step (`plain_durable`, `drain_shown`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {os : Os} {hw : SHw} {tr : STrace}

theorem FreesFrom.ends {c f b : Nat} (h : FreesFrom tr img c f b) : EndsRegion tr img f b := by
  rcases h.2.1 with h | h
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr (Or.inr h)

/-- The first end of a region that is live at a step comes after the step, or is the step. -/
theorem LiveAt.first {c i f b s l : Nat} (h : LiveAt tr img c i) (ha : Allocates tr img c b s l)
    (hf : FreesFrom tr img c f b) : i ≤ f := by
  obtain ⟨b', s', l', h1, -, -, h2⟩ := h
  obtain ⟨rfl, -, -⟩ := ha.same h1
  rcases h2 f hf.1 hf.ends hf.2.2 with rfl | h3
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (shb_lt h3)

/-- An access of a step that hides is no locked one and carries no mark. -/
theorem access_hidden {i k rip : Nat} {s v : SState} {acc : SAccess} (hi : tr[i]? = some (s, SEv.exec k rip))
    (hx : SStep img.code os hw s (.exec k rip) v) (hv : SEv.visibleB img (.exec k rip) = false)
    (ha : tr.access img i = some acc) : acc.thread = k ∧ acc.locked = false ∧
      ¬ (img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true) := by
  have hvis : SEv.visibleB img (.exec k rip) = (match img.code rip with
    | some (.xchg ..) => true
    | some (.cmpxchg ..) => true
    | some (.load ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) || isRegionMark (img.ann rip)
    | some (.store ..) => isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) || isRegionMark (img.ann rip)
    | _ => isRegionMark (img.ann rip)) := rfl
  rw [hv] at hvis
  have plain : false = (isAtomicMark (img.ann rip) || isSharedMark (img.ann rip) || isRegionMark (img.ann rip)) →
      ¬ (img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true) := fun h => by
    obtain ⟨h, -⟩ := Bool.or_eq_false_iff.mp h.symm
    obtain ⟨h, h'⟩ := Bool.or_eq_false_iff.mp h
    rintro (h4 | h4)
    · rw [h4] at h'; cases h'
    · rw [h] at h4; cases h4
  unfold STrace.access at ha
  rw [hi] at ha
  cases hx with
  | exec h1 _ _ h2 _ h3 =>
      change (s.threads k).bind _ = _ at ha
      rw [h1] at ha
      rw [h2] at hvis
      rw [Option.bind_some, h2] at ha
      cases h3 with
      | load d o => cases ha; exact ⟨rfl, rfl, plain hvis⟩
      | store o r => cases ha; exact ⟨rfl, rfl, plain hvis⟩
      | xchg o r => cases hvis
      | cmpxchgEq o r => cases hvis
      | cmpxchgNe o r => cases hvis
      | _ => cases ha

/-- **Units are whole against the steps that make and end regions**, out of the guarantees over S. -/
theorem regionsWhole (hm : MemSafe tr img) (hd : Disjoint tr img) (hs : SharedMarked tr img hw)
    (hx : ∀ (i k rip : Nat) (s : SState) (acc : SAccess), tr[i]? = some (s, SEv.exec k rip) →
      SEv.visibleB img (.exec k rip) = false → tr.access img i = some acc → acc.thread = k ∧ acc.locked = false ∧
        ¬ (img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true)) : RegionsWhole img os hw tr := by
  intro i j cr k rip a br sr lr s acc hi hv hacc ha1 ha2 hsh hR hr1 hr2 hj
  obtain ⟨hk, hl, hno⟩ := hx i k rip s acc hi hv hacc
  subst hk
  obtain ⟨cq, bq, sq, lq, hQ, q1, q2, hlive, -, -⟩ := hm.accessLive hacc
  have marks := fun h => hno (hs i acc s _ rip hacc hi hl h)
  have qi : cq < i := by obtain ⟨-, -, -, -, h, -⟩ := id hlive; exact shb_lt h
  have ncr : ∀ d sd, cq < d → d < i → tr[d]? ≠ some (sd, SEv.crash) := fun d sd h h' h'' => by
    obtain ⟨-, -, -, -, -, h3, -⟩ := id hlive; exact h3 ⟨d, sd, h, h', h''⟩
  -- the region of the access was allocated by its thread
  have own : tr.thread cq = some acc.thread := by
    obtain ⟨_, _, _, ho⟩ := id hQ
    obtain ⟨-, -, c, -, h2, -⟩ := region_shown (os := os) (hw := hw) ho rfl
    by_cases h : c = acc.thread
    · rw [h2, h]
    · exact (marks (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨cq, bq, sq, lq, c, hQ, hlive, q1, q2, h, Or.inl h2⟩)))))).elim
  -- a step of its own that makes or ends a region is visible
  have mine : ∀ {m o}, tr.op img m = some o → o.shapes = true → tr.thread m = some acc.thread →
      (i < m ∧ m < j ∨ j < m ∧ m < i) → ∃ (m : Nat) (z : SState × SEv), tr[m]? = some z ∧
        (i < m ∧ m < j ∨ j < m ∧ m < i) ∧
        ((implS img os hw).actor (some (z.2, [])) = some acc.thread ∧ SEv.visibleB img z.2 = true ∨
          (implS img os hw).ends (some (z.2, [])) acc.thread = true) := fun {m o} h1 h2 h3 h4 => by
    obtain ⟨sm, em, c, g1, g2, g3, g4, -⟩ := region_shown (os := os) (hw := hw) h1 h2
    exact ⟨m, _, g1, h4, Or.inl ⟨g3.trans (g2.symm.trans h3), g4⟩⟩
  -- an end of its region after it: its own, or somebody else's after it was stopped
  have ended : ∀ {f}, EndsRegion tr img f bq → (∀ m s l, cq < m → m < f → ¬ Allocates tr img m bq s l) → i < f →
      (f < j ∨ f = j) →
      ∃ (m : Nat) (z : SState × SEv), tr[m]? = some z ∧ (i < m ∧ m < j ∨ j < m ∧ m < i) ∧
        ((implS img os hw).actor (some (z.2, [])) = some acc.thread ∧ SEv.visibleB img z.2 = true ∨
          (implS img os hw).ends (some (z.2, [])) acc.thread = true) := fun {f} h1 h2 h3 h4 => by
    obtain ⟨o, g1, g2⟩ := ends_shapes h1
    obtain ⟨sf, ef, c, g3, g4, -, -, -⟩ := region_shown (os := os) (hw := hw) g1 g2
    by_cases h : c = acc.thread
    · subst h
      rcases h4 with h4 | rfl
      · exact mine g1 g2 g4 (Or.inl ⟨h3, h4⟩)
      · exact (hj g4).elim
    · by_cases h5 : ∃ m s' kk, i < m ∧ m < f ∧ tr[m]? = some (s', SEv.stopNow acc.thread kk)
      · obtain ⟨m, s', kk, h6, h7, h8⟩ := h5
        exact ⟨m, _, h8, Or.inl ⟨h6, by omega⟩, Or.inr (beq_self_eq_true acc.thread)⟩
      · exact (marks (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨cq, bq, sq, lq, c, hQ, hlive, q1, q2, h, Or.inr
          ⟨f, h3, g4, h1, h2, fun m s' kk h6 h7 h8 => h5 ⟨m, s', kk, h6, h7, h8⟩⟩⟩)))))).elim
  have ji : j ≠ i := fun h => hj (by rw [h]; unfold STrace.thread; rw [hi]; rfl)
  have crj : cr ≤ j := by
    rcases hsh with rfl | ⟨⟨-, -, -, -, h, -⟩, -⟩
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (shb_lt h)
  obtain ⟨hd1, -, -, hd4⟩ := hd
  rcases Nat.lt_trichotomy cr cq with hlt | rfl | hlt
  · -- the other region is older: it was freed, or a crash ended it, before this one was made
    have : j < cq := by
      rcases hsh with rfl | ⟨h1, b', s', l', h2, h3⟩
      · exact hlt
      · obtain ⟨rfl, -, -⟩ := hR.same h2
        rcases hd4 cr cq _ _ _ _ _ _ hlt hR hQ (by omega) (by omega) with ⟨d, sd, d1, d2, d3⟩ | ⟨f, f1, f2⟩
        · obtain ⟨-, -, -, -, -, h4, -⟩ := id h1
          rcases Nat.lt_trichotomy d j with h5 | rfl | h5
          · exact (h4 ⟨d, sd, d1, h5, d3⟩).elim
          · obtain ⟨o, g1, g2⟩ := ends_shapes h3
            obtain ⟨sf, ef, c, g3, -, -, -, g4⟩ := region_shown (os := os) (hw := hw) g1 g2
            cases d3.symm.trans g3
            exact (g4 rfl).elim
          · omega
        · exact Nat.lt_of_le_of_lt (h1.first hR f1) (shb_lt f2)
    obtain ⟨_, _, _, ho⟩ := id hQ
    exact mine ho rfl own (Or.inr ⟨this, qi⟩)
  · -- the step makes or ends the region of the access
    rcases hsh with rfl | ⟨h1, b', s', l', h2, h3⟩
    · exact (hj own).elim
    · obtain ⟨rfl, rfl, -⟩ := hQ.same h2
      -- no other region was made there while it was live
      have fresh : ∀ m s l, cr < m → m < j → ¬ Allocates tr img m bq s l := fun m s₁ l₁ m1 m2 m3 => by
        have p1 := (hd1 _ _ _ _ m3).1
        rcases hd4 cr m _ _ _ _ _ _ m1 hQ m3 (by omega) (by omega) with ⟨d, sd, d1, d2, d3⟩ | ⟨f, f1, f2⟩
        · obtain ⟨-, -, -, -, -, h4, -⟩ := id h1
          exact h4 ⟨d, sd, d1, by omega, d3⟩
        · have := h1.first hQ f1
          have := shb_lt f2
          omega
      have h4 : i < j := by
        obtain ⟨b₀, _, _, h5, -, -, h6⟩ := id hlive
        obtain ⟨rfl, -, -⟩ := hQ.same h5
        obtain ⟨-, -, -, -, h8, -⟩ := id h1
        rcases h6 j (shb_lt h8) h3 fresh with h11 | h11
        · exact (ji h11).elim
        · exact shb_lt h11
      exact ended h3 fresh h4 (Or.inr rfl)
  · -- the other region is newer: this one was freed, or a crash ended it, before
    rcases hd4 cq cr _ _ _ _ _ _ hlt hQ hR (by omega) (by omega) with ⟨d, sd, d1, d2, d3⟩ | ⟨f, f1, f2⟩
    · rcases Nat.lt_trichotomy d i with h | rfl | h
      · exact (ncr d sd d1 h d3).elim
      · cases d3.symm.trans hi
      · exact ⟨d, _, d3, Or.inl ⟨h, by omega⟩, Or.inr rfl⟩
    · have h1 := hlive.first hQ f1
      have h2 := shb_lt f2
      rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
      · exact ended f1.ends f1.2.2 h1 (Or.inl (by omega))
      · obtain ⟨o, g1, g2⟩ := ends_shapes f1.ends
        obtain ⟨sf, ef, c, g3, -, -, g4, -⟩ := region_shown (os := os) (hw := hw) g1 g2
        cases g3.symm.trans hi
        rw [hv] at g4; cases g4

/-- An access that hides is an unmarked plain one. -/
theorem SRun.regionsWhole {t : SState} (hr : SRun img os hw (SState.start os) tr t) (hm : MemSafe tr img)
    (hd : Disjoint tr img) (hs : SharedMarked tr img hw) : RegionsWhole img os hw tr := by
  refine S.regionsWhole hm hd hs fun i k rip s acc hi hv ha => ?_
  obtain ⟨v, hx, -⟩ := hr.at_ hi
  exact access_hidden hi hx hv ha

/-- A plain instruction leaves memory, what is durable and the flushes under way alone: the store is in the buffer of
    its thread, so a crash right after it leaves what a crash right before it leaves. -/
theorem plain_durable {u v : SState} {k rip : Nat} {i : SInstr} (h : SStep img.code os hw u (.exec k rip) v)
    (hi : img.code rip = some i) (hp : (∀ o r, i ≠ .xchg o r) ∧ ∀ o r, i ≠ .cmpxchg o r) :
    v.mem = u.mem ∧ v.durable = u.durable ∧ v.flushing = u.flushing := by
  cases h with
  | exec h1 _ _ h2 _ h3 =>
      cases h2.symm.trans hi
      cases h3 with
      | xchg o r => exact (hp.1 o r rfl).elim
      | cmpxchgEq o r => exact (hp.2 o r rfl).elim
      | cmpxchgNe o r => exact (hp.2 o r rfl).elim
      | _ => exact ⟨rfl, rfl, rfl⟩

/-- What reaches memory, and so what may become durable, does so at a visible step. -/
theorem drain_shown (k a : Nat) (p : Pending) (m : Nat) : SEv.visibleB img (.drain k p) = true ∧
    SEv.visibleB img (.flushDone k a) = true ∧ SEv.visibleB img (.flushTorn k a m) = true ∧
    SEv.visibleB img (.evict a) = true := ⟨rfl, rfl, rfl, rfl⟩

end Gabbro.Core.S
